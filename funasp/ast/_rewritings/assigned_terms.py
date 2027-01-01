"""
Auxiliary atoms for the function terms that the rules of a program may assign.

The uniqueness constraint of a function ``f`` ranges over its arguments. Binding them
with ``Ff(X,_)`` makes clingo introduce an atom that represents whether ``f(X)`` has a
value. Clasp first guesses that such an atom is false. If ``f(X)`` has to be defined,
as in ``#some`` assignments, each of these guesses leads to a conflict that restarts the
search from scratch, so that solving takes quadratic time in the number of arguments.

Instead, each rule that assigns ``f`` is accompanied by one that derives an auxiliary
atom for its arguments from its body::

    f(X) := #some{ V : p(X,V) } :- q(X).

    { Ff(X,V) : p(X,V) } = 1 :- #count{ V : p(X,V) } >= 1, q(X).
    MDF_f(X) :- #count{ V : p(X,V) } >= 1, q(X).
    :- MDF_f(X), 1 < #count{ V : Ff(X,V) }.

If the body is a fact, so is the auxiliary atom, and there is nothing to guess.

A body with several literals is grounded only once by giving it an atom of its own,
from which both rules are derived::

    AUXi(X) :- q(X,Y), r(Y).
    { Ff(X,V) : p(X,V) } = 1 :- AUXi(X).
    MDF_f(X) :- AUXi(X).

This is not possible if the body does not bind its variables, like ``X`` in
``f(X) := g(X) :- X > 1, r(1).``

Aggregates that only compute the assigned value are left out of both auxiliary rules. An
aggregate always has a value, so that ``f(X) := #sum{ V : p(X,V) } :- q(X).`` assigns ``f(X)``
whenever ``q(X)`` holds::

    Ff(X,W) :- q(X), W = #sum{ V : p(X,V) }.
    MDF_f(X) :- q(X).

``MDF_f(X)`` says that the rule *may* assign ``f(X)``: a choice may select no value. That is enough, since the constraint counts the actual values. It must hold
whenever the rule does assign ``f(X)``, however. Hence, no literal is added that the
rule does not imply:

- If variables in the arguments are local to an element of a choice, the condition of
  the element is added. Its local variables are renamed if they also occur in the body,
  where they may be local to an aggregate.
- If a function in the assigned value has to bind variables of the arguments or the
  body, as in ``f(X) := g(X).``, ``MDF_g(X)`` is added. The same applies to functions in the
  bounds of a choice or head aggregate, as in ``{ f(X) := 1 } = g(X).``, and in the tuples of
  a head aggregate. If these atoms may be incomplete, ``g(X) = _`` is added instead, although clasp then has
  to guess whether it holds.

The rule is weaker if the body gets values from functions, as in
``h(X) := Y :- f(X) = Y, Y > 0.`` Its auxiliary rule is ``MDF_h(X) :- MDF_f(X).``, since
clasp would have to guess whether some value of ``f(X)`` satisfies the body.

Programs may also test whether a function is defined, as in ``p(X) :- f(X) = _.`` Such a
test must be exact, so ``MDF_f`` cannot be used. Instead, clasp is told which terms are
surely defined, i.e., assigned by a choice of at least one value, or by a rule whose value
consists of such terms::

    SDF_f(X) :- #count{ V : p(X,V) } >= 1, q(X).
    :- SDF_f(X), not Ff(X,_).

The constraint holds in all answer sets. It makes clasp derive that ``f(X)`` is defined
instead of guessing it. Conversely, if ``f(X)`` has to be defined, clasp derives that one of
the rules for it applies from the constraint::

    :- Ff(X,_), not MDF_f(X).

It is only added if the program is complete, since rules added later may define ``f(X)``.
"""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from typing import Any, NamedTuple, Protocol

from clingo_funasp import ast, symbol

from funasp.ast import PARSER_PREFIX
from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.negated_conditions import (
    ConditionLifter,
    assigned_variables,
    global_variables,
    is_positive,
)
from funasp.ast._rewritings.types import SymbolSignature
from funasp.util.ast import (
    AST,
    FreshVariableGenerator,
    contains,
    create_body_literal,
    create_literal,
    has_several_values,
    is_number,
    is_total,
    make_equation,
    positive_atom,
)


def term_signature(term: ast.terms.TermFunction) -> SymbolSignature:
    """Return the signature of a function term without pools."""
    return SymbolSignature(term.name, len(term.pool[0].arguments))


class MaybeDefinedPredicates(Protocol):
    """The auxiliary predicates of the functions assigned in the program parts."""

    def maybe_defined_name(self, function: SymbolSignature) -> str:
        """Return the auxiliary predicate for a function assigned in the current part."""

    def derive_from(
        self, function: SymbolSignature, others: Sequence[SymbolSignature]
    ) -> list[str] | None:
        """Return the predicates from which the one of the function can be derived."""

    def add_guarantee(self, guarantee: "Guarantee") -> None:
        """Record that a rule of the current part surely assigns a function."""

    def add_chosen(self, function: SymbolSignature) -> None:
        """Record that a choice in the current part assigns a function."""


@dataclass
class Guarantee:
    """
    A function term that is defined whenever the body of a rule holds.

    If the assigned value contains other functions, their terms are the ``values``,
    which have to be defined as well. If ``is_choice`` is true, the rule is a choice of
    at least one value. The ``parameters`` are the names of the program parameters
    in the rule.
    """

    function: SymbolSignature
    arguments: Sequence[ast.terms.Term]
    body: Sequence[ast.body.BodyLiteral]
    location: Any
    values: Sequence[ast.terms.TermFunction] = ()
    is_choice: bool = False
    parameters: Sequence[str] = ()


def parameter_terms(
    context: RewriteContext, location: Any, parameters: Iterable[str]
) -> list[ast.terms.Term]:
    """Return the terms for the parameters of a program part."""
    library = context.lib.library
    return [
        ast.terms.TermSymbolic(library, location, symbol.Function(library, name))
        for name in parameters
    ]


def _intensional_functions(
    context: RewriteContext, value: AST, *, ground: bool = False
) -> list[ast.terms.TermFunction]:
    """
    Return the outermost terms over intensional functions in a value or literal.

    Terms without variables, like ``g`` or ``f(1)``, cannot bind anything. They are only
    included if ``ground`` is true.
    """
    library = context.lib.library
    result: list[ast.terms.TermFunction] = []

    def visit_symbol(value: symbol.Symbol, location: Any) -> None:
        if value.type not in (symbol.SymbolType.Function, symbol.SymbolType.Tuple):
            return
        arguments = value.arguments
        if value.type == symbol.SymbolType.Function and (
            SymbolSignature(value.name, len(arguments)) in context.intensional_functions
        ):
            terms = [ast.terms.TermSymbolic(library, location, a) for a in arguments]
            entry = ast.terms.ArgumentTuple(library, terms)
            result.append(
                ast.terms.TermFunction(library, location, value.name, [entry])
            )
            return
        for argument in arguments:
            visit_symbol(argument, location)

    def visit(node: AST) -> None:
        if isinstance(node, ast.terms.TermVariable):
            return
        if isinstance(node, ast.literals.LiteralSymbolic):
            # The predicate of an atom may have the name of a function.
            atom = positive_atom(node.atom)
            if not isinstance(atom, ast.terms.TermSymbolic):
                atom.visit(visit)
            return
        if isinstance(node, ast.terms.TermSymbolic):
            if ground:
                visit_symbol(node.symbol, node.location)
            return
        if (
            isinstance(node, ast.terms.TermFunction)
            and not node.external
            and term_signature(node) in context.intensional_functions
        ):
            result.append(node)
            return
        node.visit(visit)

    visit(value)
    return result


def _definedness_literals(
    context: RewriteContext,
    parts: MaybeDefinedPredicates,
    function: SymbolSignature,
    value: Any,
    terms: Sequence[ast.terms.TermFunction],
) -> list[ast.body.BodyLiteral]:
    """
    Return literals that hold if the value assigned to a function is defined.

    The terms are those over intensional functions in the value.
    """
    library = context.lib.library
    location = value.location
    names = None
    if not has_several_values(value):
        names = parts.derive_from(function, [*map(term_signature, terms)])
    if names is None:
        anonymous = ast.terms.TermVariable(library, location, "_", anonymous=True)
        equation = make_equation(library, location, value, anonymous)
        return [ast.body.BodySimpleLiteral(library, equation)]
    return [
        create_body_literal(
            library, ast.terms.TermFunction(library, term.location, name, term.pool)
        )
        for name, term in zip(names, terms)
    ]


def bound_variables(
    context: RewriteContext, body: Iterable[ast.body.BodyLiteral]
) -> set[str]:
    """Return named variables that are surely bound by the given body."""
    lifter = ConditionLifter(context)
    bound: set[str] = set()
    equations: list[tuple[str, set[str]]] = []
    for body_literal in body:
        bound |= assigned_variables(body_literal)
        if not is_positive(body_literal):
            continue
        literal = body_literal.literal
        bound |= lifter.bound_variables(literal)
        if (
            isinstance(literal, ast.literals.LiteralComparison)
            and isinstance(literal.left, ast.terms.TermVariable)
            and not literal.left.anonymous
            and literal.right[0].relation == ast.literals.Relation.Equal
        ):
            variables = collect_variables(literal.right[0].term)
            equations.append((literal.left.name, variables))
    # An equation like ``X = Y+1`` binds ``X`` if ``Y`` is bound, but ``X = _`` does not.
    bound.discard("_")
    for _ in equations:
        bound.update(name for name, variables in equations if variables <= bound)
    return bound


def _rename[T: AST](context: RewriteContext, node: T, names: dict[str, str]) -> T:
    """Rename variables in a node."""
    library = context.lib.library

    def rename(node: Any) -> Any:
        if isinstance(node, ast.terms.TermVariable):
            if node.name not in names:
                return None
            return ast.terms.TermVariable(library, node.location, names[node.name])
        if isinstance(node, ast.terms.TermSymbolic):
            return None
        return node.transform(library, rename)

    return rename(node) or node


class _Assignment(NamedTuple):
    """
    An assignment in the head of a rule.

    The ``arguments`` are the ones of the function followed by the assigned value. The
    ``others`` are the terms in the bounds of a choice or head aggregate and in the tuple
    of its element. The assignment only takes effect if they are defined.
    """

    function: SymbolSignature
    arguments: Any
    condition: Sequence[ast.literals.Literal] = ()
    others: Sequence[ast.terms.Term] = ()


def _assignments(head: AST) -> Iterable[_Assignment]:
    """Yield the assignments in a head."""
    elements: list[
        tuple[
            ast.literals.Literal,
            Sequence[ast.literals.Literal],
            Sequence[ast.terms.Term],
        ]
    ] = []
    if isinstance(head, ast.head.HeadSimpleLiteral):
        elements.append((head.literal, (), ()))
    elif isinstance(head, ast.head.HeadSetAggregate | ast.head.HeadAggregate):
        bounds = [guard.term for guard in (head.left, head.right) if guard is not None]
        elements.extend(
            (
                element.literal,
                element.condition,
                [*bounds, *getattr(element, "tuple", ())],
            )
            for element in head.elements
        )
    for literal, condition, others in elements:
        if (
            isinstance(literal, ast.literals.LiteralSymbolic)
            and isinstance(atom := literal.atom, ast.terms.TermFunction)
            and atom.name.startswith(PARSER_PREFIX)
        ):
            name = atom.name[len(PARSER_PREFIX) :]
            for entry in atom.pool:
                signature = SymbolSignature(name, len(entry.arguments) - 1)
                yield _Assignment(signature, entry.arguments, condition, others)


def _auxiliary_atom(
    context: RewriteContext,
    location: Any,
    name: str,
    arguments: Iterable[ast.terms.Term | ast.terms.Projection],
) -> ast.literals.Literal:
    """Return an auxiliary atom with the parameters of the program part added."""
    library = context.lib.library
    parameters = parameter_terms(context, location, context.program_parameters)
    entry = ast.terms.ArgumentTuple(library, [*arguments, *parameters])
    return create_literal(
        library, ast.terms.TermFunction(library, location, name, [entry])
    )


def _global_body_variables(statement: ast.statements.StatementRule) -> set[str]:
    """
    Return the global variables that occur in the body.

    They include variables that only occur within aggregates and conditional literals
    of the body, but are global because of the head, like ``Y`` in
    ``f(X) := g(Y) :- q(X), not p(Y).`` A body without the head must bind them, since
    they would become local otherwise.
    """
    occurring = set[str]().union(*map(collect_variables, statement.body))
    return global_variables(statement) & occurring


def _is_unconditional(literal: ast.body.BodyLiteral) -> bool:
    """Return whether a literal is an aggregate without conditions, as for ``#some{1;2}``."""
    return isinstance(literal, ast.body.BodyAggregate) and not any(
        element.condition for element in literal.elements
    )


def _split_body(
    context: RewriteContext, statement: ast.statements.StatementRule
) -> tuple[list[ast.body.BodyLiteral], list[ast.body.BodyLiteral]]:
    """
    Separate the aggregates that only compute the assigned value from the other literals.

    For ``f(X) := N :- q(X), N = #count{...}.`` this separates the aggregate, but not if ``N``
    also occurs in another literal, in an argument or condition in the head, or within
    a function in the value, which may be undefined. Since an aggregate always has a
    value, the other literals suffice to tell whether ``f(X)`` is assigned.
    """
    used: set[str] = set()
    for _, (*arguments, value), condition, others in _assignments(statement.head):
        functions = [
            function
            for term in (value, *others)
            for function in _intensional_functions(context, term)
        ]
        used = used.union(*map(collect_variables, [*arguments, *condition, *functions]))
    remaining = list(statement.body)
    aggregates: list[ast.body.BodyLiteral] = []
    for literal in reversed(remaining):
        variables = assigned_variables(literal)
        if not variables:
            continue
        assert isinstance(literal, ast.body.BodyAggregate | ast.body.BodySetAggregate)
        rest = [other for other in remaining if other is not literal]
        nodes = [*literal.elements, *rest]
        if (
            literal.left is None or literal.right is None
        ) and not variables & used.union(*map(collect_variables, nodes)):
            remaining = rest
            aggregates.insert(0, literal)
    return remaining, aggregates


def _share_body(
    context: RewriteContext,
    statement: ast.statements.StatementRule,
    aggregates: Sequence[ast.body.BodyLiteral],
) -> list[ast.statements.StatementRule]:
    """
    Move a body with several literals to an auxiliary rule.

    The ``aggregates`` are not part of the body. They will be added to the given rule.
    Returns the rule with an auxiliary atom as body, preceded by the rule that derives
    the atom, or just the given rule if its body cannot or need not be moved.
    """
    library = context.lib.library
    location = statement.location
    if sum(not _is_unconditional(literal) for literal in statement.body) < 2:
        return [statement]
    variables = _global_body_variables(statement)
    if not variables <= bound_variables(context, statement.body):
        return [statement]
    nodes = [statement.head, *aggregates]
    used = sorted(variables & set[str]().union(*map(collect_variables, nodes)))
    auxiliary_name = context.lib.fresh_auxiliary_name()
    atom = _auxiliary_atom(
        context,
        location,
        auxiliary_name,
        [ast.terms.TermVariable(library, location, name) for name in used],
    )
    arity = len(used) + len(context.program_parameters)
    context.auxiliary_predicates.append(SymbolSignature(auxiliary_name, arity))
    return [
        statement.update(library, head=ast.head.HeadSimpleLiteral(library, atom)),
        statement.update(library, body=[ast.body.BodySimpleLiteral(library, atom)]),
    ]


def _requires_element(
    head: ast.head.HeadSetAggregate | ast.head.HeadAggregate,
) -> bool:
    """Return whether an aggregate only holds if one of its elements does."""
    if (
        isinstance(head, ast.head.HeadAggregate)
        and head.function != ast.aggregates.AggregateFunction.Count
    ):
        return False
    relation = ast.literals.Relation
    bounds: list[tuple[ast.terms.Term, ast.literals.Relation]] = []
    if head.left is not None:
        bounds.append((head.left.term, head.left.relation))
    if head.right is not None:
        mirrored = {
            relation.Equal: relation.Equal,
            relation.Greater: relation.Less,
            relation.GreaterEqual: relation.LessEqual,
        }
        if head.right.relation in mirrored:
            bounds.append((head.right.term, mirrored[head.right.relation]))
    least = {relation.Equal: 1, relation.LessEqual: 1, relation.Less: 0}
    return any(
        isinstance(term, ast.terms.TermSymbolic)
        and term.symbol.type == symbol.SymbolType.Number
        and kind in least
        and term.symbol.number >= least[kind]
        for term, kind in bounds
    )


def _is_external(node: AST) -> bool:
    """Return whether a node is a function computed by a script."""
    return isinstance(node, ast.terms.TermFunction) and node.external


def _is_always_defined(context: RewriteContext, term: ast.terms.Term) -> bool:
    """
    Return whether a bound of a choice surely has a value.

    Otherwise, the choice does not apply, even if the body of the rule holds.
    """
    return (is_total(term) or is_number(term)) and not _intensional_functions(
        context, term, ground=True
    )


def _guarantee(
    context: RewriteContext, statement: ast.statements.StatementRule
) -> Guarantee | None:
    """Return the function term that a rule surely assigns, if any."""
    head = statement.head
    assignments = list(_assignments(head))
    function, (*arguments, value), _, _ = assignments[0]
    values: list[ast.terms.TermFunction] = []
    if isinstance(head, ast.head.HeadSimpleLiteral):
        values = _intensional_functions(context, value, ground=True)
        if len(assignments) != 1 or not is_total(value):
            return None
    elif (
        not isinstance(head, ast.head.HeadSetAggregate | ast.head.HeadAggregate)
        or not _requires_element(head)
        or not all(
            _is_always_defined(context, guard.term)
            for guard in (head.left, head.right)
            if guard is not None
        )
        # An external function may return several values, like an interval.
        or any(
            contains(term, _is_external)
            for term in arguments
            if isinstance(term, ast.terms.Term)
        )
        or len(assignments) != len(head.elements)
        or any(
            [other, *map(str, others)] != [function, *map(str, arguments)]
            for other, (*others, _), _, _ in assignments
        )
    ):
        return None
    terms = [term for term in arguments if isinstance(term, ast.terms.Term)]
    if any(
        has_several_values(term) or _intensional_functions(context, term)
        for term in terms
    ):
        return None
    library = context.lib.library
    anonymous = ast.terms.TermVariable(library, statement.location, "_", anonymous=True)
    equations = [
        ast.body.BodySimpleLiteral(
            library, make_equation(library, term.location, term, anonymous)
        )
        for term in values
    ]
    variables = set[str]().union(*map(collect_variables, terms))
    bound = bound_variables(context, [*statement.body, *equations])
    if not variables | _global_body_variables(statement) <= bound:
        return None
    is_choice = not isinstance(head, ast.head.HeadSimpleLiteral)
    return Guarantee(
        function, terms, statement.body, statement.location, values, is_choice
    )


def _components(
    literals: Iterable[ast.body.BodyLiteral], variables: set[str], required: set[str]
) -> list[tuple[set[str], list[ast.body.BodyLiteral]]]:
    """
    Group literals that share some of the variables, directly or indirectly.

    Only groups with a required variable are returned.
    """
    groups: list[tuple[set[str], list[ast.body.BodyLiteral]]] = []
    for literal in literals:
        shared = collect_variables(literal) & variables
        members = [literal]
        rest = []
        for group in groups:
            if group[0] & shared:
                shared = shared | group[0]
                members = [*group[1], *members]
            else:
                rest.append(group)
        groups = [*rest, (shared, members)]
    return [group for group in groups if group[0] & required]


def _weaker_body(
    context: RewriteContext,
    parts: MaybeDefinedPredicates,
    statement: ast.statements.StatementRule,
) -> Sequence[ast.body.BodyLiteral] | None:
    """
    Return a body for the auxiliary atoms that does not depend on values of functions.

    Literals over function terms, like ``f(X) = Y``, are replaced by ``MDF_f(X)``. Other
    literals are left out if their variables are not bound anymore, like ``Y > 0``. The
    result is ``None`` if there are no such function terms, if a required variable is
    not bound anymore, or if the literals are not joined by the values anymore, since
    the number of instances could grow. For example, the body of
    ``h(X,Z) := 1 :- f(X) = Y, g(Z) = Y.`` is kept.
    """
    library = context.lib.library
    assignments = list(_assignments(statement.head))
    not_local = global_variables(statement) - {"_"}
    required: set[str] = set()
    for _, (*arguments, value), condition, others in assignments:
        if any(_intensional_functions(context, term) for term in arguments):
            return None
        variables = set[str]().union(*map(collect_variables, arguments))
        required |= variables
        if not variables - {"_"} <= not_local:
            # The condition is added, since it binds the local variables.
            required.update(*map(collect_variables, condition))
            variables = variables.union(*map(collect_variables, condition))
            simple = [ast.body.BodySimpleLiteral(library, lit) for lit in condition]
            if not variables - not_local - {"_"} <= bound_variables(
                context, [*statement.body, *simple]
            ):
                # Functions in these terms have to bind them.
                required.update(*map(collect_variables, (value, *others)))
    required &= not_local
    terms: list[ast.terms.TermFunction] = []
    kept: list[ast.body.BodyLiteral] = []
    for literal in statement.body:
        functions = (
            _intensional_functions(context, literal) if is_positive(literal) else []
        )
        if functions:
            terms.extend(functions)
        else:
            kept.append(literal)
    if not terms or any(
        any(_intensional_functions(context, a) for a in term.pool[0].arguments)
        for term in terms
    ):
        return None

    def atom(name: str, term: ast.terms.TermFunction) -> ast.body.BodyLiteral:
        return create_body_literal(
            library, ast.terms.TermFunction(library, term.location, name, term.pool)
        )

    replaced = [(term, atom(term.name, term)) for term in terms]
    while True:
        literals = [*(literal for _, literal in replaced), *kept]
        bound = bound_variables(context, literals)
        # In ``h(X+Y)``, the variable ``Y`` may only be bound by the value of a function.
        remaining = [
            entry
            for entry in replaced
            if collect_variables(entry[1]) & not_local <= bound
        ]
        remaining_kept = [
            literal
            for literal in kept
            if collect_variables(literal) & not_local <= bound
        ]
        if len(remaining) == len(replaced) and len(remaining_kept) == len(kept):
            break
        replaced, kept = remaining, remaining_kept
    if not required <= bound:
        return None
    joined = _components(literals, not_local, required)
    if len(joined) > len(_components(statement.body, not_local, required)):
        return None
    connected = [literal for _, group in joined for literal in group]
    replaced = [
        entry for entry in replaced if any(entry[1] is other for other in connected)
    ]
    signatures = [term_signature(term) for term, _ in replaced]
    names: list[str] | None = None
    for function in dict.fromkeys(entry.function for entry in assignments):
        names = parts.derive_from(function, signatures)
        if names is None:
            return None
    assert names is not None
    result = [atom(name, term) for name, (term, _) in zip(names, replaced)]
    result.extend(
        literal
        for literal in kept
        if not collect_variables(literal) & not_local
        or any(literal is other for other in connected)
    )
    return result


def derive_assigned_terms(
    context: RewriteContext,
    parts: MaybeDefinedPredicates,
    statement: ast.statements.Statement,
) -> list[ast.statements.Statement]:
    """
    Add rules that derive the function terms that a rule may assign.

    The auxiliary predicates are managed by ``parts``. The arguments of their atoms are
    those of the function, followed by the parameters of the current program part.
    """
    if not isinstance(statement, ast.statements.StatementRule) or not any(
        _assignments(statement.head)
    ):
        return [statement]
    library = context.lib.library
    result: list[ast.statements.Statement] = [statement]
    others, aggregates = _split_body(context, statement)
    if aggregates:
        statement = statement.update(library, body=others)
    weaker_body = _weaker_body(context, parts, statement)
    if weaker_body is None:
        *shared, statement = _share_body(context, statement, aggregates)
        if shared:
            body = [*statement.body, *aggregates]
            result = [*shared, statement.update(library, body=body)]
    guarantee = _guarantee(context, statement)
    if guarantee is not None:
        parts.add_guarantee(guarantee)
    if weaker_body is not None:
        statement = statement.update(library, body=weaker_body)
    location = statement.location
    all_variables = collect_variables(statement)
    not_local = global_variables(statement)
    global_body_variables = _global_body_variables(statement)
    body_variables: set[str] = set().union(*map(collect_variables, statement.body))
    added: set[str] = set()
    for signature, (*arguments, value), condition, terms in _assignments(
        statement.head
    ):
        if not isinstance(statement.head, ast.head.HeadSimpleLiteral):
            parts.add_chosen(signature)
        variables: set[str] = set().union(*map(collect_variables, arguments))
        literals: list[ast.body.BodyLiteral] = []
        if not variables - {"_"} <= not_local:
            literals.extend(
                ast.body.BodySimpleLiteral(library, literal) for literal in condition
            )
        required = variables | global_body_variables
        required = required.union(*map(collect_variables, literals)) - {"_"}
        for term in (value, *terms):
            functions = _intensional_functions(context, term)
            if functions and not required <= bound_variables(
                context, [*statement.body, *literals]
            ):
                literals.extend(
                    _definedness_literals(context, parts, signature, term, functions)
                )
        atom = _auxiliary_atom(
            context, location, parts.maybe_defined_name(signature), arguments
        )
        generator = FreshVariableGenerator(set(all_variables))
        names = {
            name: generator.fresh_variable(library, location, name).name
            for name in sorted(body_variables - not_local - {"_"})
        }
        rule = ast.statements.StatementRule(
            library,
            location,
            ast.head.HeadSimpleLiteral(library, _rename(context, atom, names)),
            [
                *(_rename(context, literal, names) for literal in literals),
                *statement.body,
            ],
        )
        if str(rule) not in added:
            added.add(str(rule))
            result.append(rule)
    return result
