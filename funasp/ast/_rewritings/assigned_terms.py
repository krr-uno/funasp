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

This step runs after unnesting, so that ``f(X) := g(X) :- q(X).`` is a plain rule
``Ff(X,FUN) :- q(X), g(X) = FUN.`` in which functions only occur in equations.

A body with several literals is grounded only once by giving it an atom of its own,
from which both rules are derived::

    AUXi(X) :- q(X,Y), r(Y).
    { Ff(X,V) : p(X,V) } = 1 :- AUXi(X).
    MDF_f(X) :- AUXi(X).

This is not possible if the body does not bind its variables, like ``X`` in
``f(X) := g(X) :- X > 1, r(1).``

Equations and aggregates that only compute the assigned value are left out of both auxiliary
rules. An aggregate always has a value, so that ``f(X) := #sum{ V : p(X,V) } :- q(X).`` assigns ``f(X)``
whenever ``q(X)`` holds::

    Ff(X,W) :- q(X), W = #sum{ V : p(X,V) }.
    MDF_f(X) :- q(X).

``MDF_f(X)`` says that the rule *may* assign ``f(X)``: a choice may select no value. That is
enough, since the constraint counts the actual values. It must hold whenever the rule does assign ``f(X)``, however. Hence, no literal is added that the
rule does not imply:

- If variables in the arguments are local to an element of a choice, the condition of
  the element is added. Its local variables are renamed if they also occur in the body,
  where they may be local to an aggregate.
- If an equation that computes the value has to bind variables of the arguments or the
  body, as in ``f(X) := g(X).``, ``MDF_g(X)`` is added. The same applies if it joins other
  literals, as in ``f(X,Y) := g(X,Y) :- d(X), d(Y).``, since there may be many more pairs.
  Functions in the bounds of a choice or head aggregate, as in ``{ f(X) := 1 } = g(X).``, give
  such equations, too. If these atoms may be incomplete, ``g(X) = _`` is added instead,
  although clasp then has to guess whether it holds.

The rule is weaker if the body gets values from functions, as in
``h(X) := Y :- f(X) = Y, Y > 0.`` Its auxiliary rule is ``MDF_h(X) :- MDF_f(X).``, since
clasp would have to guess whether some value of ``f(X)`` satisfies the body.

Programs may also test whether a function is defined, as in ``p(X) :- f(X) = _.`` Such a
test must be exact, so ``MDF_f`` cannot be used. For these tests, this module records which
rules surely assign a function (see ``guarantees.py``).
"""

from collections.abc import Callable, Collection, Iterable, Sequence
from typing import Any, NamedTuple

from clingo_funasp import ast, symbol

from funasp.ast import PARSER_PREFIX
from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.guarantees import (
    AssignmentRecord,
    Guarantee,
)
from funasp.ast._rewritings.literals import is_intensional_term
from funasp.ast._rewritings.negated_conditions import (
    ConditionLifter,
    assigned_variables,
    global_variables,
)
from funasp.ast._rewritings.program_parts import Part, ProgramParts
from funasp.ast._rewritings.types import Dependent, SymbolSignature
from funasp.util.ast import (
    AST,
    FreshVariableGenerator,
    contains,
    create_body_literal,
    create_literal,
    function_arguments_ast,
    has_several_values,
    is_function,
    is_number,
    is_total,
    make_equation,
    parameter_terms,
)


class _Equation(NamedTuple):
    """
    A literal ``f(t) = v`` that is not negated, which is how plain rules use functions.

    The ``term`` is ``f(t)``, whose arguments contain no functions.
    """

    function: SymbolSignature
    term: ast.terms.Term
    arguments: Sequence[ast.terms.TermOrProjection]
    value: ast.terms.TermOrProjection


def _equation(context: RewriteContext, literal: Any) -> _Equation | None:
    """Return the equation that a literal stands for, if any."""
    if isinstance(literal, ast.body.BodySimpleLiteral):
        literal = literal.literal
    if (
        not isinstance(literal, ast.literals.LiteralComparison)
        or literal.sign != ast.literals.Sign.NoSign
        or len(literal.right) != 1
        or literal.right[0].relation != ast.literals.Relation.Equal
        or not is_function(literal.left)
        or not is_intensional_term(literal.left, context.intensional_functions)
    ):
        return None
    name, arguments = function_arguments_ast(context.lib.library, literal.left)
    return _Equation(
        SymbolSignature(name, len(arguments)),
        literal.left,
        arguments,
        literal.right[0].term,
    )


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

    The ``condition`` is the one of the element of a choice or head aggregate.
    """

    function: SymbolSignature
    arguments: Sequence[ast.terms.TermOrProjection]
    value: ast.terms.TermOrProjection
    condition: Sequence[ast.literals.Literal] = ()


def _assignments(head: AST) -> Iterable[_Assignment]:
    """Yield the assignments in a head."""
    elements: list[tuple[ast.literals.Literal, Sequence[ast.literals.Literal]]] = []
    if isinstance(head, ast.head.HeadSimpleLiteral):
        elements.append((head.literal, ()))
    elif isinstance(head, ast.head.HeadSetAggregate | ast.head.HeadAggregate):
        elements.extend(
            (element.literal, element.condition) for element in head.elements
        )
    for literal, condition in elements:
        if (
            isinstance(literal, ast.literals.LiteralSymbolic)
            and isinstance(atom := literal.atom, ast.terms.TermFunction)
            and atom.name.startswith(PARSER_PREFIX)
        ):
            name = atom.name[len(PARSER_PREFIX) :]
            for entry in atom.pool:
                *arguments, value = entry.arguments
                signature = SymbolSignature(name, len(arguments))
                yield _Assignment(signature, arguments, value, condition)


def _auxiliary_atom(
    context: RewriteContext,
    location: Any,
    name: str,
    arguments: Iterable[ast.terms.Term | ast.terms.Projection],
) -> ast.literals.Literal:
    """Return an auxiliary atom with the parameters of the program part added."""
    library = context.lib.library
    parameters = parameter_terms(library, location, context.program_parameters)
    entry = ast.terms.ArgumentTuple(library, [*arguments, *parameters])
    return create_literal(
        library, ast.terms.TermFunction(library, location, name, [entry])
    )


def _variables(nodes: Iterable[AST]) -> set[str]:
    """Return the names of the variables in the nodes, except for anonymous ones."""
    return set[str]().union(*map(collect_variables, nodes)) - {"_"}


def _bound_variables(
    context: RewriteContext,
    body: Iterable[ast.body.BodyLiteral],
    not_local: Collection[str],
) -> set[str]:
    """Return the variables that are surely bound by the given body."""
    return ConditionLifter(context).variables_bound_by(body, not_local)


def _global_body_variables(statement: ast.statements.StatementRule) -> set[str]:
    """
    Return the global variables that occur in the body.

    They include variables that only occur within aggregates and conditional literals
    of the body, but are global because of the head. A body without the head must bind
    them, since they would become local otherwise.
    """
    return global_variables(statement) & _variables(statement.body)


class _MaybeDefined:
    """
    The auxiliary atoms from which a rule can derive those of the functions it assigns.

    For a literal ``g(X) = Y`` in the rule, this is ``MDF_g(X)``.
    """

    def __init__(
        self,
        context: RewriteContext,
        program: ProgramParts,
        part: Part,
        functions: Iterable[SymbolSignature],
    ) -> None:
        """Initialize with the functions that a rule in the given part assigns."""
        self.context = context
        self.library = context.lib.library
        self.program = program
        self.dependents = {
            Dependent(function, part.name, part.parameters) for function in functions
        }
        # The functions whose auxiliary atoms depend on the ones of the rule.
        self.excluded = {dependent.function for dependent in self.dependents}
        self.excluded.update(
            dependent.function for dependent in context.all_dependents(self.excluded)
        )

    def atom(self, equation: _Equation) -> ast.body.BodySimpleLiteral | None:
        """
        Return the auxiliary atom saying that the term of an equation may be defined.

        The result is ``None`` if these atoms do not cover all terms of the function,
        because it is assigned in several parts, for each value of a parameter, or
        outside of the program. Recursive functions are excluded as well: since the
        auxiliary atoms ignore the values, there could be infinitely many.
        """
        function = equation.function
        source = self.program.only_part(function)
        if (
            source is None
            or source.parameters
            or function in self.context.declared_functions
            or function in self.excluded
        ):
            return None
        name = source.predicates[function]
        entry = ast.terms.ArgumentTuple(self.library, equation.arguments)
        term = ast.terms.TermFunction(
            self.library, equation.term.location, name, [entry]
        )
        return create_body_literal(self.library, term)

    def add_dependency(self, equation: _Equation) -> None:
        """Record that the auxiliary atom for the equation is used."""
        self.context.dependents.setdefault(equation.function, set()).update(
            self.dependents
        )


def _computed_variables(
    context: RewriteContext, literal: ast.body.BodyLiteral | ast.literals.Literal
) -> set[str]:
    """Return the variables to which an equation or aggregate assigns a value."""
    if (equation := _equation(context, literal)) is not None:
        names = _variables([equation.value])
        is_variable = isinstance(equation.value, ast.terms.TermVariable)
        return names - _variables([equation.term]) if is_variable else set()
    if (
        isinstance(literal, ast.body.BodyAggregate | ast.body.BodySetAggregate)
        and (literal.left is None or literal.right is None)
        and not (names := assigned_variables(literal)) & _variables(literal.elements)
    ):
        return names
    return set()


def _split_literals[T: (ast.body.BodyLiteral, ast.literals.Literal)](
    context: RewriteContext,
    literals: Iterable[T],
    used: set[str],
    is_separable: Callable[[T, list[T]], bool] = lambda _, __: True,
) -> tuple[list[T], list[T]]:
    """
    Separate the literals that only compute the assigned value from the other ones.

    For ``f(X) := Y+N :- q(X), g(X) = Y, N = #count{...}.`` these are the last two. The
    ``used`` variables are needed for something else than the value. Literals whose
    variables only occur in literals of this kind are of this kind, too. A literal is
    only separated from the other ones if ``is_separable`` holds.
    """
    remaining = list(literals)
    computing: list[T] = []
    size = -1
    while size < len(computing):
        size = len(computing)
        for literal in reversed(remaining):
            names = _computed_variables(context, literal)
            others = [other for other in remaining if other is not literal]
            if (
                names
                and not names & (used | _variables(others))
                and is_separable(literal, others)
            ):
                remaining = others
                computing.insert(0, literal)
    return remaining, computing


def _split_body(
    maybe_defined: _MaybeDefined,
    statement: ast.statements.StatementRule,
    used: set[str],
    *,
    keep_joined: bool,
) -> tuple[list[ast.body.BodyLiteral], list[ast.body.BodyLiteral]]:
    """
    Separate the body literals that only compute the assigned value from the other ones.

    In ``f(X) := V :- q(X), not q(Y), g(Y) = V.``, the last literal is not separated, since
    ``Y`` would become local to the negated literal without it.

    With ``keep_joined``, literals like ``g(X,Y) = V`` are not separated from ``d(X), d(Y)`` if
    an auxiliary atom can replace them, since there may be many more pairs.
    """
    context = maybe_defined.context
    library = maybe_defined.library
    not_local = global_variables(statement) - {"_"}

    def is_separable(
        literal: ast.body.BodyLiteral, others: list[ast.body.BodyLiteral]
    ) -> bool:
        """Return whether the other literals keep their meaning and remain joined."""
        rest = statement.update(library, body=others)
        if not not_local & _variables(others) <= global_variables(rest):
            return False
        equation = _equation(context, literal)
        if not keep_joined or equation is None or maybe_defined.atom(equation) is None:
            return True
        number = len(_components([literal, *others], not_local, not_local))
        shared = not_local & _variables([literal]) & _variables(others)
        return len(_components(others, not_local, not_local)) <= number - (not shared)

    return _split_literals(context, statement.body, used, is_separable)


def _definedness_atoms(
    maybe_defined: _MaybeDefined,
    computing: Sequence[ast.body.BodyLiteral],
    others: Sequence[ast.body.BodyLiteral],
    required: set[str],
) -> list[ast.body.BodyLiteral]:
    """
    Return literals saying that the functions in the assigned value may be defined.

    The ``others`` are the literals of the auxiliary rule so far, which has to bind the
    ``required`` variables. Where this is needed to bind them or to join the others,
    auxiliary atoms are added for the ``computing`` literals that assign values of
    functions. If there is no such atom for ``g(X) = Y``, this is ``g(X) = _``.
    """
    context, library = maybe_defined.context, maybe_defined.library
    equations = [
        equation
        for literal in computing
        if (equation := _equation(context, literal)) is not None
    ]
    atoms = [
        (atom, equation)
        for equation in equations
        if (atom := maybe_defined.atom(equation)) is not None
    ]

    def suffice(literals: Iterable[ast.body.BodyLiteral]) -> bool:
        """Return whether the variables are bound and the others are joined."""
        rule_body = [*others, *literals]
        return (
            required | _variables(literals)
            <= _bound_variables(context, rule_body, required)
            and len(_components(rule_body, required, required)) <= number
        )

    # An atom like ``MDF_g(X+Y)`` may have variables that only a value binds.
    while True:
        literals: list[ast.body.BodyLiteral] = [*others, *(atom for atom, _ in atoms)]
        bound = _bound_variables(context, literals, required)
        selected = [entry for entry in atoms if _variables([entry[0]]) <= bound]
        if len(selected) == len(atoms):
            break
        atoms = selected
    tests: list[ast.body.BodyLiteral] = []
    if not required <= bound:
        for equation in equations:
            if maybe_defined.atom(equation) is None:
                location = equation.term.location
                anonymous = ast.terms.TermVariable(
                    library, location, "_", anonymous=True
                )
                test = make_equation(library, location, equation.term, anonymous)
                tests.append(ast.body.BodySimpleLiteral(library, test))
    number = len(_components([*literals, *tests], required, required))
    if not suffice([*(atom for atom, _ in atoms), *tests]):
        return list(computing)
    for entry in reversed(atoms):
        selected = [other for other in atoms if other is not entry]
        if suffice([*(atom for atom, _ in selected), *tests]):
            atoms = selected
    for _, equation in atoms:
        maybe_defined.add_dependency(equation)
    return [*(atom for atom, _ in atoms), *tests]


def _is_unconditional(literal: ast.body.BodyLiteral) -> bool:
    """Return whether a literal is an aggregate without conditions, as for ``#some{1;2}``."""
    return isinstance(literal, ast.body.BodyAggregate) and not any(
        element.condition for element in literal.elements
    )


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
    if not variables <= _bound_variables(context, statement.body, variables):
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


def _guarantee(
    context: RewriteContext,
    statement: ast.statements.StatementRule,
    computing: Sequence[ast.body.BodyLiteral],
) -> Guarantee | None:
    """
    Return the function term that a rule surely assigns, if any.

    The ``computing`` literals, which only compute the assigned value, are not part of
    the body.
    """
    head = statement.head
    assignments = list(_assignments(head))
    function, arguments, value, _ = assignments[0]
    is_choice = not isinstance(head, ast.head.HeadSimpleLiteral)
    if isinstance(head, ast.head.HeadSimpleLiteral):
        if len(assignments) != 1 or not is_total(value):
            return None
    elif (
        not isinstance(head, ast.head.HeadSetAggregate | ast.head.HeadAggregate)
        or not _requires_element(head)
        # Otherwise, the choice does not apply, even if the body of the rule holds.
        or not all(
            is_total(guard.term) or is_number(guard.term)
            for guard in (head.left, head.right)
            if guard is not None
        )
        # An external function may return several values, like an interval.
        or any(contains(term, _is_external) for term in _terms(arguments))
        or len(assignments) != len(head.elements)
        or any(
            [other.function, *map(str, other.arguments)]
            != [function, *map(str, arguments)]
            for other in assignments
        )
    ):
        return None
    terms = _terms(arguments)
    if any(map(has_several_values, terms)):
        return None
    body = list(statement.body)
    values: list[ast.terms.TermFunction] = []
    library = context.lib.library
    for literal in computing:
        others = _variables(other for other in computing if other is not literal)
        equation = _equation(context, literal)
        if equation is None:
            # An aggregate always has a value.
            if assigned_variables(literal) & others:
                body.append(literal)
        elif is_choice or _variables([equation.value]) & others:
            body.append(literal)
        else:
            entry = ast.terms.ArgumentTuple(library, equation.arguments)
            values.append(
                ast.terms.TermFunction(
                    library, equation.term.location, equation.function.name, [entry]
                )
            )
    variables = _variables([*terms, *values]) | (
        global_variables(statement) & _variables(body)
    )
    # The atoms for the values bind their variables.
    bound = _bound_variables(context, [*body, *computing], variables)
    if not variables <= bound:
        return None
    return Guarantee(
        function,
        terms,
        body,
        statement.location,
        values,
        is_choice,
        context.program_parameters,
    )


def _terms(
    arguments: Iterable[ast.terms.TermOrProjection],
) -> list[ast.terms.Term]:
    """Return the arguments that are terms."""
    return [argument for argument in arguments if isinstance(argument, ast.terms.Term)]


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
    maybe_defined: _MaybeDefined,
    statement: ast.statements.StatementRule,
    not_local: set[str],
) -> list[ast.body.BodyLiteral] | None:
    """
    Return a body for the auxiliary atoms that does not depend on values of functions.

    Literals like ``f(X) = Y`` are replaced by ``MDF_f(X)``. Other literals are left out if
    their variables are not bound anymore, like ``Y > 0``. The result is ``None`` if there
    are no such equations, if one of them has no auxiliary atom, if a required variable is
    not bound anymore, or if the literals are not joined by the values anymore, since
    the number of instances could grow. For example, the body of
    ``h(X,Z) := 1 :- f(X) = Y, g(Z) = Y.`` is kept. The global variables of the rule are
    ``not_local``.
    """
    context = maybe_defined.context
    body = list(statement.body)
    equations = {
        id(literal): equation
        for literal in body
        if (equation := _equation(context, literal)) is not None
    }
    atoms = {key: maybe_defined.atom(equation) for key, equation in equations.items()}
    if not atoms or None in atoms.values():
        return None
    required: set[str] = set()
    for assignment in _assignments(statement.head):
        variables = _variables(assignment.arguments)
        if not variables <= not_local:
            # The condition is added, since it binds the local variables.
            variables |= _variables(assignment.condition)
        required |= variables & not_local
    entries = [(id(lit), atoms.get(id(lit)) or lit) for lit in body]
    while True:
        bound = _bound_variables(
            context, [literal for _, literal in entries], not_local
        )
        # In ``h(X+Y)``, the variable ``Y`` may only be bound by the value of a function.
        remaining = [
            entry for entry in entries if _variables([entry[1]]) & not_local <= bound
        ]
        if len(remaining) == len(entries):
            break
        entries = remaining
    if not required <= bound:
        return None
    joined = _components([literal for _, literal in entries], not_local, required)
    if len(joined) > len(_components(body, not_local, required)):
        return None
    connected = {id(literal) for _, group in joined for literal in group}
    result: list[ast.body.BodyLiteral] = []
    for key, literal in entries:
        if id(literal) in connected or not _variables([literal]) & not_local:
            result.append(literal)
            if key in equations:
                maybe_defined.add_dependency(equations[key])
    return result


def derive_assigned_terms(
    context: RewriteContext,
    program: ProgramParts,
    part: Part,
    record: AssignmentRecord,
    statement: ast.statements.Statement,
) -> list[ast.statements.Statement]:
    """
    Add rules that derive the function terms that a plain rule may assign.

    The rule belongs to the given part of the program. The arguments of the auxiliary
    atoms are those of the function, followed by the parameters of the part. The function
    terms that the rule surely assigns are added to the ``record`` of the part.
    """
    if not isinstance(statement, ast.statements.StatementRule):
        return [statement]
    assignments = list(_assignments(statement.head))
    if not assignments:
        return [statement]
    library = context.lib.library
    location = statement.location
    all_variables = collect_variables(statement)
    result: list[ast.statements.Statement] = [statement]
    used = set[str]().union(
        *(_variables([*a.arguments, *a.condition]) for a in assignments)
    )
    not_local = global_variables(statement) - {"_"}
    maybe_defined = _MaybeDefined(
        context, program, part, {assignment.function for assignment in assignments}
    )
    body, all_computing = _split_body(maybe_defined, statement, used, keep_joined=False)
    certain = statement.update(library, body=body)
    body, computing = _split_body(maybe_defined, statement, used, keep_joined=True)
    statement = statement.update(library, body=body)
    weaker_body = _weaker_body(maybe_defined, statement, not_local)
    if weaker_body is None:
        *shared, statement = _share_body(context, statement, computing)
        if shared:
            result = [
                *shared,
                statement.update(library, body=[*statement.body, *computing]),
            ]
            certain, all_computing = statement, computing
    guarantee = _guarantee(context, certain, all_computing)
    if guarantee is not None:
        record.guarantees.append(guarantee)
    if weaker_body is not None:
        statement = statement.update(library, body=weaker_body)
    global_body_variables = not_local & _variables(statement.body)
    generator = FreshVariableGenerator(set(all_variables))
    names = {
        name: generator.fresh_variable(library, location, name).name
        for name in sorted(_variables(statement.body) - not_local)
    }
    added: set[str] = set()
    for function, arguments, _, condition in assignments:
        if not isinstance(statement.head, ast.head.HeadSimpleLiteral):
            record.chosen.add(function)
        variables = _variables(arguments)
        literals: list[ast.body.BodyLiteral] = []
        values = computing
        if not variables <= not_local:
            kept, others = _split_literals(context, condition, variables)
            literals = [ast.body.BodySimpleLiteral(library, lit) for lit in kept]
            values = [
                *(ast.body.BodySimpleLiteral(library, lit) for lit in others),
                *computing,
            ]
        required = variables | global_body_variables | _variables(literals)
        literals.extend(
            _definedness_atoms(
                maybe_defined, values, [*statement.body, *literals], required
            )
        )
        atom = _auxiliary_atom(context, location, part.predicates[function], arguments)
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
