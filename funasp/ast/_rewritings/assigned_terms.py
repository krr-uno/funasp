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

``MDF_f(X)`` says that the rule *may* assign ``f(X)``: a choice may select no value. That is enough, since the constraint counts the actual values. It must hold
whenever the rule does assign ``f(X)``, however. Hence, no literal is added that the
rule does not imply:

- If variables in the arguments are local to an element of a choice, the condition of
  the element is added. Its local variables are renamed if they also occur in the body,
  where they may be local to an aggregate.
- If a function in the assigned value has to bind variables of the arguments or the
  body, as in ``f(X) := g(X).``, ``MDF_g(X)`` is added. If these atoms may be incomplete, ``g(X) = _`` is added instead, although clasp then has
  to guess whether it holds.
"""

from collections.abc import Iterable, Sequence
from typing import Any, Protocol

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
    create_body_literal,
    create_literal,
    has_several_values,
    make_equation,
)


class MaybeDefinedPredicates(Protocol):
    """The auxiliary predicates of the functions assigned in the program parts."""

    def maybe_defined_name(self, function: SymbolSignature) -> str:
        """Return the auxiliary predicate for a function assigned in the current part."""

    def derive_from(
        self, function: SymbolSignature, others: Sequence[SymbolSignature]
    ) -> list[str] | None:
        """Return the predicates from which the one of the function can be derived."""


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
    context: RewriteContext, value: AST
) -> list[ast.terms.TermFunction]:
    """
    Return the outermost terms over intensional functions with arguments in a value.
    """
    result: list[ast.terms.TermFunction] = []

    def visit(node: AST) -> None:
        if isinstance(node, ast.terms.TermSymbolic | ast.terms.TermVariable):
            return
        if isinstance(node, ast.terms.TermFunction) and any(
            SymbolSignature(node.name, len(entry.arguments))
            in context.intensional_functions
            for entry in node.pool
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
        signatures = [
            SymbolSignature(term.name, len(term.pool[0].arguments)) for term in terms
        ]
        names = parts.derive_from(function, signatures)
    if names is None:
        anonymous = ast.terms.TermVariable(library, location, "_")
        equation = make_equation(library, location, value, anonymous)
        return [ast.body.BodySimpleLiteral(library, equation)]
    return [
        create_body_literal(
            library, ast.terms.TermFunction(library, term.location, name, term.pool)
        )
        for name, term in zip(names, terms)
    ]


def _bound_variables(
    context: RewriteContext, body: Iterable[ast.body.BodyLiteral]
) -> set[str]:
    """Return variables that are surely bound by the given body."""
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
            and literal.right[0].relation == ast.literals.Relation.Equal
        ):
            variables = collect_variables(literal.right[0].term)
            equations.append((literal.left.name, variables))
    # An equation like ``X = Y+1`` binds ``X`` if ``Y`` is bound.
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


def _assignments(
    head: AST,
) -> Iterable[tuple[SymbolSignature, Any, Sequence[ast.literals.Literal]]]:
    """Yield the signature, the arguments and the condition of each assignment."""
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
                signature = SymbolSignature(name, len(entry.arguments) - 1)
                yield signature, entry.arguments, condition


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


def _share_body(
    context: RewriteContext, statement: ast.statements.StatementRule
) -> list[ast.statements.StatementRule]:
    """
    Move a body with several literals to an auxiliary rule.

    Returns the rule with an auxiliary atom as body, preceded by the rule that derives
    the atom, or just the given rule if its body cannot or need not be moved.
    """
    library = context.lib.library
    location = statement.location
    if sum(not _is_unconditional(literal) for literal in statement.body) < 2:
        return [statement]
    variables = _global_body_variables(statement)
    if not variables <= _bound_variables(context, statement.body):
        return [statement]
    used = sorted(variables & collect_variables(statement.head))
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


def derive_assigned_terms(
    context: RewriteContext,
    parts: MaybeDefinedPredicates,
    statement: ast.statements.Statement,
) -> list[ast.statements.Statement]:
    """
    Add rules that derive the function terms that a rule may assign.

    The auxiliary predicates are managed by ``parts``. The arguments of their atoms are
    those of the function,
    followed by the parameters of the current program part.
    """
    if not isinstance(statement, ast.statements.StatementRule) or not any(
        _assignments(statement.head)
    ):
        return [statement]
    result: list[ast.statements.Statement] = [*_share_body(context, statement)]
    statement = result[-1]
    assert isinstance(statement, ast.statements.StatementRule)
    library = context.lib.library
    location = statement.location
    all_variables = collect_variables(statement)
    not_local = global_variables(statement)
    global_body_variables = _global_body_variables(statement)
    body_variables: set[str] = set().union(*map(collect_variables, statement.body))
    added: set[str] = set()
    for signature, (*arguments, value), condition in _assignments(statement.head):
        variables: set[str] = set().union(*map(collect_variables, arguments))
        literals: list[ast.body.BodyLiteral] = []
        if not variables - {"_"} <= not_local:
            literals.extend(
                ast.body.BodySimpleLiteral(library, literal) for literal in condition
            )
        required = variables | global_body_variables
        terms = _intensional_functions(context, value)
        if terms and not required <= _bound_variables(
            context, [*statement.body, *literals]
        ):
            literals.extend(
                _definedness_literals(context, parts, signature, value, terms)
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
