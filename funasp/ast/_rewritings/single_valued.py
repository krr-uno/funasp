"""
Detection of choices that leave no function with several values.

The uniqueness constraint of a function is redundant if the function is assigned
by a single rule and this rule is a choice of at most one value, such as

    f(X) := #some{ V : p(X,V) } :- q(X).
    1 { f(X) := V : p(X,V) } 1 :- q(X).

The bound of a choice holds for each instance of its rule. Hence, the instances
that assign the same function term have to choose from the same values. This is not
the case for the following rule, where instances with different ``Y`` choose
different values for ``f(X)``::

    f(X) := #some{ V : p(X,Y,V) } :- q(X,Y).

A choice qualifies if the arguments of the function determine the values of all
global variables that occur in its assigned values and conditions.
"""

from collections.abc import Iterable

from clingo_funasp import ast

from funasp.ast import PARSER_PREFIX
from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.types import SymbolSignature
from funasp.util.ast import AST

type _Argument = ast.terms.Term | ast.terms.Projection


def _variables(nodes: Iterable[AST]) -> set[str]:
    """Return the named variables in the given nodes."""
    return set().union(*(collect_variables(node) for node in nodes)) - {"_"}


def _global_variables(body: Iterable[ast.body.BodyLiteral]) -> set[str]:
    """Return the variables that are global because of the given body."""
    nodes: list[AST] = []
    for literal in body:
        if isinstance(literal, ast.body.BodyAggregate | ast.body.BodySetAggregate):
            nodes.extend(guard for guard in (literal.left, literal.right) if guard)
        elif not isinstance(literal, ast.body.BodyConditionalLiteral):
            nodes.append(literal)
    return _variables(nodes)


def _determined_variables(arguments: Iterable[_Argument]) -> set[str]:
    """Return the variables whose values follow from those of the arguments."""
    variables: set[str] = set()
    for argument in arguments:
        if isinstance(argument, ast.terms.TermVariable):
            variables.add(argument.name)
        elif isinstance(argument, ast.terms.TermTuple) and len(argument.pool) == 1:
            entry = argument.pool[0]
            if isinstance(entry, ast.terms.ArgumentTuple):
                variables |= _determined_variables(entry.arguments)
    return variables


def _chooses_at_most_one(head: ast.head.HeadSetAggregate) -> bool:
    """Check whether the choice has the upper bound 1, as in ``{ ... } = 1``."""
    guard = head.right
    return (
        guard is not None
        and guard.relation
        in (ast.literals.Relation.Equal, ast.literals.Relation.LessEqual)
        and str(guard.term) == "1"
    )


def assigns_single_values(
    statement: ast.statements.Statement, function: SymbolSignature
) -> bool:
    """
    Check whether the statement alone assigns at most one value to each function term.

    The statement must be one that assigns the function, after ``#some`` assignments
    have been rewritten into choices.
    """
    if (
        not isinstance(statement, ast.statements.StatementRule)
        or not isinstance(head := statement.head, ast.head.HeadSetAggregate)
        or not _chooses_at_most_one(head)
    ):
        return False
    global_variables = _global_variables(statement.body)
    terms: set[str] = set()
    for element in head.elements:
        literal = element.literal
        if (
            not isinstance(literal, ast.literals.LiteralSymbolic)
            or not isinstance(atom := literal.atom, ast.terms.TermFunction)
            or atom.name != PARSER_PREFIX + function.name
        ):
            continue
        if len(atom.pool) != 1:
            return False
        *arguments, value = atom.pool[0].arguments
        if len(arguments) != function.arity:
            continue
        terms.add(", ".join(map(str, arguments)))
        undetermined = global_variables - _determined_variables(arguments)
        if undetermined & _variables([value, *element.condition]):
            return False
    # With several terms, as in ``{ f(X,Y) := 1; f(Y,X) := 2 } = 1``, two instances
    # can assign the same function term with different elements.
    return len(terms) == 1
