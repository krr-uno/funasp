"""
Simplification of negated literals in the rewritten program.

The pipeline works with ``#false : p(X)`` instead of ``not p(X)``, since the variables of
the former may be local and its terms may be undefined (see
:mod:`~funasp.ast._rewritings.negated_literals`). Where this makes no difference, this
module restores ``not p(X)`` at the end. Clingo grounds it with fewer rules and atoms,
since every instance of a conditional literal gets an atom of its own.

There is no difference if the other literals of the body bind the variables of ``p(X)``
and if all of its terms have exactly one value.
"""

from clingo_funasp import ast
from clingo_funasp.core import Library

from funasp.ast._rewritings.assigned_terms import bound_variables
from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.types import StatementWithBody
from funasp.util.ast import is_total, positive_atom


def _project(library: Library, literal: ast.literals.Literal) -> ast.literals.Literal:
    """
    Turn the anonymous variables among the arguments of an atom into projections.

    Clingo does this itself, but not in negated literals, where it reports them as unsafe.
    """
    if not isinstance(literal, ast.literals.LiteralSymbolic) or not isinstance(
        literal.atom, ast.terms.TermFunction
    ):
        return literal
    (entry,) = literal.atom.pool
    arguments = [
        (
            ast.terms.Projection(library, argument.location)
            if isinstance(argument, ast.terms.TermVariable) and argument.anonymous
            else argument
        )
        for argument in entry.arguments
    ]
    pool = [ast.terms.ArgumentTuple(library, arguments)]
    return literal.update(library, atom=literal.atom.update(library, pool=pool))


def _is_total_literal(literal: ast.literals.Literal) -> bool:
    """Return whether all terms of a literal have exactly one value."""
    if isinstance(literal, ast.literals.LiteralComparison):
        return all(map(is_total, (literal.left, *(g.term for g in literal.right))))
    if not isinstance(literal, ast.literals.LiteralSymbolic):
        return False
    atom = positive_atom(literal.atom)
    if not isinstance(atom, ast.terms.TermFunction):
        return is_total(atom)
    return all(
        isinstance(argument, ast.terms.Projection) or is_total(argument)
        for argument in atom.pool[0].arguments
    )


def _negate(
    library: Library, literal: ast.body.BodyLiteral, bound: set[str]
) -> ast.body.BodySimpleLiteral | None:
    """Return ``not l`` for a literal ``#false : l`` if this has the same meaning."""
    if (
        not isinstance(literal, ast.body.BodyConditionalLiteral)
        or not isinstance(literal.literal, ast.literals.LiteralBoolean)
        or literal.literal.value
        or len(literal.condition) != 1
    ):
        return None
    condition = _project(library, literal.condition[0])
    if (
        condition.sign != ast.literals.Sign.NoSign
        or not _is_total_literal(condition)
        or not collect_variables(condition) <= bound
    ):
        return None
    negated = condition.update(library, sign=ast.literals.Sign.Single)
    return ast.body.BodySimpleLiteral(library, negated)


def simplify_negated_literals(
    context: RewriteContext, statement: ast.statements.Statement
) -> ast.statements.Statement:
    """Turn conditional literals of a statement back into negated ones."""
    if not isinstance(statement, StatementWithBody) or not any(
        isinstance(literal, ast.body.BodyConditionalLiteral)
        for literal in statement.body
    ):
        return statement
    library = context.lib.library
    bound = bound_variables(context, statement.body)
    body = [_negate(library, literal, bound) or literal for literal in statement.body]
    return statement.update(library, body=body)
