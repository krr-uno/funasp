"""
Rewriting of negated body literals.

Single-negation body literals ``not l`` are rewritten into the conditional
literal ``#false : l`` so that later unnesting of intensional functions inside
them can use anonymous projections. Literals with a pool or interval are left to
:mod:`~funasp.ast._rewritings.negated_conditions`.
"""

from typing import Any

from clingo_funasp import ast
from clingo_funasp.core import Library

from funasp.ast import transform_iterable
from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.types import StatementWithBody
from funasp.util.ast import has_several_values, is_total, positive_atom


def negate_as_conditional(
    library: Library, literal: ast.body.BodyLiteral
) -> None | ast.body.BodyConditionalLiteral:
    """Rewrite a negated body literal into an equivalent conditional literal when needed."""
    if (
        not isinstance(literal, ast.body.BodySimpleLiteral)
        or isinstance(literal.literal, ast.literals.LiteralBoolean)
        or literal.literal.sign != ast.literals.Sign.Single
        or has_several_values(literal.literal)
    ):
        return None

    lit = literal.literal

    # Build #false
    false_lit = ast.literals.LiteralBoolean(
        library, lit.location, ast.literals.Sign.NoSign, False
    )

    # Create conditional literal: #false : r(X)
    return ast.body.BodyConditionalLiteral(
        library,
        lit.location,
        false_lit,
        [lit.update(library, sign=ast.literals.Sign.NoSign)],
    )


def _project(library: Library, literal: ast.literals.Literal) -> ast.literals.Literal:
    """
    Turn the anonymous variables among the arguments of an atom into projections.

    Clingo does this itself, but not in negated literals, where it reports them as unsafe.
    """
    if not isinstance(literal, ast.literals.LiteralSymbolic):
        return literal
    original: Any = literal.atom
    atom = positive_atom(original)
    if not isinstance(atom, ast.terms.TermFunction):
        return literal
    (entry,) = atom.pool
    arguments = [
        (
            ast.terms.Projection(library, argument.location)
            if isinstance(argument, ast.terms.TermVariable) and argument.anonymous
            else argument
        )
        for argument in entry.arguments
    ]
    new: Any = atom.update(library, pool=[ast.terms.ArgumentTuple(library, arguments)])
    if atom is not original:
        new = original.update(library, right=new)
    return literal.update(library, atom=new)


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


def restore_negation(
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


def rewrite_negated_body_literals(
    context: RewriteContext, statement: ast.statements.Statement
) -> ast.statements.Statement:
    """Rewrite the negated body literals of a statement."""
    if not isinstance(
        statement,
        StatementWithBody,
    ):
        return statement
    new_body = transform_iterable(
        context.lib.library, statement.body, negate_as_conditional
    )
    if new_body is None:
        return statement
    return statement.update(context.lib.library, body=new_body)
