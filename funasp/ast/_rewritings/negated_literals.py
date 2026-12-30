"""
Rewriting of negated body literals.

Single-negation body literals ``not l`` are rewritten into the conditional
literal ``#false : l`` so that later unnesting of intensional functions inside
them can use anonymous projections. Literals with a pool or interval are left to
:mod:`~funasp.ast._rewritings.negated_conditions`.
"""

from clingo_funasp import ast
from clingo_funasp.core import Library

from funasp.ast import transform_iterable
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.types import StatementWithBody
from funasp.util.ast import has_several_values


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
