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

from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.negated_conditions import ConditionLifter
from funasp.ast._rewritings.negated_literals import restore_negation
from funasp.ast._rewritings.types import StatementWithBody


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
    bound = ConditionLifter(context).variables_bound_by(statement.body)
    body = [
        restore_negation(library, literal, bound) or literal
        for literal in statement.body
    ]
    return statement.update(library, body=body)
