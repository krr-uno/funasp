"""
Moving doubly negated atoms from the head to the body.

A rule like ``not not p(f) :- q.`` is the constraint ``:- q, not p(f).`` Clingo moves the
atom at the end of the rewriting. This is too late for terms that may be undefined:
the steps before would treat ``not p(f)`` in a body differently, where it holds if ``f``
is undefined. Hence, the atom is moved before any other step, so that both programs
have the same meaning.

A rule like ``not p(f) :- q.`` stands for ``:- q, not not p(f).`` Clingo's rewriting is enough
there, since neither of them has an effect if ``f`` is undefined. Comparisons stay in
the head as well. They are only imposed if their functions are defined.
"""

from clingo_funasp import ast

from funasp.ast._rewritings.context import RewriteContext


def move_negated_heads(
    context: RewriteContext, statement: ast.statements.Statement
) -> ast.statements.Statement:
    """Turn a rule like ``not not p(X) :- q(X).`` into ``:- q(X), not p(X).``"""
    if (
        not isinstance(statement, ast.statements.StatementRule)
        or not isinstance(statement.head, ast.head.HeadSimpleLiteral)
        or not isinstance(
            literal := statement.head.literal, ast.literals.LiteralSymbolic
        )
        or literal.sign != ast.literals.Sign.Double
    ):
        return statement
    library = context.lib.library
    false = ast.literals.LiteralBoolean(
        library, literal.location, ast.literals.Sign.NoSign, False
    )
    negated = literal.update(library, sign=ast.literals.Sign.Single)
    return statement.update(
        library,
        head=ast.head.HeadSimpleLiteral(library, false),
        body=[*statement.body, ast.body.BodySimpleLiteral(library, negated)],
    )
