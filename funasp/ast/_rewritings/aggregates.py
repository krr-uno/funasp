"""
Normalization of aggregate assignments.

The parser desugars ``f(t) := #agg{ e1; ... } :- B.`` into the head aggregate
``Ff(t) = #agg { e1': NONE: c1; ... } :- B.`` whose left guard carries the
prefixed function (without the value slot). This module normalizes it into a
simple assignment head with a body aggregate::

    Ff(t,W) :- B; W = #agg{ e1': c1; ... }.

where ``W`` is a fresh variable, matching the old pipeline's
``normalize_assignment_aggregates`` output.

This step runs before the prefix renaming pass and after the ``#some``
rewriting, so the left-guard prefix is the parser's literal ``F``.
"""

from typing import Sequence

from clingo_funasp import ast

from funasp.ast import PARSER_PREFIX
from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.context import RewriteContext
from funasp.util.ast import FreshVariableGenerator


def rewrite_assignment_aggregates(
    context: RewriteContext, statement: ast.statements.Statement
) -> list[ast.statements.Statement]:
    """
    Rewrite an aggregate assignment head into a simple head plus body aggregate.

    Returns one statement per pool entry on the left guard, so
    ``f(a;b) := #sum{...}`` yields one statement for ``f(a)`` and one for ``f(b)``.
    Other statements pass through unchanged as a one-element list.
    """
    prefix = PARSER_PREFIX
    if not isinstance(statement, ast.statements.StatementRule) or not isinstance(
        head := statement.head, ast.head.HeadAggregate
    ):
        return [statement]
    left = head.left
    if (
        left is None
        or not isinstance(left.term, ast.terms.TermFunction)
        or not left.term.name.startswith(prefix)
    ):
        return [statement]
    assert left.relation == ast.literals.Relation.Equal
    assert head.right is None

    return [
        _rewrite_pool_entry(context, statement, head, left.term.name, entry.arguments)
        for entry in left.term.pool
    ]


def _rewrite_pool_entry(
    context: RewriteContext,
    statement: ast.statements.StatementRule,
    head: ast.head.HeadAggregate,
    name: str,
    arguments: Sequence[ast.terms.Term | ast.terms.Projection],
) -> ast.statements.Statement:
    """Build the statement for a single pool entry of an aggregate assignment."""
    library = context.lib.library

    used_variables = collect_variables(statement)
    fresh_variable_generator = FreshVariableGenerator(used_variables)
    fresh_variable = fresh_variable_generator.fresh_variable(
        library, head.location, "W"
    )

    atom = ast.terms.TermFunction(
        library,
        head.location,
        name,
        [ast.terms.ArgumentTuple(library, [*arguments, fresh_variable])],
    )
    new_head = ast.head.HeadSimpleLiteral(
        library,
        ast.literals.LiteralSymbolic(
            library, head.location, ast.literals.Sign.NoSign, atom
        ),
    )

    # The parser fills the literal slot of the elements with a placeholder;
    # the body aggregate keeps only the tuple and the condition.
    body_elements = [
        ast.body.BodyAggregateElement(
            library, element.location, list(element.tuple), list(element.condition)
        )
        for element in head.elements
    ]
    body_aggregate = ast.body.BodyAggregate(
        library,
        head.location,
        ast.literals.Sign.NoSign,
        ast.literals.LeftGuard(library, fresh_variable, ast.literals.Relation.Equal),
        head.function,
        body_elements,
        None,
    )
    new_body: list[ast.body.BodyLiteral] = [*statement.body, body_aggregate]
    return statement.update(library, head=new_head, body=new_body)
