"""
Rewriting of functional equalities into prefixed predicate literals.

The parser does not touch body occurrences of intensional functions: an
equality ``f(t) = v`` (written by the user or produced by unnesting) stays a
plain comparison. This step rewrites every such equality whose signature is
intensional into the predicate literal ``Ff(t,v)``, completing the encoding.
Comparisons over non-intensional functions are left untouched, so no
restoration step is needed afterwards.
"""

from functools import singledispatchmethod
from typing import AbstractSet, cast

from clingo_funasp import ast
from clingo_funasp.core import Library

from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.types import SymbolSignature
from funasp.util.ast import AST, function_arguments_ast, is_function


class ComparisonTransformer:
    """
    Rewrites intensional functional equalities into prefixed predicate literals.
    """

    def __init__(
        self,
        library: Library,
        intensional_functions: AbstractSet[SymbolSignature],
        prefix: str = "F",
        tested_functions: set[SymbolSignature] | None = None,
        projected_functions: AbstractSet[SymbolSignature] = frozenset(),
    ) -> None:
        """
        Initialize the transformer with the set of intensional functions.

        The functions in equalities with an anonymous variable, like ``f(X) = _``, are
        added to ``tested_functions``. For ``projected_functions``, the variable is
        turned into a projection. Clingo does not do this if the equality is the only
        literal of a body, as in ``p(X) :- f(X) = _.``
        """
        self.library = library
        self.intensional_functions = intensional_functions
        self.prefix = prefix
        self.tested_functions = (
            tested_functions if tested_functions is not None else set()
        )
        self.projected_functions = projected_functions

    @singledispatchmethod
    def _dispatch(self, node: AST) -> AST | None:
        """
        Visit an AST node and recurse into its children.
        """
        return node.transform(self.library, self._dispatch)

    @_dispatch.register
    def _(
        self, node: ast.literals.LiteralComparison
    ) -> ast.literals.LiteralSymbolic | None:
        """Rewrite functional equalities in literals into prefixed predicate literals."""
        assert len(node.right) >= 1, "Comparison must have at least one guard."
        if (
            not is_function(node.left)
            or len(node.right) != 1
            or node.right[0].relation != ast.literals.Relation.Equal
        ):
            return None
        name, arguments = function_arguments_ast(self.library, node.left)
        function = SymbolSignature(name, len(arguments))
        if function not in self.intensional_functions:
            return None
        value: ast.terms.TermOrProjection = node.right[0].term
        if isinstance(value, ast.terms.TermVariable) and value.anonymous:
            self.tested_functions.add(function)
            if function in self.projected_functions:
                value = ast.terms.Projection(self.library, value.location)
        return ast.literals.LiteralSymbolic(
            self.library,
            node.location,
            node.sign,
            ast.terms.TermFunction(
                self.library,
                node.location,
                f"{self.prefix}{name}",
                [ast.terms.ArgumentTuple(self.library, [*arguments, value])],
            ),
        )

    @_dispatch.register
    def _(
        self, node: ast.body.BodyConditionalLiteral
    ) -> ast.body.BodyConditionalLiteral | None:
        """
        Rewrite functional equalities in a conditional literal.

        An anonymous value in the main literal, as in ``f(X) = _ : q(X)``, is
        turned into a projection. Clingo does this itself everywhere except in
        this position, where it reports the variable as unsafe.
        """
        new_node = node.transform(self.library, self._dispatch)
        if new_node is None or not isinstance(
            node.literal, ast.literals.LiteralComparison
        ):
            return new_node
        value = node.literal.right[0].term
        literal = new_node.literal
        if (
            not isinstance(literal, ast.literals.LiteralSymbolic)
            or not isinstance(value, ast.terms.TermVariable)
            or not value.anonymous
        ):
            return new_node
        assert isinstance(literal.atom, ast.terms.TermFunction)
        projection = ast.terms.Projection(self.library, value.location)
        (entry,) = literal.atom.pool
        arguments = [*entry.arguments[:-1], projection]
        atom = literal.atom.update(
            self.library, pool=[ast.terms.ArgumentTuple(self.library, arguments)]
        )
        return new_node.update(
            self.library, literal=literal.update(self.library, atom=atom)
        )

    def rewrite(self, node: ast.statements.Statement) -> ast.statements.Statement:
        """Rewrite all intensional functional equalities in a statement."""
        result = self._dispatch(node) or node
        return cast(ast.statements.Statement, result)


def prefix_comparisons(
    context: RewriteContext,
    statement: ast.statements.Statement,
) -> ast.statements.Statement:
    """Rewrite intensional functional equalities in a single statement."""
    transformer = ComparisonTransformer(
        context.lib.library,
        context.intensional_functions,
        context.prefix_function,
        context.tested_functions,
        context.projected_functions,
    )
    return transformer.rewrite(statement)
