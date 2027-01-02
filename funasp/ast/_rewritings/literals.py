"""
Term-level unnesting of intensional functions inside literals.

A nested intensional function term is replaced by a fresh ``FUN`` variable and
an equality comparison linking the term to the variable is recorded, to be
placed by the statement-level driver (``funasp.ast._rewritings.unnesting``).
"""

from functools import singledispatchmethod
from typing import Any, List, Set, TypeVar

from clingo_funasp import ast, symbol
from clingo_funasp.core import Library
from clingo_funasp.symbol import Symbol

from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.types import SymbolSignature
from funasp.util.ast import (
    AST,
    FreshVariableGenerator,
    make_equation,
    positive_atom,
)
from funasp.util.iterables import map_none

AST_T = TypeVar(
    "AST_T",
    ast.terms.ArgumentTuple,
    ast.body.BodyAggregate,
    ast.body.BodyAggregateElement,
    ast.body.BodyConditionalLiteral,
    ast.body.BodySetAggregate,
    ast.body.BodySimpleLiteral,
    ast.head.HeadAggregate,
    ast.head.HeadAggregateElement,
    ast.head.HeadConditionalLiteral,
    ast.head.HeadDisjunction,
    ast.head.HeadSetAggregate,
    ast.head.HeadSimpleLiteral,
    ast.literals.LeftGuard,
    ast.literals.LiteralBoolean,
    ast.literals.LiteralComparison,
    ast.literals.LiteralSymbolic,
    ast.statements.OptimizeElement,
    ast.statements.OptimizeTuple,
    ast.literals.RightGuard,
    ast.aggregates.SetAggregateElement,
    ast.terms.TermAbsolute,
    ast.terms.TermBinaryOperation,
    ast.terms.TermFunction,
    ast.terms.TermSymbolic,
    ast.terms.TermTuple,
    ast.terms.TermUnaryOperation,
    ast.terms.TermVariable,
)


def is_intensional_term(
    term: AST | Symbol, intensional_functions: Set[SymbolSignature]
) -> bool:
    """Return whether a node is a term over an intensional function."""
    if isinstance(term, ast.terms.TermFunction):
        # An external function like ``@f(X)`` is computed by a script.
        return not term.external and any(
            SymbolSignature(term.name, len(entry.arguments)) in intensional_functions
            for entry in term.pool
        )
    if isinstance(term, ast.terms.TermSymbolic):
        term = term.symbol
    return (
        isinstance(term, Symbol)
        and term.type == symbol.SymbolType.Function
        and SymbolSignature(term.name, len(term.arguments)) in intensional_functions
    )


def is_definedness_test(
    literal: ast.literals.Literal, intensional_functions: Set[SymbolSignature]
) -> bool:
    """
    Return whether a literal is a test like ``f(X) = _``, possibly negated.

    Clingo reports the anonymous variable as unsafe where such a literal is
    the main literal of an element or the head of a rule.
    """
    return (
        isinstance(literal, ast.literals.LiteralComparison)
        and "_" in collect_variables(literal)
        and any(
            is_intensional_term(term, intensional_functions)
            for term in (literal.left, *(guard.term for guard in literal.right))
        )
    )


def has_function(
    lib: Library,
    literal: ast.literals.Literal,
    intensional_functions: Set[SymbolSignature],
    *,
    is_nested: bool = False,
) -> bool:
    """
    Return whether a literal has an intensional function.

    With ``is_nested``, the left side of an equation like ``f(X) = 1`` does not count.
    """
    _, comparisons = unnest_functions(
        lib,
        literal,
        intensional_functions,
        FreshVariableGenerator(),
        unnest_left_guard_equality=not is_nested,
    )
    return bool(comparisons)


def unnest_functions[
    T: (
        ast.literals.LiteralBoolean
        | ast.literals.LiteralComparison
        | ast.literals.LiteralSymbolic
    )
](
    lib: Library,
    node: T,
    intensional_functions: Set[SymbolSignature],
    variable_generator: FreshVariableGenerator,
    *,
    outer: bool = True,
    unnest_left_guard_equality: bool = False,
) -> tuple[T | None, List[ast.literals.LiteralComparison]]:
    """
    Unnest intensional functions in a given rule and return the list of generated comparisons.
    """
    transformer = UnnestFunctionsInLiteralsTransformer(
        lib,
        intensional_functions,
        variable_generator,
        unnest_left_guard_equality,
    )

    new_node = transformer.unnest(
        node,
        outer,
    )
    return new_node, transformer.unnested_functions


class UnnestFunctionsInLiteralsTransformer:
    """
    Recursively unnest intensional functions in Clingo AST.
    """

    def __init__(
        self,
        lib: Library,
        intensional_functions: Set[SymbolSignature],
        variable_generator: FreshVariableGenerator,
        unnest_left_guard_equality: bool = False,
    ):
        """Initialize the literal unnesting transformer and its state."""
        self.lib = lib
        self.intensional_functions = intensional_functions
        self.var_gen = variable_generator
        self.unnested_functions: List[ast.literals.LiteralComparison] = []
        self.unnest_left_guard_equality = unnest_left_guard_equality

    def pop_all_unnested_functions(self) -> List[ast.literals.LiteralComparison]:
        """Return and clear the comparisons generated during unnesting."""
        unnested = self.unnested_functions
        self.unnested_functions = []
        return unnested

    def _is_intensional_term(self, term: AST | Symbol) -> bool:
        """Return whether the given term is an intensional function term."""
        return is_intensional_term(term, self.intensional_functions)

    @singledispatchmethod
    def unnest(
        self,
        node: AST_T,
        outer: bool = True,
    ) -> AST_T | None:
        """
        Unnest intensional functions in the given AST node.
        It returns a new node if changes were made, or None otherwise.
        """
        return node.transform(self.lib, self.unnest, outer)

    @unnest.register
    def _(
        self,
        node: ast.literals.LiteralSymbolic,
        outer: bool = True,
    ) -> ast.literals.LiteralSymbolic | None:
        """Unnest intensional functions inside a symbolic literal."""
        return node.transform(self.lib, self.unnest_atom)

    def unnest_positive[L: ast.literals.Literal](self, literal: L) -> L | None:
        """
        Unnest functions in the literal of a condition unless it is negated.

        A negated literal also holds if one of its functions is undefined, which
        an equation in the condition would exclude. Such a literal is lifted later (see
        :mod:`~funasp.ast._rewritings.negated_conditions`). Only ``not 1 = f(X)``, which needs
        no equation, becomes ``not f(X) = 1``.
        """
        if literal.sign == ast.literals.Sign.NoSign:
            return self.unnest(literal)
        new, comparisons = unnest_functions(
            self.lib, literal, self.intensional_functions, FreshVariableGenerator()
        )
        return None if comparisons else new

    def unnest_atom(self, atom: Any) -> Any | None:
        """
        Unnest intensional functions in the arguments of an atom.

        The predicate itself is not a function, also in ``-p(X)``, whose classical negation
        is a unary minus in the AST.
        """
        positive = positive_atom(atom)
        new = self._unnest_term(positive, outer=True)
        if new is None or positive is atom:
            return new
        return atom.update(self.lib, right=new)

    def _flip_equality(
        self,
        node: ast.literals.LiteralComparison,
    ) -> ast.literals.LiteralComparison:
        """
        Flip sides of an equality comparison.
        """
        left = node.right[0].term
        right = [node.right[0].update(self.lib, term=node.left)]
        return node.update(self.lib, left=left, right=right)

    @unnest.register
    def _(
        self,
        node: ast.literals.LiteralComparison,
        outer: bool = True,
    ) -> ast.literals.LiteralComparison | None:
        """
        Normalize comparisons to have intensional functions on the left side of equality only
        """
        outer_left = False
        is_new_node = False
        # Special case: equality with a single right guard
        if (
            len(node.right) == 1
            and node.right[0].relation == ast.literals.Relation.Equal
        ):
            # Flip if intensional only on right-hand side
            if not self._is_intensional_term(node.left) and self._is_intensional_term(
                node.right[0].term
            ):
                node = self._flip_equality(node)
                is_new_node = True

            if not self.unnest_left_guard_equality:
                outer_left = True

        left = self.unnest(node.left, outer_left)
        right = map_none(
            lambda rg: rg.transform(self.lib, self.unnest, outer=False),
            node.right,
        )
        update = {}
        if left is not None:
            update["left"] = left
        if right is not None:
            update["right"] = right
        if not update:
            return node if is_new_node else None
        return node.update(self.lib, **update)

    @unnest.register
    def _(
        self,
        node: ast.terms.TermOrProjection,
        outer: bool = True,
    ) -> ast.terms.TermOrProjection | None:
        """Replace intensional function terms by fresh variables, innermost first."""
        return self._unnest_term(node, outer)

    def _has_intensional(self, value: Symbol) -> bool:
        """Return whether an intensional function occurs in a symbol."""
        return self._is_intensional_term(value) or (
            value.type in (symbol.SymbolType.Function, symbol.SymbolType.Tuple)
            and any(map(self._has_intensional, value.arguments))
        )

    def _expand_symbol(self, term: ast.terms.TermSymbolic) -> ast.terms.Term:
        """Turn a symbol whose arguments have intensional functions into a term."""
        value = term.symbol
        if value.type not in (
            symbol.SymbolType.Function,
            symbol.SymbolType.Tuple,
        ) or not any(map(self._has_intensional, value.arguments)):
            return term
        entry = ast.terms.ArgumentTuple(
            self.lib,
            [
                ast.terms.TermSymbolic(self.lib, term.location, a)
                for a in value.arguments
            ],
        )
        if value.type == symbol.SymbolType.Tuple:
            return ast.terms.TermTuple(self.lib, term.location, [entry])
        return ast.terms.TermFunction(self.lib, term.location, value.name, [entry])

    def _unnest_term(self, node: Any, outer: bool = False) -> Any | None:
        """Unnest a term or a part of one; an ``outer`` term itself is kept."""
        if isinstance(
            node,
            ast.terms.TermVariable
            | ast.terms.Projection
            | ast.terms.FormatFieldLiteral,
        ):
            return None
        term = node
        if isinstance(node, ast.terms.TermSymbolic):
            term = self._expand_symbol(node)
        if not isinstance(term, ast.terms.TermSymbolic):
            term = term.transform(self.lib, self._unnest_term) or term
        if not outer and self._is_intensional_term(node):
            fresh = self.var_gen.fresh_variable(self.lib, node.location, "FUN")
            self.unnested_functions.append(
                make_equation(self.lib, node.location, term, fresh)
            )
            return fresh
        return None if term is node else term

    @unnest.register
    def _(
        self,
        node: ast.statements.OptimizeTuple,
        outer: bool = True,
    ) -> ast.statements.OptimizeTuple | None:
        """Unnest intensional functions that occur inside optimize tuples."""
        return node.transform(self.lib, self.unnest, outer=False)
