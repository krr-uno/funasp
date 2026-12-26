"""
Unnesting of intensional functions over the prefixed clingo representation.

A term ``f(t)`` whose signature is intensional and which occurs in a nested
position is replaced by a fresh ``FUN`` variable, and the equality
``f(t) = FUN`` is appended to the enclosing body or condition. The
term-level logic lives in ``funasp.ast._rewritings.literals``; this module
provides the statement-level driver over plain clingo nodes (heads are
already prefixed atoms).
"""

from functools import singledispatchmethod
from typing import Any, List, Set

from clingo_funasp import ast
from clingo_funasp.core import Library

from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.literals import (
    UnnestFunctionsInLiteralsTransformer,
    unnest_functions,
)
from funasp.ast._rewritings.types import SymbolSignature
from funasp.util.ast import FreshVariableGenerator, make_equation
from funasp.util.iterables import map_none


class StatementUnnestTransformer:
    """
    Performs statement-level rewriting by applying `unnest_functions`
    across all relevant AST substructures.
    """

    def __init__(
        self,
        lib: Library,
        intensional_functions: Set[SymbolSignature],
    ):
        """Initialize the statement-level unnesting transformer."""
        self.lib = lib
        self.intensional_functions = intensional_functions

    def transform_statement(
        self, node: ast.statements.Statement
    ) -> ast.statements.Statement:
        """
        Entrypoint for rewriting an entire statement.
        """
        used = collect_variables(node)
        var_gen = FreshVariableGenerator(used)
        self.head_literal_transformer = UnnestFunctionsInLiteralsTransformer(
            self.lib,
            self.intensional_functions,
            var_gen,
            unnest_left_guard_equality=True,
        )
        self.body_literal_transformer = UnnestFunctionsInLiteralsTransformer(
            self.lib, self.intensional_functions, var_gen
        )
        self.definedness_literals: List[ast.body.BodyConditionalLiteral] = []
        return self._rewrite(node, var_gen)

    def _pop_generated_body_literals(self) -> List[ast.body.BodyLiteral]:
        """Return and clear the literals that unnesting adds to the statement body."""
        comparisons = [
            *self.head_literal_transformer.pop_all_unnested_functions(),
            *self.body_literal_transformer.pop_all_unnested_functions(),
        ]
        definedness = self.definedness_literals
        self.definedness_literals = []
        return [
            *(ast.body.BodySimpleLiteral(self.lib, comp) for comp in comparisons),
            *definedness,
        ]

    def _intensional_entries(
        self, term: ast.terms.TermOrProjection
    ) -> ast.terms.TermOrProjection:
        """Drop the entries of a pooled function term that are not intensional."""
        if not isinstance(term, ast.terms.TermFunction):
            return term
        pool = [
            arguments
            for arguments in term.pool
            if SymbolSignature(term.name, len(arguments.arguments))
            in self.intensional_functions
        ]
        return term.update(self.lib, pool=pool)

    def _add_definedness_literals(
        self,
        node: ast.body.BodyConditionalLiteral,
        condition: List[ast.literals.Literal],
        comparisons: List[ast.literals.LiteralComparison],
    ) -> None:
        """
        Require the functions in the main literal of a conditional literal to be defined.

        For ``p(f(X)) : q(X)`` this records ``f(X) = _ : q(X)``. Comparisons are
        ordered innermost first, so each one may use the variables of the
        preceding ones, which therefore belong to its condition.
        """
        for i, comparison in enumerate(comparisons):
            location = comparison.location
            anonymous = ast.terms.TermVariable(self.lib, location, "_", anonymous=True)
            function = self._intensional_entries(comparison.left)
            assert isinstance(function, ast.terms.Term)
            self.definedness_literals.append(
                ast.body.BodyConditionalLiteral(
                    self.lib,
                    node.location,
                    make_equation(
                        self.lib, location, function, anonymous, node.literal.sign
                    ),
                    [*condition, *comparisons[:i]],
                )
            )

    @singledispatchmethod
    def _rewrite_literal[
        T: (
            ast.body.BodyLiteral,
            ast.head.HeadLiteral,
        )
    ](
        self, node: T, var_gen: FreshVariableGenerator
    ) -> T | None:
        """Default: leave the node, such as a theory atom, unchanged."""
        return None

    @_rewrite_literal.register
    def _(
        self,
        node: ast.body.BodySimpleLiteral,
        var_gen: FreshVariableGenerator,
    ) -> ast.body.BodySimpleLiteral | ast.body.BodyConditionalLiteral | None:
        """Rewrite a simple body literal, turning negated rewrites into conditional literals."""
        if node.literal.sign != ast.literals.Sign.Single:
            literal = self.body_literal_transformer.unnest(node.literal)
            if literal is None:
                return None
            return node.update(self.lib, literal=literal)
        else:
            literal, comparisons = unnest_functions(
                self.lib, node.literal, self.intensional_functions, var_gen
            )
            if not comparisons:
                return None

            assert isinstance(
                literal,
                ast.literals.LiteralBoolean
                | ast.literals.LiteralComparison
                | ast.literals.LiteralSymbolic,
            )
            false_lit = ast.literals.LiteralBoolean(
                self.lib, literal.location, ast.literals.Sign.NoSign, False
            )
            literal = literal.update(self.lib, sign=ast.literals.Sign.NoSign)
            condition = [literal, *comparisons]
            return ast.body.BodyConditionalLiteral(
                self.lib, literal.location, false_lit, condition
            )

    @_rewrite_literal.register
    def _(
        self,
        node: ast.body.BodyConditionalLiteral,
        var_gen: FreshVariableGenerator,
    ) -> ast.body.BodyConditionalLiteral | None:
        """
        Rewrite a conditional literal and append any generated comparisons to its condition.

        The comparisons generated for the main literal must stay inside the
        condition because their variables may be local to the conditional
        literal: ``p(f(X)) : q(X)`` becomes ``p(FUN) : q(X), f(X) = FUN``. On its
        own, this would hold vacuously where ``f(X)`` is undefined, but an atom
        over an undefined function is false. Hence, unless the main literal is
        negated, the functions are additionally required to be defined.
        """
        condition: List[ast.literals.Literal] = []
        condition_comps: List[ast.literals.LiteralComparison] = []
        is_new_condition = False
        for cond in node.condition:
            new_cond, comps = unnest_functions(
                self.lib,
                cond,
                self.intensional_functions,
                var_gen,
                allowed_in_negated_literals=False,
            )
            if new_cond is not None:
                is_new_condition = True
                condition.append(new_cond)
                condition_comps.extend(comps)
            else:
                condition.append(cond)
        condition.extend(condition_comps)

        literal, literal_comps = unnest_functions(
            self.lib, node.literal, self.intensional_functions, var_gen
        )
        if literal is None and not is_new_condition:
            return None
        # The equations bind the fresh variables, so they are always positive.
        literal_comps = [
            comp.update(self.lib, sign=ast.literals.Sign.NoSign)
            for comp in literal_comps
        ]
        if node.literal.sign != ast.literals.Sign.Single:
            self._add_definedness_literals(node, condition, literal_comps)
        return node.update(
            self.lib,
            literal=literal if literal is not None else node.literal,
            condition=[*condition, *literal_comps],
        )

    # Aggregates
    #
    # The constrained type parameter makes mypy check the body once per
    # aggregate type, so it knows that, e.g., a ``HeadAggregate`` gets
    # ``HeadAggregateElement``s back. singledispatch cannot dispatch on a type
    # parameter, so the classes are registered explicitly.
    @_rewrite_literal.register(ast.body.BodyAggregate)
    @_rewrite_literal.register(ast.body.BodySetAggregate)
    @_rewrite_literal.register(ast.head.HeadAggregate)
    @_rewrite_literal.register(ast.head.HeadSetAggregate)
    def _[
        A: (
            ast.body.BodyAggregate,
            ast.body.BodySetAggregate,
            ast.head.HeadAggregate,
            ast.head.HeadSetAggregate,
        )
    ](
        self,
        node: A,
        var_gen: FreshVariableGenerator,
    ) -> A | None:
        """Rewrite aggregate nodes by unnesting their elements and guards."""
        new_elements = map_none(
            lambda elem: self._rewrite_literal(elem, var_gen), node.elements
        )

        new_left = (
            self.body_literal_transformer.unnest(node.left, outer=False)
            if node.left
            else None
        )
        new_right = (
            self.body_literal_transformer.unnest(node.right, outer=False)
            if node.right
            else None
        )

        if new_elements is None and new_left is None and new_right is None:
            return None
        return node.update(
            self.lib,
            left=new_left if new_left is not None else node.left,
            right=new_right if new_right is not None else node.right,
            elements=new_elements if new_elements is not None else node.elements,
        )

    @_rewrite_literal.register
    def _(
        self,
        node: ast.body.BodyAggregateElement | ast.head.HeadAggregateElement,
        var_gen: FreshVariableGenerator,
    ) -> ast.body.BodyAggregateElement | ast.head.HeadAggregateElement | None:
        """Rewrite aggregate elements by unnesting tuples, conditions, and literals."""
        transformer = UnnestFunctionsInLiteralsTransformer(
            self.lib,
            self.intensional_functions,
            var_gen,
            allowed_in_negated_literals=False,
        )
        update: dict[str, Any] = {}
        if tuple_ := map_none(lambda t: transformer.unnest(t, outer=False), node.tuple):
            update["tuple"] = tuple_
        if condition := map_none(
            lambda c: transformer.unnest(c, outer=False), node.condition
        ):
            update["condition"] = condition

        if isinstance(node, ast.head.HeadAggregateElement):
            literal = transformer.unnest(node.literal)
            if literal is not None:
                update["literal"] = literal

        if extra := transformer.pop_all_unnested_functions():
            condition = condition or list(node.condition)
            condition.extend(extra)
            update["condition"] = condition
        return node.update(self.lib, **update) if update else None

    @_rewrite_literal.register
    def _(
        self,
        node: ast.aggregates.SetAggregateElement,
        var_gen: FreshVariableGenerator,
    ) -> ast.aggregates.SetAggregateElement | None:
        """Rewrite a set aggregate element by unnesting its literal and condition."""
        transformer = UnnestFunctionsInLiteralsTransformer(
            self.lib,
            self.intensional_functions,
            var_gen,
            allowed_in_negated_literals=False,
        )
        update: dict[str, Any] = {}
        literal = transformer.unnest(node.literal)
        if literal is not None:
            update["literal"] = literal
        if condition := map_none(
            lambda c: transformer.unnest(c, outer=False), node.condition
        ):
            update["condition"] = condition
        if extra := transformer.pop_all_unnested_functions():
            condition = condition or list(node.condition)
            condition.extend(extra)
            update["condition"] = condition
        return node.update(self.lib, **update) if update else None

    @_rewrite_literal.register
    def _(
        self,
        node: ast.statements.OptimizeElement,
        var_gen: FreshVariableGenerator,
    ) -> ast.statements.OptimizeElement | None:
        """Rewrite an optimize element and append any generated comparisons to its condition."""
        transformer = UnnestFunctionsInLiteralsTransformer(
            self.lib,
            self.intensional_functions,
            var_gen,
            allowed_in_negated_literals=False,
        )
        update: dict[str, Any] = {}
        tuple = transformer.unnest(node.tuple)
        if tuple is not None:
            update["tuple"] = tuple
        if condition := map_none(
            lambda c: transformer.unnest(c, outer=False), node.condition
        ):
            update["condition"] = condition
        if extra := transformer.pop_all_unnested_functions():
            condition = condition or list(node.condition)
            condition.extend(extra)
            update["condition"] = condition
        return node.update(self.lib, **update) if update else None

    @_rewrite_literal.register
    def _(
        self, node: ast.head.HeadSimpleLiteral, var_gen: FreshVariableGenerator
    ) -> ast.head.HeadSimpleLiteral | None:
        """Rewrite a simple head literal by unnesting intensional functions within it."""
        return self.head_literal_transformer.unnest(node)

    @_rewrite_literal.register
    def _(
        self, node: ast.head.HeadDisjunction, var_gen: FreshVariableGenerator
    ) -> ast.head.HeadDisjunction | None:
        """
        Rewrite the disjuncts of a disjunctive head.

        Plain disjuncts are treated like simple heads: their comparisons go to
        the rule body. Conditional disjuncts keep them in their own condition.
        """
        elements = map_none(
            lambda elem: (
                self._rewrite_literal(elem, var_gen)
                if isinstance(elem, ast.head.HeadConditionalLiteral)
                else self.head_literal_transformer.unnest(elem)
            ),
            node.elements,
        )
        return node.update(self.lib, elements=elements) if elements else None

    @_rewrite_literal.register
    def _(
        self, node: ast.head.HeadConditionalLiteral, var_gen: FreshVariableGenerator
    ) -> ast.head.HeadConditionalLiteral | None:
        """Rewrite a conditional disjunct, keeping its comparisons in its condition."""
        transformer = UnnestFunctionsInLiteralsTransformer(
            self.lib,
            self.intensional_functions,
            var_gen,
            unnest_left_guard_equality=True,
            allowed_in_negated_literals=False,
        )
        update: dict[str, Any] = {}
        literal = transformer.unnest(node.literal)
        if literal is not None:
            update["literal"] = literal
        # Equalities in the condition stay in place, as in any other condition.
        transformer.unnest_left_guard_equality = False
        condition = map_none(transformer.unnest, node.condition)
        comparisons = transformer.pop_all_unnested_functions()
        if condition or comparisons:
            update["condition"] = [*(condition or node.condition), *comparisons]
        return node.update(self.lib, **update) if update else None

    @singledispatchmethod
    def _rewrite(
        self, node: ast.statements.Statement, _: FreshVariableGenerator
    ) -> ast.statements.Statement:
        """Default: return node unchanged."""
        return node

    # Rule Statements
    @_rewrite.register
    def _(
        self, node: ast.statements.StatementRule, var_gen: FreshVariableGenerator
    ) -> ast.statements.StatementRule:
        """Rewrite a rule statement and append any residual comparisons to its body."""
        new_head = self._rewrite_literal(node.head, var_gen)

        new_body_literals: List[ast.body.BodyLiteral] = []

        are_new_body_literals = False
        for lit in node.body:
            new_lit = self._rewrite_literal(lit, var_gen)
            if new_lit is None:
                new_body_literals.append(lit)
            else:
                new_body_literals.append(new_lit)
                are_new_body_literals = True

        if new_head is None and not are_new_body_literals:
            return node

        new_body_literals.extend(self._pop_generated_body_literals())

        update = {}
        if new_head is not None:
            update["head"] = new_head
        if new_body_literals:
            update["body"] = new_body_literals
        return node.update(self.lib, **update)

    @_rewrite.register
    def _(
        self, node: ast.statements.StatementOptimize, var_gen: FreshVariableGenerator
    ) -> ast.statements.StatementOptimize:
        """Rewrite all optimize elements in an optimize statement."""
        new_elements = map_none(
            lambda elem: self._rewrite_literal(elem, var_gen), node.elements
        )
        if new_elements is None:
            return node
        return node.update(self.lib, elements=new_elements)

    @_rewrite.register
    def _(
        self,
        node: ast.statements.StatementWeakConstraint,
        var_gen: FreshVariableGenerator,
    ) -> ast.statements.StatementWeakConstraint:
        """Rewrite a weak constraint by unnesting its tuple and body literals."""
        transformer = UnnestFunctionsInLiteralsTransformer(
            self.lib,
            self.intensional_functions,
            var_gen,
            allowed_in_negated_literals=False,
        )
        update: dict[str, Any] = {}
        tuple = transformer.unnest(node.tuple)
        if tuple is not None:
            update["tuple"] = tuple
        comps_1 = transformer.pop_all_unnested_functions()

        new_body_literals: List[ast.body.BodyLiteral] = []
        are_new_body_literals = False

        for lit in node.body:
            # Conditional literals and aggregates have local variables, so they are
            # rewritten as in rule bodies.
            new_lit = (
                transformer.unnest(lit)
                if isinstance(lit, ast.body.BodySimpleLiteral)
                else self._rewrite_literal(lit, var_gen)
            )
            if new_lit is None:
                new_body_literals.append(lit)
            else:
                new_body_literals.append(new_lit)
                are_new_body_literals = True

        new_body_literals_from_comps: List[ast.body.BodyLiteral] = []

        if are_new_body_literals:
            new_body_literals_from_comps.extend(new_body_literals)
        else:
            new_body_literals_from_comps.extend(node.body)
        comps_2 = transformer.pop_all_unnested_functions()

        if not update and not are_new_body_literals:
            return node

        if comps_1:
            new_body_literals_from_comps.extend(
                map(lambda c: ast.body.BodySimpleLiteral(self.lib, c), comps_1)
            )

        if comps_2:
            new_body_literals_from_comps.extend(
                map(lambda c: ast.body.BodySimpleLiteral(self.lib, c), comps_2)
            )

        new_body_literals_from_comps.extend(self._pop_generated_body_literals())

        update["body"] = new_body_literals_from_comps

        return node.update(self.lib, **update)


def unnest_statement(
    context: RewriteContext,
    statement: ast.statements.Statement,
) -> ast.statements.Statement:
    """Unnest intensional functions in a single statement."""
    transformer = StatementUnnestTransformer(
        context.lib.library, context.intensional_functions
    )
    return transformer.transform_statement(statement)
