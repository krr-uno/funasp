"""
Unnesting of intensional functions over the prefixed clingo representation.

A term ``f(t)`` whose signature is intensional and which occurs in a nested
position is replaced by a fresh ``FUN`` variable, and the equality
``f(t) = FUN`` is appended to the enclosing body or condition. Afterwards,
equal terms get the same variable (``funasp.ast._rewritings.shared_variables``).
Negated literals also hold if a function in them is undefined. They stay as they are
until ``funasp.ast._rewritings.negated_conditions`` moves them to rules of their own. The
term-level logic lives in ``funasp.ast._rewritings.literals``; this module
provides the statement-level driver over plain clingo nodes (heads are
already prefixed atoms).
"""

from functools import singledispatchmethod
from typing import Any, List

from clingo_funasp import ast

from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.literals import (
    UnnestFunctionsInLiteralsTransformer,
    has_function,
    is_definedness_test,
    unnest_functions,
)
from funasp.ast._rewritings.pools import has_alternatives
from funasp.ast._rewritings.shared_variables import share_variables
from funasp.ast._rewritings.theory_atoms import TheoryAtomUnnester
from funasp.util.ast import (
    FreshVariableGenerator,
    RewritingException,
    SemanticError,
    is_constraint,
    is_test_for_value,
    true_over_variables,
)
from funasp.util.iterables import map_none


def _is_negated(node: Any) -> bool:
    """Return whether a literal or an aggregate is negated, possibly twice."""
    return getattr(node, "sign", ast.literals.Sign.NoSign) != ast.literals.Sign.NoSign


class StatementUnnestTransformer:
    """
    Performs statement-level rewriting by applying `unnest_functions`
    across all relevant AST substructures.
    """

    def __init__(
        self,
        context: RewriteContext,
    ):
        """Initialize the statement-level unnesting transformer."""
        self.context = context
        self.lib = context.lib.library
        self.intensional_functions = context.intensional_functions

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
        # A constraint derives nothing, so that equations in the body cannot be circular.
        self.derives_nothing = is_constraint(node)
        statement = self._rewrite(node, var_gen)
        return share_variables(self.lib, statement, var_gen.used - used)

    def _binds_variables(self, literal: ast.literals.Literal) -> bool:
        """
        Return whether the functions in a literal like ``not not p(f(X))`` bind variables.

        This is the case for atoms in constraints and weak constraints.
        """
        return (
            self.derives_nothing
            and literal.sign == ast.literals.Sign.Double
            and isinstance(literal, ast.literals.LiteralSymbolic)
        )

    def _pop_generated_body_literals(self) -> List[ast.body.BodyLiteral]:
        """Return and clear the literals that unnesting adds to the statement body."""
        comparisons = [
            *self.head_literal_transformer.pop_all_unnested_functions(),
            *self.body_literal_transformer.pop_all_unnested_functions(),
        ]
        return [ast.body.BodySimpleLiteral(self.lib, comp) for comp in comparisons]

    @singledispatchmethod
    def _rewrite_literal[
        T: (
            ast.body.BodyLiteral,
            ast.head.HeadLiteral,
        )
    ](
        self, node: T, var_gen: FreshVariableGenerator
    ) -> T | None:
        """Default: leave the node unchanged."""
        return None  # pragma: no cover

    @_rewrite_literal.register(ast.body.BodyTheoryAtom)
    @_rewrite_literal.register(ast.head.HeadTheoryAtom)
    def _[A: (ast.body.BodyTheoryAtom, ast.head.HeadTheoryAtom)](
        self, node: A, var_gen: FreshVariableGenerator
    ) -> A | None:
        """Rewrite a theory atom, whose terms have their own representation."""
        unnester = TheoryAtomUnnester(self.context, var_gen)
        if _is_negated(node):
            assert isinstance(node, ast.body.BodyTheoryAtom)
            return unnester.unnest_conditions(node)
        atom, comparisons = unnester.unnest(node)
        self.body_literal_transformer.unnested_functions.extend(comparisons)
        return atom

    @_rewrite_literal.register
    def _(
        self,
        node: ast.body.BodySimpleLiteral,
        var_gen: FreshVariableGenerator,
    ) -> ast.body.BodySimpleLiteral | None:
        """Rewrite a simple body literal, leaving equations for the body."""
        literal = (
            self.body_literal_transformer.unnest(node.literal)
            if self._binds_variables(node.literal)
            else self.body_literal_transformer.unnest_positive(node.literal)
        )
        return None if literal is None else node.update(self.lib, literal=literal)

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
        literal: ``p(f(X)) : q(X)`` becomes ``p(FUN) : q(X), f(X) = FUN``. Hence,
        like for arithmetic in clingo, nothing is required where ``f(X)`` is undefined.
        This includes comparisons, so that ``f(X) = 1 : q(X)`` becomes
        ``FUN = 1 : q(X), f(X) = FUN``, as in the head of a rule. The test ``f(X) = _``
        is left in place.
        """
        transformer = UnnestFunctionsInLiteralsTransformer(
            self.lib, self.intensional_functions, var_gen
        )
        new_condition = map_none(transformer.unnest_positive, node.condition)
        condition = [
            *(new_condition or node.condition),
            *transformer.pop_all_unnested_functions(),
        ]
        literal, literal_comps = unnest_functions(
            self.lib,
            node.literal,
            self.intensional_functions,
            var_gen,
            unnest_left_guard_equality=node.literal.sign != ast.literals.Sign.Single
            and not is_test_for_value(node.literal),
        )
        if literal is None and new_condition is None:
            return None
        # The equations bind the fresh variables, so they are always positive.
        literal_comps = [
            comp.update(self.lib, sign=ast.literals.Sign.NoSign)
            for comp in literal_comps
        ]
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
            if node.left and not _is_negated(node)
            else None
        )
        new_right = (
            self.body_literal_transformer.unnest(node.right, outer=False)
            if node.right and not _is_negated(node)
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
        original = node
        if isinstance(node, ast.head.HeadAggregateElement):
            node = self._move_comparison(node)
        transformer = UnnestFunctionsInLiteralsTransformer(
            self.lib,
            self.intensional_functions,
            var_gen,
        )
        update: dict[str, Any] = {}
        if tuple_ := map_none(lambda t: transformer.unnest(t, outer=False), node.tuple):
            update["tuple"] = tuple_
        if condition := map_none(transformer.unnest_positive, node.condition):
            update["condition"] = condition

        if isinstance(node, ast.head.HeadAggregateElement):
            literal = transformer.unnest_positive(node.literal)
            if literal is not None:
                update["literal"] = literal

        if extra := transformer.pop_all_unnested_functions():
            condition = condition or list(node.condition)
            condition.extend(extra)
            update["condition"] = condition
        if update:
            return node.update(self.lib, **update)
        return None if node is original else node

    @_rewrite_literal.register
    def _(
        self,
        node: ast.aggregates.SetAggregateElement,
        var_gen: FreshVariableGenerator,
    ) -> ast.aggregates.SetAggregateElement | None:
        """
        Rewrite a set aggregate element by unnesting its literal and condition.

        The equations bind the fresh variables, so they are always positive. Negated
        comparisons and elements with alternatives are left for later.
        """
        if has_alternatives(self.lib, node):
            return None
        original = node
        node = self._move_comparison(node)
        transformer = UnnestFunctionsInLiteralsTransformer(
            self.lib,
            self.intensional_functions,
            var_gen,
        )
        update: dict[str, Any] = {}
        # Clingo represents a negated atom by its terms, whose functions need a value.
        literal = (
            transformer.unnest(node.literal)
            if isinstance(node.literal, ast.literals.LiteralSymbolic)
            else transformer.unnest_positive(node.literal)
        )
        if literal is not None:
            update["literal"] = literal
        if condition := map_none(transformer.unnest_positive, node.condition):
            update["condition"] = condition
        if extra := transformer.pop_all_unnested_functions():
            condition = condition or list(node.condition)
            condition.extend(
                comp.update(self.lib, sign=ast.literals.Sign.NoSign) for comp in extra
            )
            update["condition"] = condition
        if update:
            return node.update(self.lib, **update)
        return None if node is original else node

    def _move_comparison[
        E: (ast.aggregates.SetAggregateElement, ast.head.HeadAggregateElement)
    ](
        self, element: E
    ) -> E:
        """
        Move a comparison over functions from the main literal to the condition.

        This turns ``f(X) = 1 : q(X)`` into ``(X,) = (X,) : q(X), f(X) = 1``. Clingo counts
        comparisons by their variables, which stay the same. In head aggregates, whose
        elements have a tuple, the main literal becomes ``#true``.
        """
        literal = element.literal
        if (
            not isinstance(literal, ast.literals.LiteralComparison)
            or _is_negated(literal)
            or not has_function(self.lib, literal, self.intensional_functions)
        ):
            return element
        main: ast.literals.Literal
        if isinstance(element, ast.head.HeadAggregateElement):
            main = ast.literals.LiteralBoolean(
                self.lib, literal.location, ast.literals.Sign.NoSign, True
            )
        else:
            main = true_over_variables(self.lib, literal)
        return element.update(
            self.lib, literal=main, condition=[*element.condition, literal]
        )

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
        )
        update: dict[str, Any] = {}
        tuple = transformer.unnest(node.tuple)
        if tuple is not None:
            update["tuple"] = tuple
        if condition := map_none(transformer.unnest_positive, node.condition):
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
        """
        Rewrite a simple head literal by unnesting intensional functions within it.

        The test ``f(X) = _`` becomes ``not not f(X) = _``. Both require ``f(X)`` to be defined,
        while an equation for ``f(X)`` in the body would only impose the head if it is.
        """
        literal = node.literal
        if is_test_for_value(literal) and is_definedness_test(
            literal, self.intensional_functions
        ):
            if literal.sign == ast.literals.Sign.NoSign:
                double = literal.update(self.lib, sign=ast.literals.Sign.Double)
                return node.update(self.lib, literal=double)
            if literal.sign == ast.literals.Sign.Double:
                return None
        return self.head_literal_transformer.unnest(node)

    @_rewrite_literal.register
    def _(
        self, node: ast.head.HeadDisjunction, var_gen: FreshVariableGenerator
    ) -> None:
        """
        Reject intensional functions in a disjunctive head.

        This includes the conditions of its elements. A conditional literal in
        the head is a disjunction too, even if it is the only element.
        """
        errors: List[SemanticError] = []
        for element in node.elements:
            literals = (
                [element.literal, *element.condition]
                if isinstance(element, ast.head.HeadConditionalLiteral)
                else [element]
            )
            for literal in literals:
                _, comparisons = unnest_functions(
                    self.lib,
                    literal,
                    self.intensional_functions,
                    var_gen,
                    unnest_left_guard_equality=True,
                )
                errors.extend(
                    SemanticError(
                        comparison.location,
                        "intensional functions are not allowed in disjunctions or "
                        f"conditional literals in rule heads: '{comparison.left}'",
                    )
                    for comparison in comparisons
                )
        if errors:
            raise RewritingException(errors)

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
        """Rewrite the head and body of a rule."""
        head = self._rewrite_literal(node.head, var_gen)
        return self._rewrite_directive(node, var_gen, {"head": head})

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
        """Rewrite the tuple and body of a weak constraint."""
        unnest = self.head_literal_transformer.unnest
        return self._rewrite_directive(node, var_gen, {"tuple": unnest(node.tuple)})

    # Directives
    def _rewrite_directive[
        D: (
            ast.statements.StatementEdge,
            ast.statements.StatementExternal,
            ast.statements.StatementHeuristic,
            ast.statements.StatementProject,
            ast.statements.StatementShow,
            ast.statements.StatementRule,
            ast.statements.StatementWeakConstraint,
        )
    ](
        self,
        node: D,
        var_gen: FreshVariableGenerator,
        terms: dict[str, Any],
    ) -> D:
        """
        Rewrite the body of a directive and add the equations for its terms.

        The terms are the attributes in which functions have been unnested, with
        ``None`` for the ones that are unchanged.
        """
        update = {name: term for name, term in terms.items() if term is not None}
        rewritten = [self._rewrite_literal(literal, var_gen) for literal in node.body]
        if not update and not any(rewritten):
            return node
        body: List[ast.body.BodyLiteral] = [
            new or old for new, old in zip(rewritten, node.body)
        ]
        update["body"] = [*body, *self._pop_generated_body_literals()]
        return node.update(self.lib, **update)

    @_rewrite.register
    def _(
        self, node: ast.statements.StatementShow, var_gen: FreshVariableGenerator
    ) -> ast.statements.StatementShow:
        """Rewrite ``#show p(f) : q.`` into ``#show p(FUN) : q, f = FUN.``"""
        unnest = self.head_literal_transformer.unnest
        return self._rewrite_directive(
            node, var_gen, {"term": unnest(node.term, outer=False)}
        )

    @_rewrite.register
    def _(
        self, node: ast.statements.StatementProject, var_gen: FreshVariableGenerator
    ) -> ast.statements.StatementProject:
        """Rewrite the atom and body of a ``#project`` directive."""
        atom = self.head_literal_transformer.unnest_atom(node.atom)
        return self._rewrite_directive(node, var_gen, {"atom": atom})

    @_rewrite.register
    def _(
        self, node: ast.statements.StatementExternal, var_gen: FreshVariableGenerator
    ) -> ast.statements.StatementExternal:
        """Rewrite the atom, body and truth value of an ``#external`` directive."""
        unnest = self.head_literal_transformer.unnest
        terms: dict[str, Any] = {
            "atom": self.head_literal_transformer.unnest_atom(node.atom)
        }
        if node.external_type is not None:
            terms["external_type"] = unnest(node.external_type, outer=False)
        return self._rewrite_directive(node, var_gen, terms)

    @_rewrite.register
    def _(
        self, node: ast.statements.StatementHeuristic, var_gen: FreshVariableGenerator
    ) -> ast.statements.StatementHeuristic:
        """Rewrite the atom, body and modifiers of a ``#heuristic`` directive."""
        unnest = self.head_literal_transformer.unnest
        terms: dict[str, Any] = {
            "atom": self.head_literal_transformer.unnest_atom(node.atom),
            "weight": unnest(node.weight, outer=False),
            "modifier": unnest(node.modifier, outer=False),
        }
        if node.priority is not None:
            terms["priority"] = unnest(node.priority, outer=False)
        return self._rewrite_directive(node, var_gen, terms)

    @_rewrite.register
    def _(
        self, node: ast.statements.StatementEdge, var_gen: FreshVariableGenerator
    ) -> ast.statements.StatementEdge:
        """Rewrite the vertices and body of an ``#edge`` directive."""
        unnest = self.head_literal_transformer.unnest
        pool = map_none(
            lambda edge: edge.transform(self.lib, unnest, outer=False), node.pool
        )
        return self._rewrite_directive(node, var_gen, {"pool": pool})


def unnest_statement(
    context: RewriteContext,
    statement: ast.statements.Statement,
) -> ast.statements.Statement:
    """Unnest intensional functions in a single statement."""
    return StatementUnnestTransformer(context).transform_statement(statement)
