"""
Lifting of negated condition literals over intensional functions.

A negated literal such as ``not p(f(X))`` holds if ``f(X)`` is undefined or its
value is not in ``p``. Inside a condition it cannot be unnested in place: in
``not p(FUN), f(X) = FUN`` the equation requires ``f(X)`` to be defined, and a
condition cannot contain a nested conditional literal. Hence, the literal is
replaced by ``not AUXi(X)``, where the auxiliary rule ``AUXi(X) :- p(f(X)).``
contains it positively. Doubly negated literals are treated in the same way,
also directly in a rule or in the body of a weak constraint: ``not not p(f(X))``
becomes ``not not AUXi(X)``. Unnesting it in place would leave the variable for
the value of ``f(X)`` unsafe. (Singly negated body literals are turned into
conditional literals instead.)

This applies to the conditions of body aggregates, conditional body literals,
choices, head aggregates and optimization statements. Conditions in disjunctive
heads are left alone, since functions are rejected there.

A set aggregate like ``{ not p(f(X)) : q(X) }`` abbreviates a ``#count``
aggregate whose tuples represent the literals. As ``f(X)`` may be undefined, the
tuple contains the variables of the literal instead of the function values:
``{ not AUXi(X) : q(X) }`` counts each ``X`` once.

Variables that the literal itself does not bind, like ``Y`` in
``not f(X) < Y``, are bound by adding the positive literals of the surrounding
condition and body to the auxiliary rule. This preserves the meaning because
the replaced literal only matters where these literals hold.
"""

from dataclasses import dataclass
from typing import Any, Iterable, Sequence

from clingo_funasp import ast, symbol

from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.literals import (
    UnnestFunctionsInLiteralsTransformer,
    unnest_functions,
)
from funasp.util.ast import AST, FreshVariableGenerator, create_literal

_Condition = Sequence[ast.literals.Literal]
_Body = Sequence[ast.body.BodyLiteral]


def _variables(nodes: Iterable[AST]) -> set[str]:
    """Collect the names of the named variables in the given nodes."""
    return {name for node in nodes for name in collect_variables(node)} - {"_"}


def _is_positive(literal: ast.body.BodyLiteral) -> bool:
    """Return whether a body literal is a simple literal without negation."""
    return (
        isinstance(literal, ast.body.BodySimpleLiteral)
        and literal.literal.sign == ast.literals.Sign.NoSign
    )


def _assigned_variables(literal: ast.body.BodyLiteral) -> set[str]:
    """Return the variables that a body aggregate assigns, like ``N`` in ``N = #count{...}``."""
    if (
        not isinstance(literal, ast.body.BodyAggregate | ast.body.BodySetAggregate)
        or literal.sign != ast.literals.Sign.NoSign
    ):
        return set()
    return {
        guard.term.name
        for guard in (literal.left, literal.right)
        if guard is not None
        and guard.relation == ast.literals.Relation.Equal
        and isinstance(guard.term, ast.terms.TermVariable)
    }


@dataclass
class _ConditionLifter:
    """Lift the negated condition literals of one statement."""

    context: RewriteContext

    def __post_init__(self) -> None:
        """Initialize the list of generated auxiliary rules."""
        self.library = self.context.lib.library
        self.auxiliary: list[ast.statements.Statement] = []

    def _is_intensional(self, node: AST) -> bool:
        """Return whether the node is a term over an intensional function."""
        return isinstance(
            node, ast.terms.TermFunction | ast.terms.TermSymbolic
        ) and UnnestFunctionsInLiteralsTransformer(
            self.library,
            self.context.intensional_functions,
            FreshVariableGenerator(),
        )._is_intensional_term(
            node
        )

    def _needs_lifting(self, literal: ast.literals.Literal) -> bool:
        """Return whether a negated literal has a function that must be unnested."""
        if literal.sign == ast.literals.Sign.NoSign:
            return False
        _, comparisons = unnest_functions(
            self.library,
            literal,
            self.context.intensional_functions,
            FreshVariableGenerator(),
        )
        return bool(comparisons)

    def _is_definedness_test(self, literal: ast.literals.Literal) -> bool:
        """
        Return whether a literal is a negated test like ``not f(X) = _``.

        Clingo reports the anonymous variable as unsafe where such a literal is
        the main literal of an element or the head of a rule.
        """
        return (
            isinstance(literal, ast.literals.LiteralComparison)
            and literal.sign != ast.literals.Sign.NoSign
            and "_" in collect_variables(literal)
            and any(
                self._is_intensional(term)
                for term in (literal.left, *(guard.term for guard in literal.right))
            )
        )

    def _bound_variables(self, node: AST) -> set[str]:
        """
        Return variables that are surely bound by a positive occurrence of the literal.

        These are the ones that occur as arguments of the atom or of an
        intensional function, but not only within arithmetic terms.
        """
        bound: set[str] = set()

        def visit(node: AST, binding: bool) -> None:
            if isinstance(node, ast.terms.TermVariable):
                if binding:
                    bound.add(node.name)
                return
            if isinstance(node, ast.terms.TermSymbolic):
                return
            if self._is_intensional(node) or isinstance(
                node, ast.literals.LiteralSymbolic
            ):
                binding = True
            elif not isinstance(
                node,
                ast.terms.TermFunction | ast.terms.TermTuple | ast.terms.ArgumentTuple,
            ):
                binding = False
            node.visit(visit, binding)

        visit(node, False)
        return bound

    def _add_rule(
        self, location: Any, variables: Iterable[str], body: _Body
    ) -> ast.literals.LiteralSymbolic:
        """
        Add a rule deriving a fresh auxiliary atom from the body and return the atom.

        The atom also has the parameters of the program part as arguments, so
        that grounding the part again does not redefine it.
        """
        arguments: list[ast.terms.Term] = [
            ast.terms.TermSymbolic(
                self.library, location, symbol.Function(self.library, name)
            )
            for name in self.context.program_parameters
        ]
        arguments.extend(
            ast.terms.TermVariable(self.library, location, name)
            for name in sorted(variables)
        )
        atom = create_literal(
            self.library,
            ast.terms.TermFunction(
                self.library,
                location,
                self.context.lib.fresh_auxiliary_name(),
                [ast.terms.ArgumentTuple(self.library, arguments)],
            ),
        )
        assert isinstance(atom, ast.literals.LiteralSymbolic)
        rule = ast.statements.StatementRule(
            self.library,
            location,
            ast.head.HeadSimpleLiteral(self.library, atom),
            body,
        )
        # The body may contain aggregates with negated conditions itself.
        self.auxiliary.append(self.rewrite_statement(rule))
        return atom

    def _binding_literals(
        self, literal: ast.literals.Literal, condition: _Condition, body: _Body
    ) -> list[ast.body.BodyLiteral]:
        """Return the surrounding positive literals, which bind the literal's variables."""
        local = [lit for lit in condition if lit.sign == ast.literals.Sign.NoSign]
        result: list[ast.body.BodyLiteral] = [
            ast.body.BodySimpleLiteral(self.library, lit) for lit in local
        ]
        positive = [lit for lit in body if _is_positive(lit)]
        used = _variables([literal, *local])
        relevant = used | _variables(positive)
        assignments = [lit for lit in body if _assigned_variables(lit) & relevant]
        if not assignments:
            return result + positive
        # Local variables of these aggregates may have the same name as local
        # variables of the condition. A separate rule keeps them apart.
        provided = _variables(positive).union(*map(_assigned_variables, assignments))
        atom = self._add_rule(
            literal.location, used & provided, [*positive, *assignments]
        )
        return [*result, ast.body.BodySimpleLiteral(self.library, atom)]

    def _lift(
        self, literal: ast.literals.Literal, condition: _Condition, body: _Body
    ) -> ast.literals.Literal:
        """Replace a literal by an auxiliary atom with the same negation."""
        positive = literal.update(self.library, sign=ast.literals.Sign.NoSign)
        variables = _variables([literal])
        rule_body: list[ast.body.BodyLiteral] = [
            ast.body.BodySimpleLiteral(self.library, positive)
        ]
        if not variables <= self._bound_variables(positive):
            rule_body.extend(self._binding_literals(literal, condition, body))
        atom = self._add_rule(literal.location, variables, rule_body)
        return atom.update(self.library, sign=literal.sign)

    def _rewrite_condition(
        self, condition: _Condition, body: _Body
    ) -> list[ast.literals.Literal] | None:
        """Lift the literals of a condition within the given body."""
        if not any(map(self._needs_lifting, condition)):
            return None
        return [
            (
                self._lift(literal, [*condition[:i], *condition[i + 1 :]], body)
                if self._needs_lifting(literal)
                else literal
            )
            for i, literal in enumerate(condition)
        ]

    def _rewrite_main(
        self, literal: ast.literals.Literal, condition: _Condition, body: _Body
    ) -> ast.literals.Literal | None:
        """Lift the main literal of an aggregate element or a rule head."""
        if self._needs_lifting(literal) or self._is_definedness_test(literal):
            return self._lift(literal, condition, body)
        return None

    def _rewrite_node(self, node: Any, body: _Body) -> Any:
        """Lift the conditions of a head, a body literal or an optimize statement."""
        if isinstance(node, ast.body.BodySimpleLiteral | ast.head.HeadSimpleLiteral):
            if node.literal.sign != ast.literals.Sign.Double:
                return node
            lifted = self._rewrite_main(node.literal, [], body)
            return node.update(self.library, literal=lifted) if lifted else node
        if isinstance(node, ast.body.BodyConditionalLiteral):
            return self._rewrite_element(node, body)
        if isinstance(
            node,
            ast.body.BodyAggregate
            | ast.body.BodySetAggregate
            | ast.head.HeadAggregate
            | ast.head.HeadSetAggregate
            | ast.statements.StatementOptimize,
        ):
            elements = [self._rewrite_element(elem, body) for elem in node.elements]
            if any(new is not old for new, old in zip(elements, node.elements)):
                return node.update(self.library, elements=elements)
        return node

    def _rewrite_element(self, element: Any, body: _Body) -> Any:
        """
        Lift the condition of an aggregate element or conditional literal.

        The main literals of set aggregates, choices and head aggregates are part
        of the condition once clingo expands them, so they are lifted as well.
        """
        update: dict[str, Any] = {}
        condition = self._rewrite_condition(element.condition, body)
        if condition is not None:
            update["condition"] = condition
        if isinstance(
            element, ast.aggregates.SetAggregateElement | ast.head.HeadAggregateElement
        ):
            literal = self._rewrite_main(element.literal, element.condition, body)
            if literal is not None:
                update["literal"] = literal
        return element.update(self.library, **update) if update else element

    def rewrite_statement(
        self, statement: ast.statements.Statement
    ) -> ast.statements.Statement:
        """Lift all conditions of a statement, collecting the auxiliary rules."""
        if isinstance(statement, ast.statements.StatementOptimize):
            rewritten = self._rewrite_node(statement, [])
            assert isinstance(rewritten, ast.statements.StatementOptimize)
            return rewritten
        if not isinstance(
            statement,
            ast.statements.StatementRule | ast.statements.StatementWeakConstraint,
        ):
            return statement
        body = list(statement.body)
        update: dict[str, Any] = {}
        new_body = [
            self._rewrite_node(literal, [*body[:i], *body[i + 1 :]])
            for i, literal in enumerate(body)
        ]
        if any(new is not old for new, old in zip(new_body, body)):
            update["body"] = new_body
        if isinstance(statement, ast.statements.StatementRule):
            head = self._rewrite_node(statement.head, body)
            if head is not statement.head:
                update["head"] = head
        return statement.update(self.library, **update) if update else statement


def lift_negated_conditions(
    context: RewriteContext, statement: ast.statements.Statement
) -> list[ast.statements.Statement]:
    """
    Lift negated condition literals over intensional functions into auxiliary rules.

    Returns the rewritten statement followed by the auxiliary rules.
    """
    lifter = _ConditionLifter(context)
    rewritten = lifter.rewrite_statement(statement)
    return [rewritten, *lifter.auxiliary]
