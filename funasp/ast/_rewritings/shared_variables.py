"""
Reuse of variables for equal function terms.

Unnesting replaces each occurrence of a function by its own variable. For
``a :- p(f(X)), q(f(X)).`` this gives

    a :- p(FUN), q(FUN2), f(X) = FUN, f(X) = FUN2.

Since functions are unique, both variables have the same value in every answer set.
Clingo does not know this and grounds the rule for all pairs of values that ``f(X)``
may have. Hence, this module keeps only one variable for each term:

    a :- p(FUN), q(FUN), f(X) = FUN.

If the program names the value itself, as in ``f(X) = Y``, then ``Y`` is used.

The equations in the body of a statement hold for the whole statement, so that their
variables are used in the elements of its aggregates and theory atoms and in its
conditional literals as well. The equations in a condition only hold there. Terms that
may have several values, like ``f(1..2)`` or ``f(_)``, keep their own variables.
"""

from typing import Any, Iterable, Sequence

from clingo_funasp import ast
from clingo_funasp.core import Library

from funasp.ast._rewritings.collectors import collect_variables
from funasp.util.ast import AST, contains, is_interval_or_pool

#: The variable that stands for the value of each term.
_Values = dict[ast.terms.TermOrProjection, ast.terms.TermVariable]


def _may_differ(node: AST) -> bool:
    """Return whether two occurrences of a term may stand for different terms."""
    return contains(
        node,
        lambda child: isinstance(child, ast.terms.Projection)
        or (isinstance(child, ast.terms.TermVariable) and child.anonymous)
        or (isinstance(child, ast.terms.TermFunction) and child.external)
        or is_interval_or_pool(child),
    )


def _equated_variable(literal: Any) -> ast.terms.TermVariable | None:
    """Return the variable on the right of an equation that is not negated."""
    if (
        isinstance(literal, ast.literals.LiteralComparison)
        and literal.sign != ast.literals.Sign.Single
        and len(literal.right) == 1
        and literal.right[0].relation == ast.literals.Relation.Equal
        and isinstance(variable := literal.right[0].term, ast.terms.TermVariable)
    ):
        return variable
    return None


def _equation(
    literal: Any,
) -> tuple[ast.terms.TermOrProjection, ast.terms.TermVariable] | None:
    """Return the sides of a literal ``f(t) = V``, or None for other literals."""
    is_wrapped = isinstance(literal, ast.body.BodySimpleLiteral)
    inner: Any = literal.literal if is_wrapped else literal
    variable = _equated_variable(inner)
    if (
        variable is None
        or variable.anonymous
        or inner.sign != ast.literals.Sign.NoSign
        or not isinstance(inner.left, ast.terms.TermFunction | ast.terms.TermSymbolic)
        or _may_differ(inner.left)
    ):
        return None
    return inner.left, variable


class _VariableSharer:
    """Merge the variables of equal terms in a statement."""

    def __init__(self, library: Library, generated: set[str]) -> None:
        """Initialize with the names of the variables that may be replaced."""
        self.library = library
        self.generated = generated

    def _rename(self, node: Any, old: str, new: str) -> Any:
        """Replace a variable in a node."""

        def rename(child: Any) -> Any:
            if isinstance(
                child, ast.terms.TermVariable | ast.theory.TheoryTermVariable
            ):
                return (
                    child.update(self.library, name=new) if child.name == old else None
                )
            return child.transform(self.library, rename)

        return rename(node) or node

    def _find_pair(
        self, literals: Iterable[Any], outer: _Values
    ) -> tuple[str, str] | None:
        """
        Return a generated variable and another one with the same value.

        The first one is to be replaced, so it cannot belong to the ``outer`` scope.
        """
        values = dict(outer)
        replaceable = self.generated - {variable.name for variable in outer.values()}
        for literal in literals:
            if (equation := _equation(literal)) is None:
                continue
            term, variable = equation
            known = values.setdefault(term, variable)
            if known.name == variable.name:
                continue
            if variable.name in replaceable:
                return variable.name, known.name
            if known.name in replaceable:
                return known.name, variable.name
        return None

    def _is_implied(self, literal: Any, values: _Values) -> bool:
        """Return whether a literal ``f(t) = _ : C`` holds because ``f(t)`` has a value."""
        if not isinstance(literal, ast.body.BodyConditionalLiteral):
            return False
        main: Any = literal.literal
        variable = _equated_variable(main)
        if variable is None or not variable.anonymous:
            return False
        equations = filter(None, map(_equation, literal.condition))
        return main.left in values or any(main.left == term for term, _ in equations)

    def share(self, node: Any, name: str, outer: _Values) -> tuple[Any, _Values]:
        """
        Merge the variables in the scope of the literals in an attribute of a node.

        Returns the new node and the values that are known in this scope, which include
        the ones of the ``outer`` scope.
        """
        while pair := self._find_pair(getattr(node, name), outer):
            node = self._rename(node, *pair)
        values = dict(outer)
        literals: list[Any] = []
        for literal in getattr(node, name):
            if equation := _equation(literal):
                term, variable = equation
                if term in values and values[term].name == variable.name:
                    continue
                values.setdefault(term, variable)
            literals.append(literal)
        return node.update(self.library, **{name: literals}), values

    def share_in_statement(self, statement: Any) -> Any:
        """Merge the variables in the body first and then in each condition."""
        values: _Values = {}
        if hasattr(statement, "body"):
            statement, values = self.share(statement, "body", values)

        def visit(node: Any) -> Any:
            if hasattr(node, "condition"):
                return self.share(node, "condition", values)[0]
            return node.transform(self.library, visit)

        statement = visit(statement) or statement
        if hasattr(statement, "body"):
            body = [lit for lit in statement.body if not self._is_implied(lit, values)]
            statement = statement.update(self.library, body=body)
        return statement


def share_variables(
    library: Library, statement: ast.statements.Statement, generated: set[str]
) -> ast.statements.Statement:
    """
    Use the same variable for equal function terms of a statement.

    Only the ``generated`` variables are replaced, which unnesting introduced.
    """
    if not generated:
        return statement
    result = _VariableSharer(library, generated).share_in_statement(statement)
    assert isinstance(result, ast.statements.Statement)
    return result


def share_equations(
    library: Library, equations: Sequence[ast.literals.LiteralComparison]
) -> list[ast.literals.LiteralComparison]:
    """
    Use the same variable for equal terms in equations like ``f(X) = FUN``.

    Unnesting has generated the variables on the right and uses them nowhere else than
    on the left of other equations.
    """
    if len(equations) < 2:
        return list(equations)
    location = equations[0].location
    false = ast.literals.LiteralBoolean(
        library, location, ast.literals.Sign.NoSign, False
    )
    rule = ast.statements.StatementRule(
        library,
        location,
        ast.head.HeadSimpleLiteral(library, false),
        [ast.body.BodySimpleLiteral(library, equation) for equation in equations],
    )
    generated = set[str]().union(
        *(collect_variables(equation.right[0].term) for equation in equations)
    )
    shared: Any = share_variables(library, rule, generated)
    return [literal.literal for literal in shared.body]
