"""
Lifting of negated condition literals over functions that may be undefined.

A negated literal such as ``not p(f(X))`` holds if ``f(X)`` is undefined or its
value is not in ``p``. Inside a condition it cannot be unnested in place: in
``not p(FUN), f(X) = FUN`` the equation requires ``f(X)`` to be defined, and a
condition cannot contain a nested conditional literal. Hence, the literal is
replaced by ``not AUXi(X)``, where the auxiliary rule ``AUXi(X) :- p(f(X)).``
contains it positively. Doubly negated literals are treated in the same way,
also directly in a rule or in the body of a directive: ``not not p(f(X))``
becomes ``not not AUXi(X)``. Unnesting it in place would make the rule depend positively
on ``f(X)``: ``f := 1 :- not not p(f).`` could not assign ``f`` anymore. A constraint derives
nothing, so that there ``:- not not p(f(X)).`` becomes ``:- f(X) = FUN, not not p(FUN).``, which
also binds ``X``. The same applies to atoms in weak constraints. (Singly negated body literals are turned into
conditional literals instead.)

Arithmetic terms are partial functions, too: ``X+1`` is undefined if ``X`` is not
a number, and then ``not p(X+1)`` holds. Clingo instead drops such an instance of
the condition. Hence, singly negated literals with arithmetic terms are lifted
even if they have no intensional function. (Doubly negated ones are false, for
which dropping the instance is correct.)

This applies to the conditions of body aggregates, conditional body literals,
choices, head aggregates and optimization statements. In disjunctive heads, only
literals without intensional functions are lifted, since the others are rejected
there.

Conditional literals without negation follow clingo, which drops the instances of
``p(X+1) : q(X)`` where ``X+1`` is undefined. They are not lifted.

Negated aggregates are lifted as well if a function or an arithmetic term that may
be undefined occurs in their bounds: ``not #count{...} = f(X)`` becomes ``not AUXi(X)`` with the rule
``AUXi(X) :- #count{...} = f(X).`` Unnesting the bound in place would require
``f(X)`` to be defined, but the literal holds if it is not. The same applies to
negated theory atoms like ``not &sum{x} <= f(X)`` or ``not &sum{x(X+1)} <= 3``.

An interval stands for several values, and as in clingo, ``not p(1..X)`` holds if
one of them is not in ``p``. It also holds if there is no value, like other negated
literals over undefined terms. In bodies and conditions, it becomes ``not AUXi(X)``
with the rule ``AUXi(X) :- _ = (1..X,), p(Y) : Y = 1..X.`` A single rule suffices however
many negated literals a body has, while a copy of the statement for each case would
lead to exponentially many. Every interval is replaced separately, so that
``not p(f(1..2))`` holds if ``f(1)`` or ``f(2)`` is undefined.

A pool is treated in the same way: ``not p(1;X)`` becomes ``not AUXi(X)`` with the rule
``AUXi(X) :- p(1), p(X).`` Pools and intervals in the bounds of negated aggregates
are treated like the ones in literals.

In bodies, variables that only occur in a negated literal are local to it, as in
``not p(X)``. For ``not p(X,1..2)``, which holds if there is no ``X`` for one of the values,
the rule is ``AUXi :- _ = (1..2,), AUXj(Y) : Y = 1..2.`` with
``AUXj(Y) :- p(X,Y), Y = 1..2.``

Clingcon adds up the elements of a theory atom even if they are equal. As with a pool,
``&sum{ x : not p(1..2) }`` counts ``x`` once for each value that is not in ``p``. The literal
becomes ``AUXi(Y)`` with the rule ``AUXi(Y) :- Y = 1..2, not p(Y).``

A set aggregate abbreviates a ``#count`` aggregate whose tuples represent the
literals. Clingo represents atoms by their terms and comparisons by their
variables. To get the result of the abbreviated aggregate:

- ``{ not p(f(X)) : q(X) }`` stands for ``#count{ 1,p(f(X)) : not p(f(X)), q(X) }``.
  It is unnested in place, which counts the values of ``f(X)`` and skips each
  ``X`` with an undefined ``f(X)``, for which there is no tuple.
- ``{ f(X) != 1 : q(X) }`` stands for ``#count{ 3,X : f(X) != 1, q(X) }``. In place,
  the comparison would range over the variable for the value of ``f(X)`` instead
  of ``X``. Hence, it becomes ``{ (X,) = (X,) : q(X), f(X) != 1 }``. Negated comparisons
  are lifted instead.

In a head, a comparison like ``f(X) = 1`` is a test, too. If it stayed in place, it
would become the atom ``Ff(X,1)``, which clingo would choose. In the condition, it
assigns nothing.

A pool does not change how often a comparison counts: ``{ X != (3;4) : q(X) }`` stands
for ``#count{ 3,X : X != 3, q(X); 3,X : X != 4, q(X) }``. It becomes
``{ (X,) = (X,) : AUXi(X) }`` with a rule like ``AUXi(X) :- X != 3, q(X).`` for each
alternative.

Some negated body literals stay conditional literals like ``#false : r(X+1)``, which
clingo treats as positive dependencies. This matters if the program has heads like
``r(X) : q(X)``, since clingo rejects them if ``q`` depends positively on ``r``. In these
programs, the literals become ``not AUXi(X)`` with the rule ``AUXi(X) :- r(X+1), q(X).``

Variables that the literal itself does not bind, like ``Y`` in
``not f(X) < Y``, are bound by adding the positive literals of the surrounding
condition and body to the auxiliary rule. This preserves the meaning because
the replaced literal only matters where these literals hold. Functions in the head
or in the bounds of an aggregate bind variables, too: ``s(f(X)) :- p(X+1) : q(Y).``
only matters where ``f(X)`` is defined. For variables that are not bound otherwise,
such an equation ``f(X) = FUN`` is added.
"""

from collections import Counter
from collections.abc import Collection
from dataclasses import dataclass
from typing import Any, Iterable, Mapping, Sequence, TypeIs

from clingo_funasp import ast, symbol
from clingo_funasp.core import Library

from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.literals import (
    UnnestFunctionsInLiteralsTransformer,
    is_intensional_term,
    unnest_functions,
)
from funasp.ast._rewritings.negated_literals import (
    negate_as_conditional,
    restore_negation,
)
from funasp.ast._rewritings.pools import PoolExpander, is_counted_by_variables
from funasp.ast._rewritings.shared_variables import share_equations
from funasp.ast._rewritings.theory_atoms import (
    TheoryAtom,
    TheoryAtomUnnester,
    theory_atom_signature,
)
from funasp.ast._rewritings.types import StatementWithBody, SymbolSignature
from funasp.util.ast import (
    AST,
    FreshVariableGenerator,
    create_literal,
    has_several_values,
    is_number,
    is_test_for_value,
    make_equation,
    positive_atom,
)

_Condition = Sequence[ast.literals.Literal]
_Body = Sequence[ast.body.BodyLiteral]
_Aggregate = ast.body.BodyAggregate | ast.body.BodySetAggregate
_BodyAtom = _Aggregate | ast.body.BodyTheoryAtom


def _variables(nodes: Iterable[AST]) -> set[str]:
    """Collect the names of the named variables in the given nodes."""
    return {name for node in nodes for name in collect_variables(node)} - {"_"}


def _has_partial_arithmetic(node: AST) -> bool:
    """
    Return whether a node contains an arithmetic term that may be undefined.

    This includes format strings like ``f"{X:x}"``, since not every value has the format.
    """
    found = False

    def visit(node: AST) -> None:
        nonlocal found
        if isinstance(node, ast.literals.LiteralSymbolic):
            node = positive_atom(node.atom)
        if isinstance(node, ast.terms.TermSymbolic | ast.terms.TermVariable):
            return
        if isinstance(
            node,
            ast.terms.TermAbsolute
            | ast.terms.TermBinaryOperation
            | ast.terms.TermUnaryOperation,
        ) and not is_number(node):
            found = True
            return
        if isinstance(node, ast.terms.FormatFieldExpression) and node.right.startswith(
            ":"
        ):
            found = True
            return
        node.visit(visit)

    visit(node)
    return found


def _replace_intervals(
    library: Library, node: Any, fresh: FreshVariableGenerator
) -> tuple[Any, list[ast.literals.LiteralComparison]]:
    """
    Replace the intervals without another interval inside by fresh variables.

    Returns the new node together with an equation like ``Y = 1..X`` for each interval.
    """
    equations: list[ast.literals.LiteralComparison] = []

    def replace(node: Any) -> Any:
        new = node.transform(library, replace)
        if (
            new is not None
            or not isinstance(node, ast.terms.TermBinaryOperation)
            or node.operator_type != ast.terms.BinaryOperator.Interval
        ):
            return new
        variable = fresh.fresh_variable(library, node.location, "Y")
        equations.append(make_equation(library, node.location, variable, node))
        return variable

    new = replace(node)
    return node if new is None else new, equations


def _outer_terms(literal: _BodyAtom) -> dict[str, Any]:
    """
    Return the terms outside of the elements of an aggregate by their attributes.

    These are its bounds or, for a theory atom, its name with the arguments. The guard
    of a theory atom has a term of the theory.
    """
    names = (
        ("name",) if isinstance(literal, ast.body.BodyTheoryAtom) else ("left", "right")
    )
    terms = {name: getattr(literal, name) for name in names}
    return {name: term for name, term in terms.items() if term is not None}


def _literals(element: Any) -> _Condition:
    """Return the condition of an element or conditional literal and its main literal."""
    literal = getattr(element, "literal", None)
    return [*element.condition, *([] if literal is None else [literal])]


def _is_negated_with_several_values(literal: ast.literals.Literal) -> bool:
    """Return whether a literal is a negated one with an interval or a pool."""
    return literal.sign == ast.literals.Sign.Single and has_several_values(literal)


def _coefficients(term: AST) -> tuple[dict[str, int], int] | None:
    """Return the coefficients and the constant of a linear term like ``2*X+1``."""
    if isinstance(term, ast.terms.TermVariable):
        return {term.name: 1}, 0
    if isinstance(term, ast.terms.TermSymbolic):
        if term.symbol.type != symbol.SymbolType.Number:
            return None
        return {}, term.symbol.number
    if isinstance(term, ast.terms.TermUnaryOperation):
        right = _coefficients(term.right)
        if right is None or term.operator_type != ast.terms.UnaryOperator.Minus:
            return None
        return {name: -value for name, value in right[0].items()}, -right[1]
    if not isinstance(term, ast.terms.TermBinaryOperation):
        return None
    left, right = _coefficients(term.left), _coefficients(term.right)
    if left is None or right is None:
        return None
    operator = term.operator_type
    if operator == ast.terms.BinaryOperator.Multiplication:
        if left[0] and right[0]:
            return None
        names, factor = (left[0], right[1]) if left[0] else (right[0], left[1])
        return {n: v * factor for n, v in names.items()}, left[1] * right[1]
    if operator == ast.terms.BinaryOperator.Plus:
        sign = 1
    elif operator == ast.terms.BinaryOperator.Minus:
        sign = -1
    else:
        return None
    result = dict(left[0])
    for name, value in right[0].items():
        result[name] = result.get(name, 0) + sign * value
    return result, left[1] + sign * right[1]


def _linear_variables(term: AST) -> set[str]:
    """Return the variable that the value of an arithmetic term like ``X+1`` binds."""
    coefficients = _coefficients(term)
    if coefficients is None or len(coefficients[0]) != 1:
        return set()
    return {name for name, value in coefficients[0].items() if value} - {"_"}


def _components(left: Any, right: Any) -> list[tuple[Any, Any]]:
    """
    Split an equation between tuples into the equations between their components.

    Like clingo, this sees that ``(X,Y+Z) = (2,3)`` binds ``X``.
    """
    if (
        isinstance(left, ast.terms.TermTuple)
        and isinstance(right, ast.terms.TermTuple)
        and len(left.pool) == len(right.pool) == 1
        and isinstance(left.pool[0], ast.terms.ArgumentTuple)
        and isinstance(right.pool[0], ast.terms.ArgumentTuple)
        and len(left.pool[0].arguments) == len(right.pool[0].arguments)
    ):
        pairs = zip(left.pool[0].arguments, right.pool[0].arguments)
        return [pair for first, second in pairs for pair in _components(first, second)]
    return [(left, right)]


def is_positive(
    literal: ast.body.BodyLiteral,
) -> TypeIs[ast.body.BodySimpleLiteral]:
    """Return whether a body literal is a simple literal without negation."""
    return (
        isinstance(literal, ast.body.BodySimpleLiteral)
        and literal.literal.sign == ast.literals.Sign.NoSign
    )


def assigned_variables(literal: ast.body.BodyLiteral) -> set[str]:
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


def global_variables(statement: ast.statements.Statement) -> set[str]:
    """
    Return the variables that are not local to a part of the statement.

    These parts are the elements of aggregates, conditional literals and negated
    literals. The latter are conditional literals already unless they have an interval
    or a pool.
    """
    nodes: list[Any] = []
    literals: list[Any] = []
    # Besides the literals, this includes the tuple of a weak constraint.
    statement.visit(literals.append)
    for literal in literals:
        if isinstance(
            literal,
            ast.body.BodyAggregate
            | ast.body.BodySetAggregate
            | ast.head.HeadAggregate
            | ast.head.HeadSetAggregate,
        ):
            nodes.extend(guard for guard in (literal.left, literal.right) if guard)
        elif isinstance(literal, TheoryAtom):
            nodes.append(literal.name)
            nodes.extend(elem for elem in literal.elements if not elem.condition)
            if literal.right is not None:
                nodes.append(literal.right)
        elif isinstance(literal, ast.head.HeadDisjunction):
            nodes.extend(
                element
                for element in literal.elements
                if not isinstance(element, ast.head.HeadConditionalLiteral)
            )
        elif not isinstance(literal, ast.body.BodyConditionalLiteral) and not (
            isinstance(literal, ast.body.BodySimpleLiteral)
            and _is_negated_with_several_values(literal.literal)
        ):
            nodes.append(literal)
    return _variables(nodes)


@dataclass
class ConditionLifter:
    """Lift the negated condition literals of one statement."""

    context: RewriteContext

    def __post_init__(self) -> None:
        """Initialize the list of generated auxiliary rules."""
        self.library = self.context.lib.library
        self.auxiliary: list[ast.statements.Statement] = []
        self.equations: list[ast.literals.LiteralComparison] = []
        # The equations that belong to the element that is being rewritten.
        self.local_equations: list[ast.literals.LiteralComparison] = []
        self.global_names: set[str] = set()
        self.body: _Body = []
        # Aggregates of the body by identity: the atoms that replace them, their
        # rewritten versions, and the ones for which a rule is being built.
        self.extracted: dict[int, ast.body.BodySimpleLiteral] = {}
        self.rewritten: dict[int, _Aggregate] = {}
        self.extracting: set[int] = set()
        self.statement: ast.statements.Statement | None = None
        # The atoms that replace several literals of the body, by their identities.
        self.joined: dict[frozenset[int], ast.body.BodySimpleLiteral] = {}

    def _is_intensional(self, node: AST) -> bool:
        """Return whether the node is a term over an intensional function."""
        return is_intensional_term(node, self.context.intensional_functions)

    def _has_nested_function(self, literal: ast.literals.Literal) -> bool:
        """Return whether a literal has a function that must be unnested."""
        _, comparisons = unnest_functions(
            self.library,
            literal,
            self.context.intensional_functions,
            FreshVariableGenerator(),
        )
        return bool(comparisons)

    def _has_function(self, literal: ast.literals.Literal) -> bool:
        """Return whether a literal has an intensional function."""
        _, comparisons = unnest_functions(
            self.library,
            literal,
            self.context.intensional_functions,
            FreshVariableGenerator(),
            unnest_left_guard_equality=True,
        )
        return bool(comparisons)

    def _needs_lifting(self, literal: ast.literals.Literal) -> bool:
        """Return whether a negated literal has a function that may be undefined."""
        if literal.sign == ast.literals.Sign.NoSign:
            return False
        return self._has_nested_function(literal) or (
            literal.sign == ast.literals.Sign.Single
            and (_has_partial_arithmetic(literal) or has_several_values(literal))
        )

    def is_definedness_test(self, literal: ast.literals.Literal) -> bool:
        """
        Return whether a literal is a test like ``f(X) = _``, possibly negated.

        Clingo reports the anonymous variable as unsafe where such a literal is
        the main literal of an element or the head of a rule.
        """
        return (
            isinstance(literal, ast.literals.LiteralComparison)
            and "_" in collect_variables(literal)
            and any(
                self._is_intensional(term)
                for term in (literal.left, *(guard.term for guard in literal.right))
            )
        )

    def _requires_definedness(self, literal: ast.literals.Literal) -> bool:
        """
        Return whether the literal of a head is a test like ``not not f(X) = _``.

        Other comparisons in heads are only imposed if their functions are defined.
        """
        return (
            literal.sign == ast.literals.Sign.Double
            and is_test_for_value(literal)
            and self.is_definedness_test(literal)
        )

    def _is_unnested_in_place(self, literal: ast.body.BodySimpleLiteral) -> bool:
        """
        Return whether the functions in a literal like ``not not p(f(X))`` bind variables.

        This is the case for atoms in constraints and weak constraints. They derive
        nothing, so the equation ``f(X) = FUN`` in the body cannot be circular.
        """
        statement = self.statement
        if isinstance(statement, ast.statements.StatementRule):
            head = statement.head
            derives_nothing = (
                isinstance(head, ast.head.HeadSimpleLiteral)
                and isinstance(head.literal, ast.literals.LiteralBoolean)
                and not head.literal.value
            )
        else:
            derives_nothing = isinstance(
                statement, ast.statements.StatementWeakConstraint
            )
        return (
            derives_nothing
            and literal.literal.sign == ast.literals.Sign.Double
            and isinstance(literal.literal, ast.literals.LiteralSymbolic)
        )

    def bound_variables(
        self, node: AST, *, is_value: bool = False, linear: bool = False
    ) -> set[str]:
        """
        Return variables that are surely bound by a positive occurrence of the literal.

        These are the ones that occur as arguments of the atom or of an
        intensional function, but not only within arithmetic terms. With ``linear``,
        terms like ``X+1`` bind their variable as well, as in clingo. With
        ``is_value``, the node is a term whose value is known.
        """
        bound: set[str] = set()

        def visit(node: AST, binding: bool) -> None:
            if isinstance(node, ast.terms.TermVariable):
                if binding:
                    bound.add(node.name)
                return
            if isinstance(node, ast.terms.TermSymbolic):
                return
            if isinstance(node, ast.literals.LiteralSymbolic):
                visit(positive_atom(node.atom), True)
                return
            if self._is_intensional(node):
                binding = True
            elif not isinstance(
                node,
                ast.terms.TermFunction | ast.terms.TermTuple | ast.terms.ArgumentTuple,
            ) or (isinstance(node, ast.terms.TermFunction) and node.external):
                if binding and linear:
                    bound.update(_linear_variables(node))
                binding = False
            node.visit(visit, binding)

        visit(node, is_value)
        return bound

    def _function_equations(
        self, statement: ast.statements.Statement
    ) -> list[ast.literals.LiteralComparison]:
        """
        Return the equations that unnesting adds to the body for other functions.

        These are the functions in the head, in the terms of a directive, in the bounds
        of aggregates and in literals like ``not not p(f(X))`` of a constraint. The
        functions in positive body literals are bound by the literals themselves.
        """
        transformer = UnnestFunctionsInLiteralsTransformer(
            self.library,
            self.context.intensional_functions,
            FreshVariableGenerator(collect_variables(statement)),
            unnest_left_guard_equality=True,
        )
        # Besides the literals, this includes the tuple of a weak constraint and the
        # terms of a directive.
        literals: list[Any] = []
        statement.visit(literals.append)
        theory_unnester = TheoryAtomUnnester(self.context, transformer.var_gen)
        atom = getattr(statement, "atom", None)
        if atom is not None:
            # The atom of a directive, which comes first, is not a function itself.
            transformer.unnest_atom(atom)
            literals.remove(atom)
        for literal in literals:
            if isinstance(literal, TheoryAtom):
                if getattr(literal, "sign", None) in (None, ast.literals.Sign.NoSign):
                    # Equations like ``NUM = X+1`` do not bind ``X``.
                    transformer.unnested_functions.extend(
                        equation
                        for equation in theory_unnester.body_equations(literal)
                        if not isinstance(equation.left, ast.terms.TermVariable)
                    )
            elif isinstance(literal, ast.statements.OptimizeTuple):
                transformer.unnest(literal)
            elif isinstance(literal, ast.statements.Edge):
                literal.transform(self.library, transformer.unnest, outer=False)
            elif isinstance(literal, ast.terms.Term):
                transformer.unnest(literal, outer=False)
            elif isinstance(literal, ast.body.BodySimpleLiteral):
                if self._is_unnested_in_place(literal):
                    transformer.unnest(literal)
            elif isinstance(literal, ast.head.HeadSimpleLiteral):
                if not self._requires_definedness(literal.literal):
                    transformer.unnest(literal)
            elif isinstance(
                literal, ast.head.HeadAggregate | ast.head.HeadSetAggregate
            ) or (
                isinstance(literal, ast.body.BodyAggregate | ast.body.BodySetAggregate)
                and literal.sign == ast.literals.Sign.NoSign
            ):
                for guard in (literal.left, literal.right):
                    if guard is not None:
                        transformer.unnest(guard, outer=False)
        return share_equations(self.library, transformer.pop_all_unnested_functions())

    def _add_rule(
        self, location: Any, variables: Iterable[str], body: _Body
    ) -> ast.literals.LiteralSymbolic:
        """Add a rule deriving a fresh auxiliary atom from the body and return the atom."""
        atom = self._create_atom(location, variables)
        self._derive(atom, body)
        return atom

    def _create_atom(
        self, location: Any, variables: Iterable[str]
    ) -> ast.literals.LiteralSymbolic:
        """
        Return a fresh auxiliary atom over the variables.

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
        name = self.context.lib.fresh_auxiliary_name()
        self.context.auxiliary_predicates.append(SymbolSignature(name, len(arguments)))
        atom = create_literal(
            self.library,
            ast.terms.TermFunction(
                self.library,
                location,
                name,
                [ast.terms.ArgumentTuple(self.library, arguments)],
            ),
        )
        assert isinstance(atom, ast.literals.LiteralSymbolic)
        return atom

    def _derive(self, atom: ast.literals.LiteralSymbolic, body: _Body) -> None:
        """Add a rule deriving the atom from the body."""
        rule = ast.statements.StatementRule(
            self.library,
            atom.location,
            ast.head.HeadSimpleLiteral(self.library, atom),
            body,
        )
        # The body may contain aggregates with negated conditions itself.
        self.auxiliary.append(self.rewrite_statement(rule))

    def _is_negated_aggregate(self, literal: ast.body.BodyLiteral) -> TypeIs[_BodyAtom]:
        """
        Return whether a literal is a negated aggregate whose bounds require lifting.

        These are bounds with functions and, for a single negation, with arithmetic
        that may be undefined, intervals or pools. This includes theory atoms with
        functions or arithmetic that are evaluated in the body, and their arguments.
        """
        if (
            not isinstance(literal, _BodyAtom)
            or literal.sign == ast.literals.Sign.NoSign
        ):
            return False
        guards = _outer_terms(literal).values()
        if literal.sign == ast.literals.Sign.Single and any(
            _has_partial_arithmetic(guard) or has_several_values(guard)
            for guard in guards
        ):
            return True
        if isinstance(literal, ast.body.BodyTheoryAtom):
            unnester = TheoryAtomUnnester(self.context, FreshVariableGenerator())
            return bool(unnester.body_equations(literal))
        transformer = UnnestFunctionsInLiteralsTransformer(
            self.library, self.context.intensional_functions, FreshVariableGenerator()
        )
        return any(
            transformer.unnest(guard, outer=False) is not None for guard in guards
        )

    def _lift_aggregate(
        self,
        literal: _BodyAtom,
        body: _Body,
    ) -> ast.body.BodySimpleLiteral:
        """Replace a negated aggregate by an auxiliary atom with the same negation."""
        positive = literal.update(self.library, sign=ast.literals.Sign.NoSign)
        variables = _variables([literal]) & self.global_names
        binding = self._binding_literals(literal, [], body) if variables else []
        rule_body: list[ast.body.BodyLiteral] = []
        expander = PoolExpander(self.library)
        values: list[ast.literals.LiteralComparison] = []
        if (
            isinstance(positive, ast.body.BodyTheoryAtom)
            and literal.sign == ast.literals.Sign.Single
        ):
            assert self.statement is not None
            unnester = TheoryAtomUnnester(
                self.context,
                FreshVariableGenerator(collect_variables(self.statement)),
            )
            positive, values = unnester.extract_several_values(positive)
        for entry in (
            expander.expand_arguments(positive)
            if isinstance(positive, ast.body.BodyTheoryAtom)
            else expander.expand_guards(positive)
        ):
            if literal.sign == ast.literals.Sign.Single and (
                values or any(map(has_several_values, _outer_terms(entry).values()))
            ):
                rule_body.extend(
                    self._for_all_values(entry, variables, binding, values)
                )
            else:
                rule_body.append(entry)
        rule_body.extend(binding)
        atom = self._add_rule(literal.location, variables, rule_body)
        return ast.body.BodySimpleLiteral(
            self.library, atom.update(self.library, sign=literal.sign)
        )

    def _closure(
        self,
        literals: Iterable[ast.literals.Literal],
        bound: set[str],
        *,
        is_exact: bool = True,
    ) -> set[str]:
        """
        Return the variables bound by positive literals together with the given ones.

        If the result is not exact, atoms like ``p(X*Y)`` and equations like
        ``Z = X*Y`` with ``Z`` bound also bind ``X`` and ``Y``.
        """
        bound = set(bound)
        # For each side, the variables that it needs and the ones that it binds.
        equations: list[tuple[tuple[set[str], set[str]], ...]] = []

        def side(term: Any) -> tuple[set[str], set[str]]:
            if self._is_intensional(term):
                # The value of a function is bound even if it has no variables.
                return set(), set()
            variables = _variables([term])
            if not is_exact:
                return variables, variables
            # Nothing binds an anonymous variable, as in ``X = _``.
            return collect_variables(term), self.bound_variables(
                term, is_value=True, linear=True
            )

        for literal in literals:
            if not isinstance(literal, ast.literals.LiteralComparison):
                bound |= (
                    self.bound_variables(literal, linear=True)
                    if is_exact
                    else _variables([literal])
                )
                continue
            bound |= self.bound_variables(literal, linear=True)
            left: Any = literal.left
            for guard in literal.right:
                if guard.relation == ast.literals.Relation.Equal:
                    equations.extend(
                        (side(first), side(second))
                        for first, second in _components(left, guard.term)
                    )
                left = guard.term
        # An equation like ``X = Y+1`` binds the variables of one side if the ones
        # of the other are bound.
        for _ in equations:
            for first, second in equations:
                if first[0] <= bound:
                    bound |= second[1]
                if second[0] <= bound:
                    bound |= first[1]
        return bound

    def _guard_variables(self, literal: _Aggregate) -> set[str]:
        """
        Return the variables that a body aggregate may bind.

        Besides ``X`` in ``X = #count{...}``, these are the ones in ``X+1 = #count{...}``
        and ``(X,1) = #max{...}``, but not the ones in the arguments of functions.
        """
        if literal.sign != ast.literals.Sign.NoSign:
            return set()
        result: set[str] = set()

        def visit(node: Any) -> None:
            if isinstance(node, ast.terms.TermVariable):
                result.add(node.name)
            elif not self._is_intensional(node) and not isinstance(
                node, ast.terms.TermSymbolic
            ):
                node.visit(visit)

        for guard in (literal.left, literal.right):
            if guard and guard.relation == ast.literals.Relation.Equal:
                visit(guard.term)
        return result - {"_"}

    def _bound_by_guards(self, literal: _BodyAtom) -> set[str]:
        """Return the variables that a body aggregate surely binds, like ``X`` in ``X+1 = #sum{...}``."""
        if isinstance(literal, ast.body.BodyTheoryAtom):
            return set()
        bound = (
            self.bound_variables(guard.term, is_value=True, linear=True)
            for guard in (literal.left, literal.right)
            if guard and guard.relation == ast.literals.Relation.Equal
        )
        # Each equation suffices, as in ``N = #count{...} = 2``.
        return self._guard_variables(literal) & set[str]().union(*bound)

    def variables_bound_by(self, body: Iterable[ast.body.BodyLiteral]) -> set[str]:
        """Return the named variables that are surely bound by the given body."""
        literals: list[ast.literals.Literal] = []
        bound: set[str] = set()
        for literal in body:
            if is_positive(literal):
                literals.append(literal.literal)
            elif isinstance(literal, _Aggregate):
                bound |= self._bound_by_guards(literal)
        return self._closure(literals, bound) - {"_"}

    def _binding_literals(
        self,
        literal: ast.literals.Literal | _BodyAtom,
        condition: _Condition,
        body: _Body,
    ) -> list[ast.body.BodyLiteral]:
        """
        Return surrounding positive literals that bind the literal's variables.

        These are the atoms over the variables of the literal. If they do not bind
        all of them, equations and aggregates are added that do, together with the
        atoms over their variables. The other literals of the rule are not needed: the
        auxiliary atom only matters if they hold. Comparisons restrict the auxiliary
        rule further if the selected literals bind their variables.

        If this selection fails, literals that bind the variables step by step are used
        (see :meth:`_bind_stepwise`). If this does not surely bind all variables, all positive literals are
        returned. For example, clingo binds ``Z`` in ``p(Z+V), V = 2``. Some variables
        may still remain unbound. These are variables assigned by the aggregate that
        the literal is in, as in ``X = #count{ Y : q(Y), not p(Y+1) }, X < 5``.
        """
        positive = [lit for lit in condition if lit.sign == ast.literals.Sign.NoSign]
        # The body literals of the literals that are not in the condition.
        sources: dict[int, ast.body.BodySimpleLiteral] = {}
        for body_literal in filter(is_positive, body):
            lit = body_literal.literal
            positive.append(lit)
            sources[id(lit)] = body_literal
        selection = self._select_literals(literal, positive, body, is_exact=True)
        if selection is None:
            selection = self._bind_stepwise(literal, positive, body)
        if selection is None:
            selection = self._select_literals(literal, positive, body, is_exact=False)
        assert selection is not None
        chosen, assignments = selection
        joined, atom = self._join(
            [lit for lit in chosen if id(lit) in sources],
            sources,
            _variables([literal]),
        )
        return [
            *(
                ast.body.BodySimpleLiteral(self.library, lit)
                for lit in chosen
                if id(lit) not in joined
            ),
            *atom,
            *map(self._extract, assignments),
        ]

    def _project_unbound(self, literal: ast.literals.Literal) -> ast.literals.Literal:
        """Replace the arguments of an atom that do not bind their variables by ``_``."""
        if not isinstance(literal, ast.literals.LiteralSymbolic):
            return literal

        def project(node: Any) -> Any:
            if (
                isinstance(node, ast.terms.TermFunction | ast.terms.TermTuple)
                and not self._is_intensional(node)
                and not (isinstance(node, ast.terms.TermFunction) and node.external)
            ):
                return node.transform(self.library, project)
            if isinstance(node, ast.terms.ArgumentTuple):
                return node.transform(self.library, project)
            if _variables([node]) <= self.bound_variables(
                node, is_value=True, linear=True
            ):
                return None
            return ast.terms.TermVariable(
                self.library, node.location, "_", anonymous=True
            )

        atom: Any = literal.atom
        positive = positive_atom(atom)
        # The predicate may have the name of a function.
        new = (
            positive.transform(self.library, project)
            if isinstance(positive, ast.terms.TermFunction)
            else None
        )
        if new is None:
            return literal
        if positive is not atom:
            new = atom.update(self.library, right=new)
        return literal.update(self.library, atom=new)

    def _independent_atom(
        self,
        atoms: Sequence[ast.literals.Literal],
        sources: Mapping[int, ast.body.BodySimpleLiteral],
        needed: set[str],
    ) -> ast.literals.Literal | None:
        """
        Return an atom that could make a relation joining the atoms too large, if any.

        For ``X``, this is ``e(X,Y)`` or ``g(X,Z)`` in ``a(X,Y,Z) :- d(X), e(X,Y), g(X,Z), r(Y,Z).``
        The relation ``AUXi(X,Y,Z)`` would have all pairs of ``Y`` and ``Z`` for each ``X``,
        also where ``r(Y,Z)`` does not hold, while a rule with copies ignores ``Y`` and ``Z``.

        Such an atom has a variable that only occurs in the rest of the statement, and
        it shares no variable with the other atoms that the relation leaves out.
        """
        outside = self._variables_outside({id(sources[id(atom)]) for atom in atoms})
        for atom in atoms:
            own = _variables([atom])
            others = _variables(other for other in atoms if other is not atom)
            if (
                (own & outside) - others - needed
                and own & others <= outside
                and not others & outside <= own
            ):
                return atom
        return None

    def _variables_outside(self, replaced: Collection[int]) -> set[str]:
        """Return the variables of the statement without some literals of its body."""
        assert isinstance(self.statement, StatementWithBody)
        others = [lit for lit in self.body if id(lit) not in replaced]
        return _variables(
            [
                self.statement.update(self.library, body=others),
                *self.equations,
                *self.local_equations,
            ]
        )

    def _join(
        self,
        literals: list[ast.literals.Literal],
        sources: Mapping[int, ast.body.BodySimpleLiteral],
        needed: set[str],
    ) -> tuple[set[int], list[ast.body.BodySimpleLiteral]]:
        """
        Return an auxiliary atom for literals of the body that would be copied.

        For ``e(X,Y), g(Y,Z)``, this is ``AUXi(X,Z)`` with the rule
        ``AUXi(X,Z) :- e(X,Y), g(Y,Z).`` if ``Y`` does not occur elsewhere. The atom
        also replaces the literals in the statement, so that they are joined only
        once. This pays off if a shared variable is left out or if there are at least three
        literals besides comparisons. Otherwise, the literals are copied. The ``needed``
        variables are the ones to bind. Atoms that would only add other variables are
        copied as well (see :meth:`_independent_atom`).

        The result also contains the identities of the literals that are replaced.
        """
        # Whether an assigned function may be defined must not depend on the values of
        # other functions, so that literals with functions stay in the statement.
        literals = [lit for lit in literals if not self._has_function(lit)]
        # Atoms like ``p(X*Y)`` and equations stay as well, since clingo solves
        # equations to see which variables are bound.
        atoms = [
            lit
            for lit in literals
            if not isinstance(lit, ast.literals.LiteralComparison)
            and _variables([lit]) <= self.bound_variables(lit, linear=True)
        ]

        if len(atoms) < 2:
            return set(), []

        def restricting(
            selected: Sequence[ast.literals.Literal],
        ) -> list[ast.literals.Literal]:
            """Return the selected atoms and the comparisons over their variables."""
            bound = _variables(selected)
            return [
                lit
                for lit in literals
                if any(lit is atom for atom in selected)
                or isinstance(lit, ast.literals.LiteralComparison)
                and all(g.relation != ast.literals.Relation.Equal for g in lit.right)
                and _variables([lit]) <= bound
            ]

        # An atom for more literals, which another literal needs, is used as well.
        candidates = restricting(atoms)
        key = frozenset(id(sources[id(lit)]) for lit in candidates)
        for other, atom in self.joined.items():
            if key <= other:
                return set(map(id, candidates)), [atom]
        while (left_out := self._independent_atom(atoms, sources, needed)) is not None:
            atoms = [lit for lit in atoms if lit is not left_out]
        count = len(atoms)
        if count < 2:
            return set(), []
        literals = restricting(atoms)
        replaced = [sources[id(lit)] for lit in literals]
        key = frozenset(map(id, replaced))
        if any(key & other and not other < key for other in self.joined):
            return set(), []
        outside = self._variables_outside(key)
        variables = _variables(literals)
        # Clingo itself leaves out variables that occur in a single literal.
        occurrences = Counter(name for lit in literals for name in _variables([lit]))
        shared = {name for name, number in occurrences.items() if number > 1}
        if count < 3 and shared <= outside:
            return set(), []
        atom = ast.body.BodySimpleLiteral(
            self.library,
            self._add_rule(literals[0].location, variables & outside, replaced),
        )
        self.joined[key] = atom
        return set(map(id, literals)), [atom]

    def _replace_joined(
        self, body: _Body, new_body: _Body
    ) -> list[ast.body.BodyLiteral]:
        """Replace joined literals in the rewritten body by their auxiliary atoms."""
        atoms = {
            key: atom
            for key, atom in self.joined.items()
            if not any(key < other for other in self.joined)
        }
        replaced = frozenset[int]().union(*atoms)
        return [
            *atoms.values(),
            *(new for old, new in zip(body, new_body) if id(old) not in replaced),
        ]

    def _select_literals(
        self,
        literal: ast.literals.Literal | _BodyAtom,
        positive: Sequence[ast.literals.Literal],
        body: _Body,
        *,
        is_exact: bool,
    ) -> tuple[list[ast.literals.Literal], list[_Aggregate]] | None:
        """
        Select literals and aggregates that bind the variables of the literal.

        If the selection has to be exact, only the literals that are needed are
        selected, and the result is ``None`` if some variable may remain unbound.
        """
        comparisons = [
            lit for lit in positive if isinstance(lit, ast.literals.LiteralComparison)
        ]
        atoms = [
            lit
            for lit in positive
            if not isinstance(lit, ast.literals.LiteralComparison)
        ]
        functions = [*self.equations, *self.local_equations]
        candidates = [*comparisons, *functions]
        aggregates = [
            (lit, self._guard_variables(lit))
            for lit in body
            if isinstance(lit, _Aggregate) and id(lit) not in self.extracting
        ]
        needed = _variables([literal])
        own: set[str] = set()
        if isinstance(literal, _BodyAtom):
            # The other variables are local to the elements.
            needed &= self.global_names
            # An aggregate that gets its own rule binds the variables it assigns.
            own = self._bound_by_guards(literal) - _variables(literal.elements)
        # These variables cannot bind the ones in its elements.
        if is_exact:
            needed -= own
        assumed = set[str]() if is_exact else set(own)
        if not is_exact:
            needed |= _variables(positive)
            assumed = assumed.union(*map(assigned_variables, body))
        equations: list[ast.literals.Literal] = []
        selected: list[tuple[_Aggregate, set[str]]] = []
        # Variables may be bound in several steps, as ``X`` in
        # ``Z = #count{ Y : q(Y) }, X = #sum{ Y : q(Y), Y < Z }``.
        while True:
            relevant = [
                lit for lit in atoms if not is_exact or _variables([lit]) & needed
            ]
            bound = self._closure(
                [*relevant, *equations],
                assumed.union(*(names for _, names in selected)),
                is_exact=is_exact,
            )
            # Atoms like ``p(X*Y)`` do not bind their variables.
            unbound = _variables([*relevant, *equations]) - bound - needed - own
            if unbound:
                needed |= unbound
                continue
            missing = needed - bound
            new_equations = [
                lit
                for lit in candidates
                if lit not in equations
                and self._may_bind(lit, missing, is_exact=is_exact)
            ]
            new_aggregates = [
                entry
                for entry in aggregates
                if entry not in selected
                and entry[1] & (missing if is_exact else needed)
            ]
            if not new_equations and not new_aggregates:
                break
            equations.extend(new_equations)
            selected.extend(new_aggregates)
            needed |= _variables(new_equations)
            needed |= _variables(lit for lit, _ in new_aggregates) & self.global_names
        literals = [*relevant, *equations]
        bound = self._closure(literals, set() if is_exact else own, is_exact=is_exact)
        assignments: list[_Aggregate] = []
        for _ in range(len(selected)):
            for aggregate, names in selected:
                variables = _variables(aggregate.elements) & self.global_names
                if aggregate not in assignments and variables <= bound:
                    assignments.append(aggregate)
                    bound = self._closure(literals, bound | names, is_exact=is_exact)
        if is_exact and not needed <= bound:
            return None
        chosen = [
            *relevant,
            *(lit for lit in comparisons if _variables([lit])),
            *(lit for lit in functions if lit in equations),
        ]
        return [lit for lit in chosen if _variables([lit]) <= bound | own], assignments

    def _bind_stepwise(
        self,
        literal: ast.literals.Literal | _BodyAtom,
        positive: Sequence[ast.literals.Literal],
        body: _Body,
    ) -> tuple[list[ast.literals.Literal], list[_Aggregate]] | None:
        """
        Select literals and aggregates in an order in which each one can be evaluated.

        Unlike :meth:`_select_literals`, this also succeeds if some of the literals that
        may bind a variable need another variable that is not available. Atoms like
        ``r(N*N,X)`` bind ``X`` but not ``N``, so that ``r(_,X)`` is used, which holds in
        more cases. The result is ``None`` if some variable may remain unbound.
        """
        needed = _variables([literal])
        # The variables that the literal binds itself.
        own: set[str] = set()
        if isinstance(literal, _BodyAtom):
            own = self._bound_by_guards(literal) - _variables(literal.elements)
            needed = needed & self.global_names - own

        def evaluate(
            literals: Sequence[ast.literals.Literal], aggregates: Sequence[_Aggregate]
        ) -> tuple[set[str], list[_Aggregate]]:
            """Return the bound variables and the aggregates that can be evaluated."""
            bound = self._closure(literals, set())
            ordered: list[_Aggregate] = []
            for _ in aggregates:
                for aggregate in aggregates:
                    variables = _variables(aggregate.elements) & self.global_names
                    if aggregate not in ordered and variables <= bound:
                        ordered.append(aggregate)
                        names = self._bound_by_guards(aggregate)
                        bound = self._closure(literals, bound | names)
            return bound, ordered

        literals = [
            *map(self._project_unbound, positive),
            *self.equations,
            *self.local_equations,
        ]
        aggregates: list[_Aggregate] = [
            lit
            for lit in body
            if isinstance(lit, _Aggregate)
            and id(lit) not in self.extracting
            and self._bound_by_guards(lit)
        ]
        bound, aggregates = evaluate(literals, aggregates)
        if not needed <= bound:
            return None
        literals = [lit for lit in literals if _variables([lit]) <= bound | own]
        # Leave out what is not needed, first of all aggregates and functions.
        for aggregate in reversed(aggregates):
            others = [lit for lit in aggregates if lit is not aggregate]
            if needed <= evaluate(literals, others)[0]:
                aggregates = others
        for lit in reversed(literals):
            rest = [other for other in literals if other is not lit]
            bound, ordered = evaluate(rest, aggregates)
            if needed | (_variables(rest) - own) <= bound and len(ordered) == len(
                aggregates
            ):
                literals = rest
        return literals, evaluate(literals, aggregates)[1]

    def _may_bind(
        self, literal: ast.literals.Literal, variables: set[str], *, is_exact: bool
    ) -> bool:
        """Return whether a comparison binds one of the variables, given its others."""
        names = _variables([literal])
        return any(
            name in self._closure([literal], names - {name}, is_exact=is_exact)
            for name in names & variables
        )

    def _extract(self, aggregate: _Aggregate) -> ast.body.BodySimpleLiteral:
        """
        Return an auxiliary atom for an aggregate of the body that binds variables.

        For ``N = #count{...}``, this is ``AUXi(N)`` with the rule
        ``AUXi(N) :- N = #count{...}.`` The atom also replaces the aggregate in the
        statement, so that the aggregate is grounded only once.
        """
        key = id(aggregate)
        if key not in self.extracted:
            self.extracting.add(key)
            variables = _variables([aggregate]) & self.global_names
            assigned = self._bound_by_guards(aggregate) - _variables(aggregate.elements)
            binding: list[ast.body.BodyLiteral] = []
            # The atom replaces the aggregate everywhere, not only in the element.
            local, self.local_equations = self.local_equations, []
            if not variables <= assigned:
                others = [literal for literal in self.body if literal is not aggregate]
                binding = self._binding_literals(aggregate, [], others)
            atom = self._add_rule(
                aggregate.location,
                variables,
                [*binding, self.rewritten.get(key, aggregate)],
            )
            self.extracted[key] = ast.body.BodySimpleLiteral(self.library, atom)
            self.extracting.remove(key)
            self.local_equations = local
        return self.extracted[key]

    def _for_all_values(
        self,
        literal: ast.body.BodySimpleLiteral | _BodyAtom,
        variables: set[str],
        binding: _Body,
        values: Sequence[ast.literals.LiteralComparison] = (),
    ) -> list[ast.body.BodyLiteral]:
        """
        Return literals that hold if the literal does for all values of its intervals.

        For ``p(1..X)`` these are ``_ = (1..X,)`` and ``p(Y) : Y = 1..X``. Clingo reports
        anonymous variables as unsafe in the latter. Hence, for ``p(_,1..X)`` it is
        ``AUXi(Y) : Y = 1..X`` with the rule ``AUXi(Y) :- p(_,Y), Y = 1..X.`` The same
        applies to aggregates and theory atoms, of which only the bounds and arguments
        are considered. The binding
        literals are added to that rule. The given variables are the global ones. For
        others, like ``X`` in ``p(X,1..2)``, the rule is used as well, so that the literal
        holds if there is such an ``X`` for each value. It is also used if a function or an
        arithmetic term remains, since ``p(f(Y)) : Y = 1..X`` would hold if ``f(Y)`` is undefined.

        The inner interval of ``p(f(1..2)..3)`` is replaced first. The rule for ``AUXi(Y)``
        then treats ``p(f(Y)..3)`` in the same way, so that each of these intervals needs
        a value.

        The ``values`` are equations like ``f(1..X) = VAL`` for functions in a theory atom. They
        belong to the literal, and their intervals are replaced as well.
        """
        fresh = FreshVariableGenerator(_variables([literal, *binding, *values]))
        holds: ast.body.BodySimpleLiteral | _BodyAtom
        condition: list[ast.literals.LiteralComparison] = []
        location: Any
        if isinstance(literal, ast.body.BodySimpleLiteral):
            location = literal.literal.location
            main, condition = _replace_intervals(self.library, literal.literal, fresh)
            holds = literal.update(self.library, literal=main)
        else:
            location = literal.location
            guards: dict[str, Any] = {}
            for name, guard in _outer_terms(literal).items():
                guards[name], equations = _replace_intervals(self.library, guard, fresh)
                condition.extend(equations)
            holds = literal.update(self.library, **guards)
        equal: list[ast.literals.LiteralComparison] = []
        for value in values:
            value, equations = _replace_intervals(self.library, value, fresh)
            equal.append(value)
            condition.extend(equations)
        names = {name for lit in condition for name in _variables([lit.left])}
        known = variables | names
        # What remains is an interval around another one.
        terms: list[Any] = (
            [holds.literal]
            if isinstance(holds, ast.body.BodySimpleLiteral)
            else list(_outer_terms(holds).values())
        )
        is_nested = any(map(has_several_values, [*terms, *equal]))
        if (
            is_nested
            or not isinstance(holds, ast.body.BodySimpleLiteral)
            or "_" in collect_variables(holds)
            or _has_partial_arithmetic(holds)
            or self._has_function(holds.literal)
            or not _variables([holds]) <= known
        ):
            values_of = [
                *(ast.body.BodySimpleLiteral(self.library, c) for c in condition),
                *binding,
            ]
            main = self._add_rule(
                location,
                _variables([holds, *equal]) & known,
                [
                    *(
                        self._for_all_values(holds, known, values_of, equal)
                        if is_nested
                        else [
                            holds,
                            *(
                                ast.body.BodySimpleLiteral(self.library, value)
                                for value in equal
                            ),
                        ]
                    ),
                    *values_of,
                ],
            )
        return [
            self._have_values(location, condition),
            ast.body.BodyConditionalLiteral(self.library, location, main, condition),
        ]

    def _have_values(
        self, location: Any, equations: Sequence[ast.literals.LiteralComparison]
    ) -> ast.body.BodySimpleLiteral:
        """Return the literal ``_ = (1..X,)`` for an equation ``Y = 1..X``."""
        # Clingo's rewriting may turn ``_ = X..Y, X > 1`` into an unsafe rule.
        intervals = [equation.right[0].term for equation in equations]
        values = ast.terms.TermTuple(
            self.library,
            location,
            [ast.terms.ArgumentTuple(self.library, intervals)],
        )
        anonymous = ast.terms.TermVariable(self.library, location, "_", anonymous=True)
        return ast.body.BodySimpleLiteral(
            self.library, make_equation(self.library, location, anonymous, values)
        )

    def _lift_for_each_value(
        self,
        literal: ast.literals.Literal,
        binding: _Body,
        fresh: FreshVariableGenerator,
    ) -> ast.literals.LiteralSymbolic:
        """
        Return an auxiliary atom that holds once for each value of a negated literal.

        Clingcon adds up the elements of a sum, so that ``x : not p(1..X)`` counts ``x``
        for each value that is not in ``p``. The literal becomes ``AUXi(X,Y)`` with the
        rule ``AUXi(X,Y) :- Y = 1..X, not p(Y), q(X).`` If there is no value, the literal
        holds, too, and counts once: ``AUXi(X,Y) :- Y = 0, not AUXj(X), q(X).`` with
        ``AUXj(X) :- _ = (1..X,), q(X).`` The variable ``Y`` must not occur elsewhere in the
        element.
        """
        location = literal.location
        variables = _variables([literal])
        main, condition = _replace_intervals(self.library, literal, fresh)
        values = [
            *(ast.body.BodySimpleLiteral(self.library, c) for c in condition),
            *binding,
        ]
        holds: ast.body.BodyLiteral
        names = variables | _variables(equation.left for equation in condition)
        if has_several_values(main):
            # What remains is an interval around another one.
            atom = self._lift_for_each_value(main, values, fresh)
            holds = ast.body.BodySimpleLiteral(self.library, atom)
            names |= _variables([atom])
        else:
            holds = ast.body.BodySimpleLiteral(self.library, main)
            holds = negate_as_conditional(self.library, holds) or holds
        atom = self._add_rule(location, names, [holds, *values])
        if literal.sign == ast.literals.Sign.Single:
            has_values = self._add_rule(
                location, variables, [self._have_values(location, condition), *binding]
            )
            no_value = ast.body.BodySimpleLiteral(
                self.library,
                has_values.update(self.library, sign=ast.literals.Sign.Single),
            )
            zero = ast.terms.TermSymbolic(
                self.library, location, symbol.Number(self.library, 0)
            )
            zeros = [
                ast.body.BodySimpleLiteral(
                    self.library,
                    make_equation(
                        self.library,
                        location,
                        ast.terms.TermVariable(self.library, location, name),
                        zero,
                    ),
                )
                for name in sorted(names - variables)
            ]
            self._derive(atom, [*zeros, no_value, *binding])
        return atom

    def _lift_condition(
        self,
        literal: ast.literals.Literal,
        condition: _Condition,
        body: _Body,
        local: Iterable[str] = (),
    ) -> ast.literals.Literal:
        """
        Lift a literal of a condition or body.

        There, a negated literal holds if it does for one of its values. The ``local``
        variables only occur in the literal: ``not p(X,1..2)`` holds if there is no ``X``
        with ``p(X,1)`` or none with ``p(X,2)``.
        """
        if not _is_negated_with_several_values(literal):
            return self._lift(literal, condition, body)
        positive = literal.update(self.library, sign=ast.literals.Sign.NoSign)
        variables = _variables([literal]).difference(local)
        entries = PoolExpander(self.library).expand(positive)
        bound = set[str]().union(*map(self.bound_variables, entries))
        # The entries with an interval or a local variable get rules of their own.
        needs_binding = not variables <= bound or any(
            has_several_values(entry)
            or not _variables([entry]) <= variables
            and not _variables([entry]) & variables <= self.bound_variables(entry)
            for entry in entries
        )
        binding = (
            self._binding_literals(literal, condition, body)
            if variables and needs_binding
            else []
        )
        rule_body: list[ast.body.BodyLiteral] = []
        for entry in entries:
            simple = ast.body.BodySimpleLiteral(self.library, entry)
            if has_several_values(entry):
                rule_body.extend(self._for_all_values(simple, variables, binding))
            elif not _variables([entry]) <= variables:
                # Each entry of a pool has its own local variables.
                atom = self._add_rule(
                    literal.location,
                    _variables([entry]) & variables,
                    [simple, *binding],
                )
                rule_body.append(ast.body.BodySimpleLiteral(self.library, atom))
            else:
                rule_body.append(simple)
        rule_body.extend(binding)
        atom = self._add_rule(literal.location, variables, rule_body)
        return atom.update(self.library, sign=literal.sign)

    def _lift(
        self,
        literal: ast.literals.Literal,
        condition: _Condition,
        body: _Body,
        local: Iterable[str] = (),
    ) -> ast.literals.Literal:
        """
        Replace a literal by an auxiliary atom with the same negation.

        The ``local`` variables only occur in the literal.
        """
        positive = literal.update(self.library, sign=ast.literals.Sign.NoSign)
        variables = _variables([literal]).difference(local)
        rule_body: list[ast.body.BodyLiteral] = [
            ast.body.BodySimpleLiteral(self.library, positive)
        ]
        if not variables <= self.bound_variables(positive):
            rule_body.extend(self._binding_literals(literal, condition, body))
        atom = self._add_rule(literal.location, variables, rule_body)
        return atom.update(self.library, sign=literal.sign)

    def _rewrite_condition(
        self,
        condition: _Condition,
        body: _Body,
        fresh: FreshVariableGenerator | None = None,
    ) -> list[ast.literals.Literal] | None:
        """
        Lift the literals of a condition within the given body.

        The generator of variables is given if the condition is in a theory atom.
        """
        if not any(map(self._needs_lifting, condition)):
            return None
        result: list[ast.literals.Literal] = []
        for i, literal in enumerate(condition):
            others = [*condition[:i], *condition[i + 1 :]]
            if not self._needs_lifting(literal):
                result.append(literal)
            elif fresh is not None and has_several_values(literal):
                binding = (
                    self._binding_literals(literal, others, body)
                    if _variables([literal])
                    else []
                )
                result.append(self._lift_for_each_value(literal, binding, fresh))
            else:
                result.append(self._lift_condition(literal, others, body))
        return result

    def _rewrite_main(
        self, literal: ast.literals.Literal, condition: _Condition, body: _Body
    ) -> ast.literals.Literal | None:
        """Lift the main literal of an element or a doubly negated body literal."""
        if self._needs_lifting(literal) or (
            literal.sign != ast.literals.Sign.NoSign
            and self.is_definedness_test(literal)
        ):
            return self._lift(literal, condition, body)
        return None

    def _rewrite_head_literal(
        self,
        element: ast.head.HeadAggregateElement | ast.head.HeadConditionalLiteral,
        body: _Body,
    ) -> ast.literals.Literal | None:
        """
        Lift the main literal of a head-aggregate element or a conditional literal.

        As in a condition, a negated literal holds if it does for one of its values.
        """
        if _is_negated_with_several_values(element.literal):
            return self._lift_condition(element.literal, element.condition, body)
        return self._rewrite_main(element.literal, element.condition, body)

    def _rewrite_set_literal(
        self, element: ast.aggregates.SetAggregateElement, body: _Body
    ) -> ast.literals.Literal | None:
        """Lift the main literal of a set aggregate if it is a negated comparison."""
        literal = element.literal
        if isinstance(literal, ast.literals.LiteralComparison) and (
            self._has_function(literal) or self._needs_lifting(literal)
        ):
            return self._lift_condition(literal, element.condition, body)
        return None

    def _move_comparison(self, element: Any) -> Any:
        """
        Move a comparison over functions from the main literal to the condition.

        This turns ``f(X) = 1 : q(X)`` into ``(X,) = (X,) : q(X), f(X) = 1``. Clingo counts
        comparisons by their variables, which stay the same. In head aggregates, whose
        elements have a tuple, the main literal becomes ``#true``.
        """
        literal = element.literal
        if (
            not isinstance(literal, ast.literals.LiteralComparison)
            or literal.sign != ast.literals.Sign.NoSign
            or not self._has_function(literal)
        ):
            return element
        main: ast.literals.Literal
        if isinstance(element, ast.head.HeadAggregateElement):
            main = ast.literals.LiteralBoolean(
                self.library, literal.location, ast.literals.Sign.NoSign, True
            )
        else:
            main = self._count_variables(literal)
        return element.update(
            self.library, literal=main, condition=[*element.condition, literal]
        )

    def _count_variables(
        self, literal: ast.literals.Literal
    ) -> ast.literals.LiteralComparison:
        """Return the literal ``(X,) = (X,)``, which is true and has the same variables."""
        arguments = [
            ast.terms.TermVariable(self.library, literal.location, name)
            for name in sorted(_variables([literal]))
        ]
        variables = ast.terms.TermTuple(
            self.library,
            literal.location,
            [ast.terms.ArgumentTuple(self.library, arguments)],
        )
        return make_equation(self.library, literal.location, variables, variables)

    def _combine_alternatives(
        self, element: ast.aggregates.SetAggregateElement, body: _Body
    ) -> ast.aggregates.SetAggregateElement:
        """
        Replace the pools in an element that is counted by its variables.

        This turns ``X != (3;4) : q(X)`` into ``(X,) = (X,) : AUXi(X)`` with one rule for
        ``AUXi(X)`` per alternative. The atom also has the variables that the element
        shares with the rest of the statement.
        """
        alternatives = PoolExpander(self.library).alternatives(element)
        if len(alternatives) == 1:
            return element
        literal: Any = element.literal
        negated = [
            lit for lit in element.condition if lit.sign != ast.literals.Sign.NoSign
        ]
        # As in clingo, negated literals of a condition have no local variables.
        variables = _variables([literal, *negated]) | (
            _variables([element]) & self.global_names
        )
        atom = self._create_atom(literal.location, variables)
        for alternative in alternatives:
            literals = [*alternative.condition, alternative.literal]
            positive = [lit for lit in literals if lit.sign == ast.literals.Sign.NoSign]
            rule_body: list[ast.body.BodyLiteral] = []
            for lit in literals:
                simple = ast.body.BodySimpleLiteral(self.library, lit)
                rule_body.append(negate_as_conditional(self.library, simple) or simple)
            if not variables <= self._closure(positive, set()):
                rule_body.extend(
                    lit
                    for lit in self._binding_literals(atom, positive, body)
                    if lit not in rule_body
                )
            self._derive(atom, rule_body)
        return element.update(
            self.library, literal=self._count_variables(literal), condition=[atom]
        )

    def _rewrite_node(self, node: Any, body: _Body) -> Any:
        """Lift the conditions of a head, a body literal or an optimize statement."""
        if isinstance(
            node, ast.body.BodySimpleLiteral
        ) and _is_negated_with_several_values(node.literal):
            local = _variables([node.literal]) - self.global_names
            return node.update(
                self.library,
                literal=self._lift_condition(node.literal, [], body, local),
            )
        if isinstance(node, ast.head.HeadSimpleLiteral):
            if not self._requires_definedness(node.literal):
                return node
            lifted = self._lift(node.literal, [], body)
            return node.update(self.library, literal=lifted)
        if isinstance(node, ast.body.BodySimpleLiteral):
            if (
                node.literal.sign != ast.literals.Sign.Double
                or self._is_unnested_in_place(node)
            ):
                return node
            lifted = self._rewrite_main(node.literal, [], body)
            return node.update(self.library, literal=lifted) if lifted else node
        if isinstance(node, ast.body.BodyConditionalLiteral):
            return self._negate(node, body) or self._rewrite_element(node, body)
        if isinstance(node, ast.head.HeadDisjunction):
            return self._rewrite_disjunction(node, body)
        if isinstance(
            node,
            ast.body.BodyAggregate
            | ast.body.BodySetAggregate
            | ast.head.HeadAggregate
            | ast.head.HeadSetAggregate
            | ast.statements.StatementOptimize
            | TheoryAtom,
        ):
            signature = (
                theory_atom_signature(node) if isinstance(node, TheoryAtom) else None
            )
            elements = [
                self._rewrite_element(elem, body, signature) for elem in node.elements
            ]
            if any(new is not old for new, old in zip(elements, node.elements)):
                return node.update(self.library, elements=elements)
        return node

    def _negate(
        self, node: ast.body.BodyConditionalLiteral, body: _Body
    ) -> ast.body.BodySimpleLiteral | None:
        """
        Turn ``#false : r(X+1)`` into ``not AUXi(X)`` if positive dependencies matter.

        Literals like ``#false : r(X)`` become ``not r(X)`` at the end of the rewriting
        if the rest of the body surely binds ``X``.
        """
        if (
            not self.context.has_conditional_heads
            or not isinstance(node.literal, ast.literals.LiteralBoolean)
            or node.literal.value
            or len(node.condition) != 1
            or node.condition[0].sign != ast.literals.Sign.NoSign
        ):
            return None
        literal = node.condition[0]
        local = _variables([literal]) - self.global_names
        if (
            not local
            and not self._has_function(literal)
            and (
                not isinstance(literal, ast.literals.LiteralSymbolic)
                or restore_negation(self.library, node, self.variables_bound_by(body))
            )
        ):
            return None
        negated = literal.update(self.library, sign=ast.literals.Sign.Single)
        lifted = self._lift(negated, [], body, local)
        return ast.body.BodySimpleLiteral(self.library, lifted)

    def _rewrite_disjunction(
        self, node: ast.head.HeadDisjunction, body: _Body
    ) -> ast.head.HeadDisjunction:
        """Lift negated literals over arithmetic terms in a disjunctive head."""
        if any(
            self._has_function(literal)
            for elem in node.elements
            for literal in (
                [elem.literal, *elem.condition]
                if isinstance(elem, ast.head.HeadConditionalLiteral)
                else [elem]
            )
        ):
            return node
        elements: list[Any] = []
        for elem in node.elements:
            if not isinstance(elem, ast.head.HeadConditionalLiteral):
                elements.append(self._rewrite_main(elem, [], body) or elem)
                continue
            literal = self._rewrite_head_literal(elem, body)
            condition = self._rewrite_condition(elem.condition, body)
            elements.append(
                elem.update(
                    self.library,
                    literal=literal or elem.literal,
                    condition=condition or elem.condition,
                )
            )
        return node.update(self.library, elements=elements)

    def _element_equations(
        self, element: Any, body: _Body, signature: SymbolSignature | None
    ) -> list[ast.literals.LiteralComparison]:
        """
        Return the equations that unnesting adds to the condition of an element.

        In ``f(X) : not p(X+1)``, for instance, ``f(X)`` binds ``X``. The signature is the
        one of the theory atom, if any. Main literals that are lifted add no equations.
        """
        if not any(map(self._needs_lifting, _literals(element))):
            return []
        used = _variables([element, *self.equations, *body])
        generator = FreshVariableGenerator(used)
        if signature is not None:
            return [
                equation
                for equation in TheoryAtomUnnester(
                    self.context, generator
                ).element_equations(element, signature)
                # Equations like ``NUM = X+1`` do not bind ``X``.
                if not isinstance(equation.left, ast.terms.TermVariable)
            ]
        transformer = UnnestFunctionsInLiteralsTransformer(
            self.library, self.context.intensional_functions, generator
        )
        terms = getattr(element, "tuple", ())
        if isinstance(terms, ast.statements.OptimizeTuple):
            transformer.unnest(terms)
        else:
            for term in terms:
                transformer.unnest(term, outer=False)
        literal: Any = getattr(element, "literal", None)
        if isinstance(element, ast.body.BodyConditionalLiteral):
            transformer.unnest_left_guard_equality = (
                literal.sign != ast.literals.Sign.Single
                and not is_test_for_value(literal)
            )
            transformer.unnest(literal)
        elif literal is not None and (
            literal.sign == ast.literals.Sign.NoSign
            # Negated atoms in set aggregates are not lifted.
            or isinstance(element, ast.aggregates.SetAggregateElement)
            and isinstance(literal, ast.literals.LiteralSymbolic)
        ):
            transformer.unnest(literal)
        return [
            equation.update(self.library, sign=ast.literals.Sign.NoSign)
            for equation in transformer.pop_all_unnested_functions()
        ]

    def _rewrite_element(
        self, element: Any, body: _Body, signature: SymbolSignature | None = None
    ) -> Any:
        """
        Lift the condition of an aggregate element or conditional literal.

        The main literals of head aggregates and the comparisons that set
        aggregates and choices range over are rewritten as well.
        """
        if is_counted_by_variables(element):
            element = self._combine_alternatives(element, body)
        if isinstance(
            element, ast.aggregates.SetAggregateElement | ast.head.HeadAggregateElement
        ):
            element = self._move_comparison(element)
        self.local_equations = self._element_equations(element, body, signature)
        element = self._lift_in_element(element, body)
        self.local_equations = []
        return element

    def _lift_in_element(self, element: Any, body: _Body) -> Any:
        """Lift the condition and the main literal of an element."""
        update: dict[str, Any] = {}
        fresh = None
        if isinstance(element, ast.theory.TheoryAtomElement):
            assert self.statement is not None
            fresh = FreshVariableGenerator(collect_variables(self.statement))
        condition = self._rewrite_condition(element.condition, body, fresh)
        if condition is not None:
            update["condition"] = condition
        literal: ast.literals.Literal | None = None
        if isinstance(element, ast.aggregates.SetAggregateElement):
            literal = self._rewrite_set_literal(element, body)
        elif isinstance(element, ast.head.HeadAggregateElement):
            literal = self._rewrite_head_literal(element, body)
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
        if not isinstance(statement, StatementWithBody):
            return statement
        outer = (
            self.equations,
            self.local_equations,
            self.global_names,
            self.body,
            self.extracted,
            self.rewritten,
            self.extracting,
            self.statement,
            self.joined,
        )
        self.statement, self.joined, self.local_equations = statement, {}, []
        self.equations = self._function_equations(statement)
        self.global_names = global_variables(statement) | _variables(self.equations)
        self.body = body = list(statement.body)
        self.extracted, self.rewritten, self.extracting = {}, {}, set()
        update: dict[str, Any] = {}
        new_body = list(body)
        for i, literal in enumerate(body):
            others = [*body[:i], *body[i + 1 :]]
            if id(literal) in self.extracted:
                continue
            if self._is_negated_aggregate(literal):
                new_body[i] = self._lift_aggregate(literal, others)
                continue
            new_body[i] = new = self._rewrite_node(literal, others)
            if isinstance(new, _Aggregate):
                self.rewritten[id(literal)] = new
        if isinstance(statement, ast.statements.StatementRule):
            head = self._rewrite_node(statement.head, body)
            if head is not statement.head:
                update["head"] = head
        new_body = [
            self.extracted.get(id(literal), new) for literal, new in zip(body, new_body)
        ]
        if self.joined or any(new is not old for new, old in zip(new_body, body)):
            update["body"] = self._replace_joined(body, new_body)
        (
            self.equations,
            self.local_equations,
            self.global_names,
            self.body,
            self.extracted,
            self.rewritten,
            self.extracting,
            self.statement,
            self.joined,
        ) = outer
        return statement.update(self.library, **update) if update else statement


def _require_definedness(
    lifter: ConditionLifter, statement: ast.statements.Statement
) -> ast.statements.Statement:
    """
    Turn a head like ``f(X) = _`` into ``not not f(X) = _``.

    Both require ``f(X)`` to be defined, but the equation for ``f(X)`` must not be added to the
    body, where it would only impose the head if ``f(X)`` is defined.
    """
    if (
        not isinstance(statement, ast.statements.StatementRule)
        or not isinstance(statement.head, ast.head.HeadSimpleLiteral)
        or statement.head.literal.sign != ast.literals.Sign.NoSign
        or not is_test_for_value(statement.head.literal)
        or not lifter.is_definedness_test(statement.head.literal)
    ):
        return statement
    literal = statement.head.literal.update(
        lifter.library, sign=ast.literals.Sign.Double
    )
    head = ast.head.HeadSimpleLiteral(lifter.library, literal)
    return statement.update(lifter.library, head=head)


def lift_negated_conditions(
    context: RewriteContext, statement: ast.statements.Statement
) -> list[ast.statements.Statement]:
    """
    Lift negated condition literals over partial functions into auxiliary rules.

    Returns the rewritten statement followed by the auxiliary rules.
    """
    lifter = ConditionLifter(context)
    statement = _require_definedness(lifter, statement)
    rewritten = lifter.rewrite_statement(statement)
    return [rewritten, *lifter.auxiliary]
