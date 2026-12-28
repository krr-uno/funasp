"""
Generation of uniqueness constraints.

For every intensional function ``f/n`` collected during rewriting, a constraint

    :- Ff(X0,...,Xn-1,W), not #sum{ -1,V : Ff(X0,...,Xn-1,V) } >= -1, #inf <= W.

is appended, enforcing that ``f`` takes at most one value per argument tuple. It
is equivalent to the more direct

    :- Ff(X0,...,Xn-1,_), 1 < #count{ V : Ff(X0,...,Xn-1,V) }.

but written so that clasp does not guess wrongly on it. Clasp may decide on the
truth of auxiliary atoms and aggregates before deciding on the values:

- Clingo projects ``Ff(X0,...,Xn-1,_)`` to an auxiliary atom, which clasp first
  guesses to be false. If ``f`` has to be defined, as in ``#some`` assignments,
  each guess is a conflict whose reason is a fact, so that the search restarts from
  scratch once per argument tuple. The comparison ``#inf <= W``, which always
  holds, prevents the projection.
- Clasp first guesses aggregates to be true. With the ``#count``, this guess says
  that there are several values and leads to the same conflicts. The ``#sum`` with
  negative weights stands for "at most one value", which is the right guess.

A constraint only takes effect if the program part it belongs to is grounded, and
then it covers the atoms known at that point. Hence, every program part gets the
constraints of the functions that it assigns.
"""

from dataclasses import dataclass, field
from typing import Iterable, Sequence

from clingo_funasp import ast
from clingo_funasp.core import Library, Location, Position
from clingo_funasp.symbol import Infimum, Number

from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.types import SymbolSignature
from funasp.util.ast import create_body_literal, create_literal


def _location(library: Library) -> Location:
    """Return the location of the generated statements."""
    position = Position(library, "<functional>", 0, 0)
    return Location(position, position)


def _functional_constraint(
    library: Library, function: SymbolSignature, prefix: str = "F"
) -> ast.statements.StatementRule:
    """
    Generate a functional constraint for a single intensional function.

    Args:
        function (SymbolSignature): The intensional function to generate the constraint for.
        prefix (str): The prefix to use for the function name.

    Returns:
        ast.AST: The functional constraint as an AST node.
    """
    location = _location(library)
    arguments = [
        ast.terms.TermVariable(library, location, f"X{i}")
        for i in range(function.arity)
    ]
    value = ast.terms.TermVariable(library, location, "W")
    element_value = ast.terms.TermVariable(library, location, "V")
    minus_one = ast.terms.TermSymbolic(library, location, Number(library, -1))

    def atom(last: ast.terms.TermVariable) -> ast.terms.TermFunction:
        return ast.terms.TermFunction(
            library,
            location,
            f"{prefix}{function.name}",
            [ast.terms.ArgumentTuple(library, [*arguments, last])],
        )

    at_most_one = ast.body.BodyAggregate(
        library,
        location,
        ast.literals.Sign.Single,
        None,
        ast.aggregates.AggregateFunction.Sum,
        [
            ast.body.BodyAggregateElement(
                library,
                location,
                [minus_one, element_value],
                [create_literal(library, atom(element_value))],
            ),
        ],
        ast.literals.RightGuard(library, ast.literals.Relation.GreaterEqual, minus_one),
    )
    no_projection = ast.body.BodySimpleLiteral(
        library,
        ast.literals.LiteralComparison(
            library,
            location,
            ast.literals.Sign.NoSign,
            ast.terms.TermSymbolic(library, location, Infimum),
            [ast.literals.RightGuard(library, ast.literals.Relation.LessEqual, value)],
        ),
    )
    head = ast.head.HeadSimpleLiteral(
        library,
        ast.literals.LiteralBoolean(library, location, ast.literals.Sign.NoSign, False),
    )
    body: list[ast.body.BodyLiteral] = [
        create_body_literal(library, atom(value)),
        at_most_one,
        no_projection,
    ]
    return ast.statements.StatementRule(library, location, head, body)


@dataclass
class _Part:
    """A program part and the intensional functions that its rules assign."""

    name: str
    parameters: Sequence[str] = ()
    functions: set[SymbolSignature] = field(default_factory=set)


class ProgramParts:
    """
    Record which program part assigns which intensional functions.

    As in clingo, parts are identified by their name and number of parameters, and
    statements before the first ``#program`` directive belong to ``base``.
    """

    def __init__(self) -> None:
        """Start in the ``base`` part."""
        self._current = _Part("base")
        self._parts = {("base", 0): self._current}

    def enter(self, directive: ast.statements.StatementProgram) -> None:
        """Continue with the part that a ``#program`` directive selects."""
        name, parameters = directive.name, directive.arguments
        self._current = self._parts.setdefault(
            (name, len(parameters)), _Part(name, parameters)
        )

    def add(self, functions: Iterable[SymbolSignature]) -> None:
        """Add functions assigned in the current part."""
        self._current.functions.update(functions)

    def constraints(self, context: RewriteContext) -> list[ast.statements.Statement]:
        """
        Generate the uniqueness constraints to append to the program.

        A ``#program`` directive precedes the constraints of each part other than
        the one in which the program ends.
        """
        library = context.lib.library
        result: list[ast.statements.Statement] = []
        assigned = set().union(*(part.functions for part in self._parts.values()))
        # Functions declared in the context but not assigned belong to ``base``.
        self._parts[("base", 0)].functions |= context.constrained_functions - assigned
        current = self._current
        for part in self._parts.values():
            if not part.functions:
                continue
            if part is not current:
                result.append(
                    ast.statements.StatementProgram(
                        library, _location(library), part.name, part.parameters
                    )
                )
                current = part
            result.extend(
                _functional_constraint(library, function, context.prefix_function)
                for function in sorted(part.functions)
            )
        return result
