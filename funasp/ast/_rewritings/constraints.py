"""
Generation of uniqueness constraints.

For every intensional function ``f/n`` collected during rewriting, a constraint

    :- Ff(X0,...,Xn-1,_), 1 < #count{ V : Ff(X0,...,Xn-1,V) }.

is appended, enforcing that ``f`` takes at most one value per argument tuple.

A constraint only takes effect if the program part it belongs to is grounded, and
then it covers the atoms known at that point. Hence, every program part gets the
constraints of the functions that it assigns. The same holds for the statements that
show assignments (see ``show_assignments.py``).
"""

from dataclasses import dataclass, field
from typing import Collection, Iterable, Sequence

from clingo_funasp import ast
from clingo_funasp.core import Library, Location, Position
from clingo_funasp.symbol import Number

from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.show_assignments import (
    hide_atoms,
    show_assignment,
)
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
    anonymous_variable = ast.terms.TermVariable(library, location, "_")
    return_variable = ast.terms.TermVariable(library, location, "V")
    if function.arity == 0:
        args1 = [anonymous_variable]
        args2 = [return_variable]
    else:
        args1 = [
            ast.terms.TermVariable(library, location, f"X{i}")
            for i in range(function.arity)
        ]
        args2 = list(args1)
        args1.append(anonymous_variable)
        args2.append(return_variable)
    name = f"{prefix}{function.name}"
    args1tuple = ast.terms.ArgumentTuple(library, args1)
    args2tuple = ast.terms.ArgumentTuple(library, args2)
    lit1 = create_body_literal(
        library,
        ast.terms.TermFunction(library, location, name, [args1tuple]),
    )
    lit2 = create_literal(
        library, ast.terms.TermFunction(library, location, name, [args2tuple])
    )
    agg = ast.body.BodyAggregate(
        library,
        location,
        ast.literals.Sign.NoSign,
        ast.literals.LeftGuard(
            library,
            ast.terms.TermSymbolic(library, location, Number(library, 1)),
            ast.literals.Relation.Less,
        ),
        ast.aggregates.AggregateFunction.Count,
        [
            ast.body.BodyAggregateElement(library, location, [return_variable], [lit2]),
        ],
        None,
    )
    head = ast.head.HeadSimpleLiteral(
        library,
        ast.literals.LiteralBoolean(library, location, ast.literals.Sign.NoSign, False),
    )
    return ast.statements.StatementRule(library, location, head, [lit1, agg])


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

    def constraints(
        self, context: RewriteContext, shown: Collection[SymbolSignature] = ()
    ) -> list[ast.statements.Statement]:
        """
        Generate the uniqueness constraints to append to the program.

        The assignments of the functions in ``shown`` are shown in the parts that
        assign them.

        A ``#program`` directive precedes the constraints of each part other than
        the one in which the program ends.
        """
        library = context.lib.library
        location = _location(library)
        result: list[ast.statements.Statement] = [
            hide_atoms(
                library,
                location,
                f"{context.prefix_function}{function.name}",
                function.arity + 1,
            )
            for function in sorted(shown)
        ]
        if context.show_assignments:
            result.extend(
                hide_atoms(library, location, name, arity)
                for name, arity in context.auxiliary_predicates
            )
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
                        library, location, part.name, part.parameters
                    )
                )
                current = part
            result.extend(
                _functional_constraint(library, function, context.prefix_function)
                for function in sorted(part.functions)
            )
            result.extend(
                show_assignment(context, location, function)
                for function in sorted(part.functions.intersection(shown))
            )
        return result
