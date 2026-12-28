"""
Generation of uniqueness constraints.

For every intensional function ``f/n`` collected during rewriting, a constraint

    :- MDF_f(X0,...,Xn-1), 1 < #count{ V : Ff(X0,...,Xn-1,V) }.

is appended, enforcing that ``f`` takes at most one value per argument tuple. The
auxiliary atoms cover the function terms that the program part may assign (see
``assigned_terms.py``). If these atoms are missing or incomplete, the constraint contains
``Ff(X0,...,Xn-1,_)`` instead. This is the case for functions that are declared in the
context but not assigned, and if an earlier program derives the atoms from those of a
function that is now assigned again.

A constraint only takes effect if the program part it belongs to is grounded, and
then it covers the atoms known at that point. Hence, every program part gets the
constraints of the functions that it assigns, with its own auxiliary atoms. The same
holds for the statements that show assignments (see ``show_assignments.py``).
"""

from dataclasses import dataclass, field
from typing import Collection, Iterable, Sequence

from clingo_funasp import ast
from clingo_funasp.core import Library, Location, Position
from clingo_funasp.symbol import Number

from funasp.ast._rewritings.assigned_terms import parameter_terms
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.show_assignments import (
    hide_atoms,
    show_assignment,
)
from funasp.ast._rewritings.types import Dependent, SymbolSignature
from funasp.util.ast import create_body_literal, create_literal


def _location(library: Library) -> Location:
    """Return the location of the generated statements."""
    position = Position(library, "<functional>", 0, 0)
    return Location(position, position)


def _functional_constraint(
    context: RewriteContext,
    function: SymbolSignature,
    auxiliary: str | None = None,
    parameters: Sequence[str] = (),
) -> ast.statements.StatementRule:
    """
    Generate a functional constraint for a single intensional function.

    Args:
        context (RewriteContext): The rewrite context.
        function (SymbolSignature): The intensional function to generate the constraint for.
        auxiliary (str | None): The auxiliary predicate for the terms that are assigned.
        parameters (Sequence[str]): The parameters of the program part.

    Returns:
        ast.AST: The functional constraint as an AST node.
    """
    library = context.lib.library
    location = _location(library)
    anonymous_variable = ast.terms.TermVariable(library, location, "_")
    return_variable = ast.terms.TermVariable(library, location, "V")
    arguments: list[ast.terms.Term] = [
        ast.terms.TermVariable(library, location, f"X{i}")
        for i in range(function.arity)
    ]
    name = f"{context.prefix_function}{function.name}"

    def atom(name: str, arguments: Sequence[ast.terms.Term]) -> ast.terms.TermFunction:
        entry = ast.terms.ArgumentTuple(library, arguments)
        return ast.terms.TermFunction(library, location, name, [entry])

    if auxiliary is None:
        binding = atom(name, [*arguments, anonymous_variable])
    else:
        terms = parameter_terms(context, location, parameters)
        binding = atom(auxiliary, [*arguments, *terms])
    lit1 = create_body_literal(library, binding)
    lit2 = create_literal(library, atom(name, [*arguments, return_variable]))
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
    """A program part and the auxiliary predicates of the functions it assigns."""

    name: str
    parameters: Sequence[str] = ()
    functions: dict[SymbolSignature, str] = field(default_factory=dict)
    #: Functions for which the auxiliary atoms are missing or incomplete.
    projected: set[SymbolSignature] = field(default_factory=set)


class ProgramParts:
    """
    Record which program part assigns which intensional functions.

    As in clingo, parts are identified by their name and number of parameters, and
    statements before the first ``#program`` directive belong to ``base``.
    """

    def __init__(self, context: RewriteContext) -> None:
        """Start in the ``base`` part."""
        self._context = context
        self._base = self._current = _Part("base")
        self._parts = {("base", 0): self._base}
        self._assigning: dict[SymbolSignature, list[_Part]] = {}

    def restart(self) -> None:
        """Return to the beginning of the program for a second pass."""
        self._current = self._base

    def enter(self, directive: ast.statements.StatementProgram) -> None:
        """Continue with the part that a ``#program`` directive selects."""
        name, parameters = directive.name, directive.arguments
        self._current = self._parts.setdefault(
            (name, len(parameters)), _Part(name, parameters)
        )

    def assign(self, functions: Iterable[SymbolSignature]) -> None:
        """Record that the current part assigns the functions."""
        for function in functions:
            parts = self._assigning.setdefault(function, [])
            if self._current not in parts:
                parts.append(self._current)

    def maybe_defined_name(self, function: SymbolSignature) -> str:
        """
        Return the auxiliary predicate for a function assigned in the current part.

        Each part has its own predicate, so that grounding one part does not redefine
        the auxiliary atoms of another.
        """
        return self._maybe_defined_name(self._current, function)

    def _maybe_defined_name(self, part: _Part, function: SymbolSignature) -> str:
        """Return the auxiliary predicate for a function assigned in the given part."""
        name = part.functions.get(function)
        if name is None:
            arity = function.arity + len(part.parameters)
            name = self._context.lib.fresh_maybe_defined_name(
                function.name,
                arity,
                self._context.prefix_function,
                part.name,
            )
            part.functions[function] = name
            self._context.auxiliary_predicates.append(SymbolSignature(name, arity))
        return name

    def derive_from(
        self, function: SymbolSignature, others: Sequence[SymbolSignature]
    ) -> list[str] | None:
        """
        Return the auxiliary predicates from which the one of a function can be derived.

        The current part assigns values to ``function`` that contain the ``others``. The
        result is ``None`` if the auxiliary atoms of some of them do not cover all their
        terms, because they are assigned in several parts, for each value of a parameter,
        or outside of the program. Recursive functions are excluded as well: since the
        auxiliary atoms ignore the values, there could be infinitely many.
        """
        names: list[str] = []
        for other in others:
            parts = self._assigning.get(other, [])
            if (
                len(parts) != 1
                or parts[0].parameters
                or other in self._context.declared_functions
                or any(
                    dependent.function == other
                    for dependent in self._dependents([function])
                )
                or other == function
            ):
                return None
            names.append(self._maybe_defined_name(parts[0], other))
        part = self._current
        dependent = Dependent(function, part.name, tuple(part.parameters))
        for other in others:
            self._context.dependents.setdefault(other, set()).add(dependent)
        return names

    def _dependents(self, functions: Iterable[SymbolSignature]) -> set[Dependent]:
        """Return the direct and indirect dependents of the functions."""
        result: set[Dependent] = set()
        pending = list(functions)
        while pending:
            new = self._context.dependents.get(pending.pop(), set()) - result
            result |= new
            pending.extend(dependent.function for dependent in new)
        return result

    def _add_projected(self) -> None:
        """Record the functions whose constraints cannot rely on auxiliary atoms."""
        # Functions declared in the context but not assigned belong to ``base``.
        self._base.projected |= (
            self._context.constrained_functions - self._assigning.keys()
        )
        # If a function of an earlier program is assigned again, the auxiliary atoms
        # that this program derives from those of the function are incomplete.
        reassigned = self._context.declared_functions & self._assigning.keys()
        for function, name, parameters in self._dependents(reassigned):
            part = self._parts.setdefault(
                (name, len(parameters)), _Part(name, parameters)
            )
            part.projected.add(function)

    def constraints(
        self, shown: Collection[SymbolSignature] = ()
    ) -> list[ast.statements.Statement]:
        """
        Generate the uniqueness constraints to append to the program.

        The assignments of the functions in ``shown`` are shown in the parts that
        assign them.

        A ``#program`` directive precedes the constraints of each part other than
        the one in which the program ends.
        """
        context = self._context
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
        self._add_projected()
        current = self._current
        for part in self._parts.values():
            if not part.functions and not part.projected:
                continue
            if part is not current:
                result.append(
                    ast.statements.StatementProgram(
                        library, location, part.name, part.parameters
                    )
                )
                current = part
            result.extend(
                _functional_constraint(context, function, name, part.parameters)
                for function, name in sorted(part.functions.items())
            )
            result.extend(
                _functional_constraint(context, function)
                for function in sorted(part.projected)
            )
            result.extend(
                show_assignment(context, location, function)
                for function in sorted(
                    (part.functions.keys() | part.projected).intersection(shown)
                )
            )
        return result
