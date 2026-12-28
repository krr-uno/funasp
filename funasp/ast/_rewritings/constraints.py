"""
Generation of uniqueness constraints.

For every intensional function ``f/n`` collected during rewriting, a constraint

    :- AUXi(X0,...,Xn-1), 1 < #count{ V : Ff(X0,...,Xn-1,V) }.

is appended, enforcing that ``f`` takes at most one value per argument tuple. The
auxiliary atoms cover the function terms that the program part may assign (see
``assigned_terms.py``). Functions that are declared in the context but not assigned
have no such atoms; their constraints contain ``Ff(X0,...,Xn-1,_)`` instead.

A constraint only takes effect if the program part it belongs to is grounded, and
then it covers the atoms known at that point. Hence, every program part gets the
constraints of the functions that it assigns, with its own auxiliary atoms.
"""

from dataclasses import dataclass, field
from typing import Sequence

from clingo_funasp import ast
from clingo_funasp.core import Library, Location, Position
from clingo_funasp.symbol import Number

from funasp.ast._rewritings.assigned_terms import parameter_terms
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.types import SymbolSignature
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
    functions: dict[SymbolSignature, str | None] = field(default_factory=dict)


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

    def enter(self, directive: ast.statements.StatementProgram) -> None:
        """Continue with the part that a ``#program`` directive selects."""
        name, parameters = directive.name, directive.arguments
        self._current = self._parts.setdefault(
            (name, len(parameters)), _Part(name, parameters)
        )

    def auxiliary_name(self, function: SymbolSignature) -> str:
        """
        Return the auxiliary predicate for a function assigned in the current part.

        Each part has its own predicate, so that grounding one part does not redefine
        the auxiliary atoms of another.
        """
        name = self._current.functions.get(function)
        if name is None:
            name = self._context.lib.fresh_auxiliary_name()
            self._current.functions[function] = name
        return name

    def constraints(self) -> list[ast.statements.Statement]:
        """
        Generate the uniqueness constraints to append to the program.

        A ``#program`` directive precedes the constraints of each part other than
        the one in which the program ends.
        """
        library = self._context.lib.library
        result: list[ast.statements.Statement] = []
        assigned = set().union(*(part.functions for part in self._parts.values()))
        # Functions declared in the context but not assigned belong to ``base``.
        for function in self._context.constrained_functions - assigned:
            self._base.functions[function] = None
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
                _functional_constraint(self._context, function, name, part.parameters)
                for function, name in sorted(part.functions.items())
            )
        return result
