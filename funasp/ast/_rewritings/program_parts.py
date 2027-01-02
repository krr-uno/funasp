"""
The program parts and the intensional functions that they assign.

This describes the program after the first pass of the pipeline. The later passes read
the description, but do not change which part assigns which function.

As in clingo, parts are identified by their name and number of parameters, and statements
before the first ``#program`` directive belong to ``base``. A part may have several
sections, each of which starts with a directive and may name the parameters differently.
"""

from collections.abc import Iterable, Iterator
from dataclasses import dataclass, field

from clingo_funasp import ast

from funasp.ast import Statement
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.types import SymbolSignature
from funasp.core import maybe_defined_name


@dataclass(eq=False)
class Part:
    """
    A program part with the functions that it assigns.

    The ``parameters`` are named as in its first section. The ``predicates`` are the
    auxiliary ones saying which terms of each function may be defined. Each part has its
    own, so that grounding one part does not redefine the auxiliary atoms of another.
    """

    name: str
    parameters: tuple[str, ...] = ()
    predicates: dict[SymbolSignature, str] = field(default_factory=dict)


@dataclass(eq=False)
class Section:
    """A ``#program`` directive and the statements up to the next one."""

    part: Part
    parameters: tuple[str, ...] = ()
    statements: list[Statement] = field(default_factory=list)


class ProgramParts:
    """The sections of a program and the parts that they belong to."""

    def __init__(
        self,
        context: RewriteContext,
        statements: Iterable[tuple[Statement, Iterable[SymbolSignature]]],
    ) -> None:
        """Split the statements, which are given with the functions that they assign."""
        base = Part("base")
        #: The parts in the order of their first sections.
        self.parts = {("base", 0): base}
        self.sections = [Section(base)]
        self._assigning: dict[SymbolSignature, list[Part]] = {}
        for statement, functions in statements:
            for directive in statement.rewritten:
                if isinstance(directive, ast.statements.StatementProgram):
                    parameters = tuple(directive.arguments)
                    part = self.parts.setdefault(
                        (directive.name, len(parameters)),
                        Part(directive.name, parameters),
                    )
                    self.sections.append(Section(part, parameters))
            section = self.sections[-1]
            section.statements.append(statement)
            for function in sorted(functions):
                if function not in section.part.predicates:
                    self._assign(context, section.part, function)

    def _assign(
        self, context: RewriteContext, part: Part, function: SymbolSignature
    ) -> None:
        """Record that a part assigns a function."""
        self._assigning.setdefault(function, []).append(part)
        part.predicates[function] = context.add_part_predicate(
            maybe_defined_name(function.name, context.prefix_function),
            function.arity,
            part.name,
            part.parameters,
        )

    def enter_sections(self, context: RewriteContext) -> Iterator[Section]:
        """Yield the sections, setting the program parameters of each one."""
        for section in self.sections:
            context.set_program_parameters(section.parameters)
            yield section
        context.set_program_parameters(())

    @property
    def assigned_functions(self) -> frozenset[SymbolSignature]:
        """The functions that the program assigns."""
        return frozenset(self._assigning)

    def only_part(self, function: SymbolSignature) -> Part | None:
        """Return the part that assigns a function if there is exactly one."""
        parts = self._assigning.get(function, [])
        return parts[0] if len(parts) == 1 else None
