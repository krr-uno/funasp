from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field

from clingo_funasp import ast
from clingo_funasp.ast import RewriteContext as ClingoRewriteContext
from clingo_funasp.theory import Theory

from funasp.ast._rewritings.types import Dependent, SymbolSignature
from funasp.core import Library


@dataclass(frozen=True)
class EarlierPrograms:
    """What programs that were rewritten before tell about the next one."""

    #: The functions that they assign, whose uniqueness constraints they contain.
    functions: frozenset[SymbolSignature] = frozenset()
    #: For each function, those with auxiliary atoms derived from its atoms.
    dependents: Mapping[SymbolSignature, frozenset[Dependent]] = field(
        default_factory=dict
    )
    #: The functions declared with ``&int``.
    integer_functions: frozenset[SymbolSignature] = frozenset()
    #: The theory definitions.
    theories: Sequence[ast.statements.StatementTheory] = ()


class RewriteContext:
    """
    A class for FASP Rewrite Context.

    The Library instance and the prefix string are encapsulated within the RewriteContext.
    When rewriting statements or parsing files, these parameters should be accessed via
    the RewriteContext rather than passed separately.
    """

    def __init__(
        self,
        lib: Library | None = None,
        prefix_function: str = "F",
        *,
        intensional_functions: set[SymbolSignature] | None = None,
        constants: Iterable[str] = (),
        earlier: EarlierPrograms = EarlierPrograms(),
        show_assignments: bool = False,
        is_complete: bool = False,
        theory: Theory | None = None,
        theory_definitions: Iterable[ast.statements.StatementTheory] = (),
    ):
        """
        Initialize the RewriteContext instance.

        A new library is created if none is given.
        ``constants`` are the names of the constants defined outside of the
        statements to rewrite, e.g., with the option ``-c``. ``earlier`` describes the
        programs that the statements extend.
        ``show_assignments`` shows functions as assignments instead of prefixed atoms.
        ``is_complete`` promises that the statements are the whole program, so that no
        function gets more values later.
        ``theory`` is the solver that rewrites its theory atoms, if any, which are the
        ones in ``theory_definitions``.
        """
        self.lib = Library() if lib is None else lib
        self.show_assignments = show_assignments
        self.is_complete = is_complete
        self.prefix_function = prefix_function
        self.lib.function_prefix = prefix_function
        self.ctx = ClingoRewriteContext(self.lib.library, self.lib.clingo_logger)
        self.ctx.project_anonymous = True
        self.intensional_functions: set[SymbolSignature] = (
            set(intensional_functions) if intensional_functions is not None else set()
        )
        #: Functions that need a uniqueness constraint in the rewritten program.
        self.constrained_functions = set(self.intensional_functions)
        self.intensional_functions.update(earlier.functions)
        #: Functions that may be assigned outside of the statements to rewrite.
        self.declared_functions = frozenset(self.intensional_functions)
        #: For each function, those with auxiliary atoms derived from its atoms.
        self.dependents: dict[SymbolSignature, set[Dependent]] = {
            function: set(others) for function, others in earlier.dependents.items()
        }
        #: Predicates added by the rewriting, in the order of their creation.
        self.auxiliary_predicates: list[SymbolSignature] = []
        #: Functions in literals like ``f(X) = _``, which test if they are defined.
        self.tested_functions: set[SymbolSignature] = set()
        #: Functions for which clasp benefits from sharing one atom for these tests.
        self.projected_functions: frozenset[SymbolSignature] = frozenset()
        #: Whether a head has a conditional literal, whose condition must not depend
        #: positively on the head.
        self.has_conditional_heads = False
        self.constants: set[str] = set(constants)
        self.program_parameters: tuple[str, ...] = ()
        self.theory = theory
        #: Functions declared with ``&int``, which can be used in constraints.
        self.integer_functions = set(earlier.integer_functions)
        self._theories: list[ast.statements.StatementTheory] = []
        #: Theory atoms that the program defines itself.
        self.theory_atoms: set[SymbolSignature] = set()
        #: Theory atoms that are directives, which do not depend on rule bodies.
        self.theory_directives: set[SymbolSignature] = set()
        for definition in theory_definitions:
            self._define(definition)
        for definition in earlier.theories:
            self.add_theory(definition)

    def add_theory(self, definition: ast.statements.StatementTheory) -> None:
        """Add a theory definition of the program."""
        self._theories.append(definition)
        self._define(definition)
        self.theory_atoms.update(
            SymbolSignature(atom.name, atom.arity) for atom in definition.atoms
        )

    def _define(self, definition: ast.statements.StatementTheory) -> None:
        """Add a theory definition, which clingo needs to rewrite theory atoms."""
        self.ctx.add_theory(definition)
        self.theory_directives.update(
            SymbolSignature(atom.name, atom.arity)
            for atom in definition.atoms
            if atom.atom_type == ast.statements.TheoryAtomType.Directive
        )

    def extend_earlier(self) -> EarlierPrograms:
        """Return the description for the next program once this one is rewritten."""
        return EarlierPrograms(
            functions=frozenset(self.intensional_functions),
            dependents={
                function: frozenset(others)
                for function, others in self.dependents.items()
            },
            integer_functions=frozenset(self.integer_functions),
            theories=tuple(self._theories),
        )

    def all_dependents(self, functions: Iterable[SymbolSignature]) -> set[Dependent]:
        """Return the direct and indirect dependents of the functions."""
        result: set[Dependent] = set()
        pending = list(functions)
        while pending:
            new = self.dependents.get(pending.pop(), set()) - result
            result |= new
            pending.extend(dependent.function for dependent in new)
        return result

    def add_part_predicate(
        self, name: str, arity: int, part: str, parameters: Sequence[str]
    ) -> str:
        """
        Add an auxiliary predicate that belongs to a program part and return its name.

        Its atoms have the parameters of the part as additional arguments.
        """
        arity += len(parameters)
        name = self.lib.fresh_part_name(name, arity, part)
        self.auxiliary_predicates.append(SymbolSignature(name, arity))
        return name

    def set_program_parameters(self, parameters: Iterable[str]) -> None:
        """
        Set the parameters of the program part whose statements come next.

        Clingo simplifies terms while rewriting. It must not evaluate terms over
        constants and program parameters, like ``1..n``, whose values are only
        substituted when the rewritten program is joined into a control.
        """
        self.program_parameters = tuple(parameters)
        self.ctx.clear_params()
        for name in sorted(self.constants.union(self.program_parameters)):
            self.ctx.add_param(name)
