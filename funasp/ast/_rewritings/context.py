from typing import Iterable, Mapping

from clingo_funasp.ast import RewriteContext as ClingoRewriteContext

from funasp.ast._rewritings.types import SymbolSignature
from funasp.core import Library


class RewriteContext:
    """
    A class for FASP Rewrite Context.

    The Library instance and the prefix string are encapsulated within the RewriteContext.
    When rewriting statements or parsing files, these parameters should be accessed via
    the RewriteContext rather than passed separately.
    """

    def __init__(
        self,
        lib: Library = Library(),
        prefix_function: str = "F",
        *,
        intensional_functions: set[SymbolSignature] | None = None,
        constants: Iterable[str] = (),
        known_functions: Iterable[SymbolSignature] = (),
        unconstrained_functions: Mapping[SymbolSignature, str] | None = None,
    ):
        """
        Initialize the RewriteContext instance.

        ``constants`` are the names of the constants defined outside of the
        statements to rewrite, e.g., with the option ``-c``. ``known_functions``
        are the intensional functions assigned outside of these statements, whose
        uniqueness constraints have been added there. The constraints of
        ``unconstrained_functions``, which map to the program parts assigning them,
        were left out because they followed from the rules known at that point.
        """
        self.lib = lib
        self.prefix_function = prefix_function
        self.ctx = ClingoRewriteContext(self.lib.library, self.lib.clingo_logger)
        self.ctx.project_anonymous = True
        self.intensional_functions: set[SymbolSignature] = (
            set(intensional_functions) if intensional_functions is not None else set()
        )
        #: Functions that need a uniqueness constraint in the rewritten program.
        self.constrained_functions = set(self.intensional_functions)
        self.intensional_functions.update(known_functions)
        #: Functions assigned outside of the statements to rewrite.
        self.declared_functions = frozenset(self.intensional_functions)
        #: Functions without uniqueness constraint and the parts assigning them.
        self.unconstrained_functions = dict(unconstrained_functions or {})
        self.constants: set[str] = set(constants)
        self.program_parameters: tuple[str, ...] = ()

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
