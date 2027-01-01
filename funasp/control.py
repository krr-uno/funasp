import sys
from collections.abc import Callable
from typing import Any, Iterable, Optional, Sequence

import clingo_funasp
from clingo_funasp import ast
from clingo_funasp import solve as clingo_solve
from clingo_funasp import symbol
from clingo_funasp.theory import Theory

from funasp.ast import (
    RewriteContext,
    Statement,
    parse_files,
    parse_string,
    rewrite_statements,
)
from funasp.ast._rewritings.types import Dependent, SymbolSignature
from funasp.core import Library
from funasp.solve import Model
from funasp.theory import clingcon_definition, create_clingcon, uses_clingcon

_OnStats = Callable[[clingo_funasp.stats.Stats, clingo_funasp.stats.Stats], None]


class Control:

    def __init__(
        self,
        library: Library,
        options: Sequence[str] = (),
        prefix: str = "F",
        clingo_control: Optional[clingo_funasp.control.Control] = None,
        *,
        show_assignments: bool = False,
        clingcon: Theory | None = None,
        is_complete: bool = False,
    ):
        """
        Initialize the Control instance.

        If ``show_assignments`` is set, functions are shown as assignments that
        clingo's text output prints in their own section, instead of as prefixed
        atoms. This requires that the whole program is parsed in one call.

        ``clingcon`` is the theory object to use for constraints of clingcon. By
        default, it is created when a program with such constraints is parsed.

        ``is_complete`` promises that the whole program is parsed in one call and that
        parts without parameters are grounded at most once. The program then gets
        additional constraints that speed up the search.
        """
        self.library = library
        self.clingo_control = clingo_control or clingo_funasp.control.Control(
            library.library, options, logger=library.clingo_logger
        )
        self.prefix = prefix
        self._show_assignments = show_assignments
        self._is_complete = is_complete
        self._rewritten_programs: list[str] = []
        self._functions: set[SymbolSignature] = set()
        self._dependents: dict[SymbolSignature, set[Dependent]] = {}
        self._integer_functions: set[SymbolSignature] = set()
        self._result: Optional[clingo_funasp.solve.SolveResult] = None
        self._clingcon = clingcon
        self._theories: list[ast.statements.StatementTheory] = []
        #: The theory in use, which is None for programs without constraints.
        self._theory: Theory | None = None

    def _required_theory(
        self,
        statements: Sequence[Statement],
        definitions: Sequence[ast.statements.StatementTheory],
    ) -> Theory | None:
        """Return the theory object if the program has constraints of clingcon."""
        if self._theory is not None:
            return self._theory
        clingcon = self._clingcon or create_clingcon(self.library)
        defined = [*self._theories, *definitions]
        if not uses_clingcon(statements, defined, clingcon is not None):
            return None
        return clingcon

    def _join(self, statements: Sequence[Statement]) -> None:
        """Rewrite parsed statements and add them to the underlying clingo control."""
        definitions = [
            statement.original
            for statement in statements
            if isinstance(statement.original, ast.statements.StatementTheory)
        ]
        theory = self._required_theory(statements, definitions)
        rewrite_ctx = RewriteContext(
            self.library,
            self.prefix,
            constants=self.clingo_control.const_map,
            known_functions=self._functions,
            dependents=self._dependents,
            show_assignments=self._show_assignments,
            is_complete=self._is_complete,
            theories=self._theories,
            theory=theory,
            theory_definitions=clingcon_definition(self.library) if theory else (),
            integer_functions=self._integer_functions,
        )
        rewritten = rewrite_statements(rewrite_ctx, statements)
        program = ast.Program(self.library.library, self.library.clingo_logger)
        for wrapper in rewritten:
            for statement in wrapper.rewritten:
                program.add(statement)
        if theory is not None and self._theory is None:
            # A call that fails to rewrite its program must not register clingcon.
            theory.register(self.clingo_control)
            self._theory = theory
        self.clingo_control.join(program)
        self._rewritten_programs.append(
            "\n".join(str(s) for wrapper in rewritten for s in wrapper.rewritten)
        )
        self._functions = rewrite_ctx.intensional_functions
        self._dependents = rewrite_ctx.dependents
        self._integer_functions = rewrite_ctx.integer_functions
        self._theories.extend(definitions)

    def parse_files(self, files: Sequence[str]) -> None:
        """
        Parse the given FASP files, rewrite them to clingo AST statements, and
        add the result to the underlying clingo control. Also stores the
        rewritten program string for later retrieval via ``get_rewritten_program``.

        Intensional functions assigned in earlier calls are known in this one. A
        function has to be assigned before or in the call that uses it.
        Likewise, ``&int`` has to declare it before or in the call that assigns it.

        Parameters
        ----------
        files
            The paths of the files to parse and load.
        """
        self._join(parse_files(self.library, files))

    def parse_string(self, code: str) -> None:
        """
        Parse the given FASP string, rewrite it to clingo AST statements, and
        add the result to the underlying clingo control. Also stores the
        rewritten program string for later retrieval via ``get_rewritten_program``.

        Intensional functions assigned in earlier calls are known in this one. A
        function has to be assigned before or in the call that uses it.
        Likewise, ``&int`` has to declare it before or in the call that assigns it.

        Parameters
        ----------
        code
            The FASP program text to parse and load.
        """
        self._join(parse_string(self.library, code))

    def ground(
        self,
        parts: Sequence[tuple[str, Sequence[symbol.Symbol]]] = (("base", ()),),
        context: Any = None,
    ) -> clingo_funasp.ground.GroundResult:
        """
        Ground the given list of program parts specified by tuples of names and
        arguments.

        Parameters
        ----------
        parts
            List of tuples of program names and program arguments to ground.
        context
            A context object whose methods are called during grounding using
            the `@`-syntax (if omitted, those from the main module are used).

        Returns
        -------
        GroundResult
            The result of grounding as reported by clingo.

        Notes
        -----
        Note that parts of a logic program without an explicit `#program`
        specification are by default put into a program called `base` without
        arguments.
        """
        self.library.function_prefix = self.prefix
        return self.clingo_control.ground(parts, context)

    def solve(
        self,
        assumptions: Sequence[tuple[clingo_funasp.symbol.Symbol, bool] | int] = (),
        on_unsat: Callable[[Sequence[int]], None] | None = None,
        on_stats: _OnStats | None = None,
        on_finish: Callable[[clingo_funasp.solve.SolveResult], None] | None = None,
    ) -> Iterable[Model]:
        """Solve the current grounded program and yield wrapped FASP models."""
        theory = self._theory
        on_model: Callable[[clingo_solve.Model], None] | None = None
        if theory is not None:
            theory.prepare(self.clingo_control)
            on_model = theory.on_model
            on_stats = self._with_theory_statistics(theory, on_stats)
        with self.clingo_control.start_solve(
            assumptions=assumptions,
            on_model=on_model,
            on_unsat=on_unsat,
            on_stats=on_stats,
            on_finish=on_finish,
            yield_=True,
        ) as handle:
            for model in handle:
                yield Model(model, self.prefix)
            self._result = handle.get()

    @staticmethod
    def _with_theory_statistics(theory: Theory, on_stats: _OnStats | None) -> _OnStats:
        """Let the theory add its statistics before they are passed to a callback."""
        if on_stats is None:
            return theory.on_stats

        def callback(
            step: clingo_funasp.stats.Stats, accu: clingo_funasp.stats.Stats
        ) -> None:
            theory.on_stats(step, accu)
            on_stats(step, accu)

        return callback

    def print_model(self, model: clingo_solve.Model, _: Callable[[], None]) -> None:
        """Print a model using the FASP-aware model formatter."""
        sys.stdout.write(str(Model(model, self.prefix)))
        sys.stdout.write("\n")

    def main(self) -> None:
        """
        Main function to be called after parsing and grounding.
        """
        self.library.function_prefix = self.prefix
        self.clingo_control.main(self._theory)

    def get_rewritten_program(self) -> str:
        """
        Get the rewritten ASP program of all parse calls as a string.

        The program of each call starts with ``#program base.``

        Returns
        -------
        str
            The rewritten ASP program.

        Raises
        ------
        ValueError
            If no program has been parsed yet.
        """
        if not self._rewritten_programs:
            raise ValueError("No program has been parsed yet.")
        return "\n".join(self._rewritten_programs)
