"""
Renaming of program parameters that have the name of a function.

In ``#program p(f).``, clingo replaces ``f`` in the statements of the part by the
argument with which the part is grounded. If ``f`` is also an intensional function without
arguments, then ``f`` in the statements means the function. The auxiliary atoms contain
the parameters, too, and there ``f`` must not be mistaken for the function. Hence, the
parameter gets another name.
"""

import re
from typing import Iterable

from clingo_funasp import ast

from funasp.ast import Statement
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.types import SymbolSignature


def rename_program_parameters(
    context: RewriteContext, statements: Iterable[Statement]
) -> None:
    """Give the parameters named like a function without arguments a fresh name."""
    statements = list(statements)
    used: set[str] = set()

    def rename(
        directive: ast.statements.Statement,
    ) -> ast.statements.Statement:
        """Rename the parameters of a ``#program`` directive."""
        if not isinstance(directive, ast.statements.StatementProgram):
            return directive
        parameters = list(directive.arguments)
        for i, name in enumerate(parameters):
            if SymbolSignature(name, 0) not in context.intensional_functions:
                continue
            if not used:
                for statement in statements:
                    used.update(re.findall(r"[\w']+", str(statement.original)))
            while (
                name in used
                or name in parameters
                or name in context.constants
                or SymbolSignature(name, 0) in context.intensional_functions
            ):
                name += "_"
            parameters[i] = name
        if parameters == list(directive.arguments):
            return directive
        return directive.update(context.lib.library, arguments=parameters)

    for statement in statements:
        statement.rewrite(rename)
