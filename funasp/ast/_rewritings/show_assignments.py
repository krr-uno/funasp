"""
Presentation of assignments as terms that clingo prints in their own section.

Clingo's text output recognizes assignments by a binary symbol, selected with the
option ``--out-assign``, and prints ``__csp(f(1),2)`` as ``f(1)=2`` below the
caption ``Assignment:``. To use this, every shown intensional function ``f/n``
gets the statement

    #show __csp(f(X0,...,Xn-1),V): Ff(X0,...,Xn-1,V).

and the atoms over ``Ff/n+1`` are not shown themselves. Neither are those over the
auxiliary predicates that the rewriting adds. The symbol is the one that
clingcon uses for the values of its variables.

As in clingo, all functions are shown unless the program selects what to show with
``#show.`` or a signature. Hence, the whole program has to be rewritten at once.
"""

from typing import Iterable

from clingo_funasp import ast
from clingo_funasp.core import Library, Location
from clingo_funasp.symbol import String

from funasp.ast import Statement
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.types import SymbolSignature
from funasp.symbol import ASSIGNMENT_NAME
from funasp.util.ast import create_body_literal


def select_shown_functions(
    context: RewriteContext, statements: Iterable[Statement]
) -> set[SymbolSignature]:
    """
    Return the functions to show and stop showing the atoms that represent them.

    The signatures of functions in the rewritten statements are replaced in place.
    """
    library = context.lib.library
    prefixed = {
        (f"{context.prefix_function}{function.name}", function.arity + 1): function
        for function in context.intensional_functions
    }
    show_all = True
    selected: set[SymbolSignature] = set()
    hidden: set[SymbolSignature] = set()

    def rewrite(statement: ast.statements.Statement) -> ast.statements.Statement:
        """Replace the signature of a function by ``#show.``."""
        nonlocal show_all
        if isinstance(statement, ast.statements.StatementShowNothing):
            show_all = False
        if not isinstance(statement, ast.statements.StatementShowSignature):
            return statement
        function = prefixed.get((statement.name, statement.arity))
        if not statement.value:
            if function is not None:
                hidden.add(function)
            return statement
        show_all = False
        if function is None:
            return statement
        selected.add(function)
        return ast.statements.StatementShowNothing(library, statement.location)

    for wrapper in statements:
        wrapper.rewrite(rewrite)
    return context.intensional_functions - hidden if show_all else selected


def hide_atoms(
    library: Library, location: Location, name: str, arity: int
) -> ast.statements.StatementShowSignature:
    """Generate ``#show name/arity. [false]``, which leaves other atoms alone."""
    return ast.statements.StatementShowSignature(
        library, location, name, arity, value=False
    )


def show_assignment(
    context: RewriteContext, location: Location, function: SymbolSignature
) -> ast.statements.StatementShow:
    """Generate the statement that shows the assignments of a function."""
    library = context.lib.library
    value = ast.terms.TermVariable(library, location, "V")
    arguments = [
        ast.terms.TermVariable(library, location, f"X{i}")
        for i in range(function.arity)
    ]

    def term(name: str, args: list[ast.terms.TermVariable]) -> ast.terms.TermFunction:
        """Create a function term."""
        return ast.terms.TermFunction(
            library, location, name, [ast.terms.ArgumentTuple(library, args)]
        )

    key: ast.terms.Term = term(function.name, arguments)
    if function.arity == 0 and function.name in context.constants:
        # Clingo replaces the name by the value of the constant.
        key = ast.terms.TermSymbolic(library, location, String(library, function.name))
    pair = ast.terms.TermFunction(
        library,
        location,
        ASSIGNMENT_NAME,
        [ast.terms.ArgumentTuple(library, [key, value])],
    )
    atom = term(f"{context.prefix_function}{function.name}", [*arguments, value])
    return ast.statements.StatementShow(
        library, location, pair, [create_body_literal(library, atom)]
    )
