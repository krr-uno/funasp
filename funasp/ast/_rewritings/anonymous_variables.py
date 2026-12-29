"""
Names for the anonymous variables that clingo replaced.

Clingo's rewriting replaces an anonymous variable by one with a name like ``__A_0``. If the
variable is equated with another one, the new name takes the place of both, so that

    a(Y,Z) :- d(X), X = _, e(X,Y), e(X,Z).

becomes

    a(Y,Z) :- d(__A_0), e(__A_0,Y), e(__A_0,Z).

These variables are still marked as anonymous. When clingo rewrites the statement once more
as part of the program, it would thus treat every occurrence as a different variable. Hence,
this module turns them into ordinary variables. The ones that occur only once stay
anonymous, so that clingo can still project them out.
"""

from collections import Counter
from typing import Any

from clingo_funasp import ast
from clingo_funasp.core import Library

#: The names that clingo gives to variables start with this prefix.
_PREFIX = "__A_"


def name_anonymous_variables(
    library: Library, statement: ast.statements.Statement
) -> ast.statements.Statement:
    """Turn the anonymous variables that occur several times into ordinary ones."""
    # Printing is much faster than visiting the nodes, and few statements have them.
    if _PREFIX not in str(statement):
        return statement
    occurrences: Counter[str] = Counter()

    def count(node: Any) -> None:
        if isinstance(node, ast.terms.TermVariable):
            if node.anonymous and node.name.startswith(_PREFIX):
                occurrences[node.name] += 1
        elif not isinstance(
            node, ast.terms.TermSymbolic | ast.theory.TheoryTermSymbolic
        ):
            node.visit(count)

    count(statement)
    if not occurrences or max(occurrences.values()) == 1:
        return statement

    def visit(node: Any) -> Any:
        if isinstance(node, ast.terms.TermVariable):
            if occurrences[node.name] > 1:
                return node.update(library, anonymous=False)
            return None
        return node.transform(library, visit)

    result = visit(statement) or statement
    assert isinstance(result, ast.statements.Statement)
    return result
