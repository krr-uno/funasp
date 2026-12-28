"""Types shared by the rewriting steps."""

from typing import NamedTuple

from clingo_funasp import ast


class SymbolSignature(NamedTuple):
    """
    Represents a function symbol with its name and arity.

    Attributes:
        name (str): The name of the function.
        arity (int): The number of arguments the function takes.
    """

    name: str
    arity: int

    def __str__(self) -> str:
        """Return the string form of the signature as name/arity."""
        return f"{self.name}/{self.arity}"


#: The statements with a body, in which functions are evaluated as in a rule.
StatementWithBody = (
    ast.statements.StatementRule
    | ast.statements.StatementWeakConstraint
    | ast.statements.StatementEdge
    | ast.statements.StatementExternal
    | ast.statements.StatementHeuristic
    | ast.statements.StatementProject
    | ast.statements.StatementShow
)
