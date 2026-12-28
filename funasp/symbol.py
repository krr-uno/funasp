from dataclasses import dataclass
from typing import Self, Sequence

from clingo_funasp.symbol import Symbol, SymbolType

#: The name of the binary symbols that represent shown assignments. It is shared
#: with clingcon.
ASSIGNMENT_NAME = "__csp"


def is_assignment(symbol: Symbol) -> bool:
    """Return whether a symbol represents a shown assignment."""
    return symbol.match(ASSIGNMENT_NAME, 2)


@dataclass(frozen=True, slots=True, order=True)
class FunctionSymbol:

    name: str
    value: Symbol
    arguments: Sequence[Symbol] = ()

    def __repr__(self) -> str:
        """
        Return the string representation of the function symbol.
        """
        args = ",".join(map(str, self.arguments))
        if args:
            args = f"({args})"
        return f"{self.name}{args}={str(self.value)}"

    @classmethod
    def from_assignment(cls, symbol: Symbol) -> Self:
        """
        Convert a symbol that represents a shown assignment to a function symbol.

        The function is given by a string if its name is also that of a constant.
        """
        assert is_assignment(symbol)
        function, value = symbol.arguments
        if function.type == SymbolType.String:
            return cls(function.string, value)
        return cls(function.name, value, function.arguments)

    @classmethod
    def from_symbol(cls, symbol: Symbol, prefix_len: int = 1) -> Self:
        """
        Convert a clingo symbol to a function symbol.

        Parameters
        ----------
        symbol : clingo.Symbol
            The clingo symbol to convert.

        Returns
        -------
        FunctionSymbol
            The converted function symbol.
        """
        assert len(symbol.name) > prefix_len
        assert symbol.type == SymbolType.Function
        assert len(symbol.arguments) >= 1

        name = symbol.name[prefix_len:]
        args = symbol.arguments[:-1]
        return_value = symbol.arguments[-1]
        return cls(name, return_value, args)
        # return cls(
        #     symbol.arguments[0].name, symbol.arguments[1], symbol.arguments[0].arguments
        # )
