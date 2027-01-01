from dataclasses import dataclass
from typing import Self, Sequence

from clingo_funasp.symbol import Symbol, SymbolType

#: The name of the binary symbols that represent shown assignments. It is shared
#: with clingcon.
ASSIGNMENT_NAME = "__csp"
#: The name of the unary symbol for the cost of an objective, as in ``3@0``.
COST_NAME = "__csp_cost"


def is_assignment(symbol: Symbol) -> bool:
    """Return whether a symbol represents a shown assignment."""
    return symbol.match(ASSIGNMENT_NAME, 2)


def is_cost(symbol: Symbol) -> bool:
    """Return whether a symbol represents the cost of an objective of clingcon."""
    return symbol.match(COST_NAME, 1)


def is_function_atom(symbol: Symbol, prefix: str) -> bool:
    """
    Return whether a symbol has the form of an atom ``Ff(t,v)`` for the prefix ``F``.

    Prefixes like ``p`` can also start the names of predicates. Those without arguments,
    with a sign, or with the prefix as their name do not represent functions.
    """
    return (
        symbol.type == SymbolType.Function
        and symbol.is_positive
        and symbol.name.startswith(prefix)
        and len(symbol.name) > len(prefix)
        and len(symbol.arguments) >= 1
    )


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
        Variables of clingcon can also be tuples or have a sign. Their text is used
        as the name.
        """
        assert is_assignment(symbol)
        function, value = symbol.arguments
        if function.type == SymbolType.String:
            return cls(function.string, value)
        if function.type != SymbolType.Function or not function.is_positive:
            return cls(str(function), value)
        return cls(function.name, value, tuple(function.arguments))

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
        args = tuple(symbol.arguments[:-1])
        return_value = symbol.arguments[-1]
        return cls(name, return_value, args)
        # return cls(
        #     symbol.arguments[0].name, symbol.arguments[1], symbol.arguments[0].arguments
        # )
