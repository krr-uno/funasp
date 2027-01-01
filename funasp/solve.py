from typing import Sequence

from clingo_funasp import solve
from clingo_funasp.symbol import Symbol, SymbolType

from funasp.core import is_auxiliary_name
from funasp.symbol import (
    FunctionSymbol,
    is_assignment,
    is_cost,
    is_function_atom,
)


class Model:
    """
    Provides access to a model during a solve call and provides a
    `SolveContext` object to influence the running search.

    Notes
    -----
    The string representation of a model object is similar to the output of
    models by clingo using the default output.

    `Model` objects cannot be constructed from Python. Instead they are obained
    during solving (see `Control.solve`). Furthermore, the lifetime of a model
    object is limited to the scope of the callback it was passed to or until
    the search for the next model is started. They must not be stored for later
    use.
    """

    def __init__(self, model: solve.Model, prefix: str = "F"):
        """Initialize the Model instance."""
        self.clingo_model = model
        self.prefix = prefix

    def predicate_symbols(
        self,
        shown: bool = False,
        atoms: bool = False,
        terms: bool = False,
        theory: bool = False,
    ) -> Sequence[Symbol]:
        """
        Return the list of atoms, terms, or CSP assignments in the model.

        Function atoms, auxiliary atoms added by the rewriting, and the values of
        variables and the cost added by clingcon are left out.

        Parameters
        ----------
        atoms
            Select all atoms in the model (independent of `#show` statements).
        terms
            Select all terms displayed with `#show` statements in the model.
        shown
            Select all atoms and terms as outputted by clingo.
        theory
            Select atoms added with `Model.extend`.

        Returns
        -------
        The selected symbols.
        """
        return [
            symbol
            for symbol in self.clingo_model.symbols(shown, atoms, terms, theory)
            if symbol.type != SymbolType.Function
            or not (
                is_function_atom(symbol, self.prefix)
                or is_auxiliary_name(symbol.name, self.prefix)
                or is_assignment(symbol)
                or is_cost(symbol)
            )
        ]

    def function_symbols(
        self,
        shown: bool = False,
        atoms: bool = False,
        terms: bool = False,
        theory: bool = False,
    ) -> Sequence[FunctionSymbol]:
        """
        Return the shown function assignments extracted from the underlying model.

        With ``shown`` or ``theory``, this includes the variables of clingcon. Each
        assignment is listed once, even if it is represented by an atom and a term.
        """
        symbols = [
            (
                FunctionSymbol.from_assignment(symbol)
                if is_assignment(symbol)
                else FunctionSymbol.from_symbol(symbol, len(self.prefix))
            )
            for symbol in self.clingo_model.symbols(shown, atoms, terms, theory)
            if symbol.type == SymbolType.Function
            and (is_function_atom(symbol, self.prefix) or is_assignment(symbol))
            and not is_auxiliary_name(symbol.name, self.prefix)
        ]
        return list(dict.fromkeys(symbols))

    def to_str(self, *, ordered: bool = False) -> str:
        """
        Return a string representation of the model.

        Parameters
        ----------
        ordered
            If True, the atoms in the model are sorted before printing.

        Returns
        -------
        A string representation of the model.
        """
        predicate_atoms = [str(atom) for atom in self.predicate_symbols(shown=True)]
        function_atoms = [str(atom) for atom in self.function_symbols(shown=True)]
        if ordered:
            predicate_atoms.sort()
            function_atoms.sort()
        predicate_str = " ".join(predicate_atoms)
        function_str = " ".join(function_atoms)
        if not predicate_str:
            return function_str
        if not function_str:
            return predicate_str
        return f"{predicate_str}\n{function_str}"

    def __repr__(self) -> str:
        """Return the developer-facing string representation of this Model."""
        return self.to_str(ordered=True)
