"""
Constraints over integer variables with clingcon.

Clingcon extends clingo with theory atoms like ``&sum { x; y } <= 10``. Funasp
passes them on to clingcon if its Python package is installed. The package is
optional, and it is only used for programs with such atoms.
"""

from importlib import import_module
from typing import Iterable

from clingo_funasp import ast
from clingo_funasp.control import Control as ClingoControl
from clingo_funasp.theory import Theory

from funasp.ast import Statement
from funasp.ast._rewritings.theory_atoms import (
    CLINGCON_ATOMS,
    TheoryAtom,
    theory_atom_signatures,
    theory_atoms,
)
from funasp.ast._rewritings.types import SymbolSignature
from funasp.core import Library
from funasp.util.ast import RewritingException, SemanticError


def create_clingcon(library: Library) -> Theory | None:
    """Create a clingcon theory, or return None if clingcon is not installed."""
    try:
        clingcon = import_module("clingcon")
    except ImportError:
        return None
    return Theory(library.library, clingcon.create_theory())


def clingcon_definition(library: Library) -> list[ast.statements.StatementTheory]:
    """
    Return the definition of the theory atoms of clingcon.

    Clingcon adds it to a control when it is registered. It is also needed to
    rewrite statements before they are added to the control.
    """
    theory = create_clingcon(library)
    assert theory is not None
    control = ClingoControl(
        library.library, ["--mode=parse"], logger=library.clingo_logger
    )
    theory.register(control)
    control.main()
    statements: list[ast.statements.Statement] = []
    ast.parse_string(
        library.library, control.buffer, statements.append, logger=library.clingo_logger
    )
    return [s for s in statements if isinstance(s, ast.statements.StatementTheory)]


def uses_clingcon(
    statements: Iterable[Statement],
    theories: Iterable[ast.statements.StatementTheory],
    is_installed: bool,
) -> bool:
    """
    Return whether statements have theory atoms of clingcon.

    Atoms that the program defines itself with ``#theory`` do not count. If
    clingcon is needed but not installed, an exception is raised.
    """
    defined = {
        SymbolSignature(atom.name, atom.arity)
        for theory in theories
        for atom in theory.atoms
    }
    atoms: list[TheoryAtom] = []
    for statement in statements:
        for atom in theory_atoms(statement.original):
            signatures = theory_atom_signatures(atom)
            if (
                len(signatures) > 1
                and signatures[0]._replace(arity=0) in CLINGCON_ATOMS
                and not defined.issuperset(signatures)
            ):
                message = f"the name of a constraint cannot have a pool: '&{atom.name}'"
                raise RewritingException([SemanticError(atom.location, message)])
            if signatures[0] in CLINGCON_ATOMS - defined:
                atoms.append(atom)
    if atoms and not is_installed:
        raise RewritingException(
            [
                SemanticError(
                    atom.location,
                    f"'&{atom.name}' is a constraint of clingcon, "
                    "but the Python package clingcon is not installed",
                )
                for atom in atoms
            ]
        )
    return bool(atoms)
