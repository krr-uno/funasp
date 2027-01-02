"""
Unnesting of intensional functions in theory atoms.

Clingo has its own representation for the terms in a theory atom such as
``&sum { start(T); dur(T) } <= end``. A term over an intensional function stands
for the value of the function there, as everywhere else in a program. Any other
term, like ``start(T)`` above if no rule assigns it, belongs to the theory. For
clingcon, it is the name of an integer variable.

The equation for the value goes to the scope of the function:

- In an element with a condition, it is added to the condition. The element is
  left out where the function is undefined, as in an aggregate.
- In an element without a condition, in the guard or in the arguments of the atom,
  like ``&p(f) { a }``, it is added to the body.
  The atom is then read like a comparison, which is false over an undefined
  function. (Such elements are not given a condition because several constraints
  of clingcon do not support conditions that depend on the solution.)
- Directives like ``&minimize`` cannot depend on a body, so the equation is
  always added to the condition, as in ``#minimize``. Functions in their guards and
  arguments are rejected.

Arithmetic in the arguments of a term, as in ``&sum { x(X+1) } <= 3``, is undefined
if ``X`` is not a number, for which clingcon reports an error. Hence, each outermost
arithmetic expression in an argument is replaced by a variable, too. The equation
``NUM = X+1`` goes to the same scope as the ones for functions. Other arithmetic
expressions, like ``x+1`` over an integer variable ``x``, are left to clingcon.
"""

from typing import Any, Iterable

from clingo_funasp import ast
from clingo_funasp.core import Logger
from clingo_funasp.symbol import SymbolType

from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.literals import UnnestFunctionsInLiteralsTransformer
from funasp.ast._rewritings.types import SymbolSignature
from funasp.util.ast import (
    FreshVariableGenerator,
    RewritingException,
    SemanticError,
    has_several_values,
    is_number,
    make_equation,
)
from funasp.util.iterables import map_none

TheoryAtom = ast.body.BodyTheoryAtom | ast.head.HeadTheoryAtom

_Comparisons = list[ast.literals.LiteralComparison]

#: The theory atoms of clingcon.
CLINGCON_ATOMS = {
    SymbolSignature(name, 0)
    for name in (
        "diff",
        "disjoint",
        "distinct",
        "dom",
        "maximize",
        "minimize",
        "nsum",
        "show",
        "sum",
    )
}

#: The prefix that hides the theory atoms of a program from clingcon.
_OWN_PREFIX = "__own_"


def theory_atom_signatures(atom: TheoryAtom) -> list[SymbolSignature]:
    """Return the names and arities of a theory atom, one for each entry of a pool."""
    name = atom.name
    assert isinstance(name, ast.terms.TermFunction)
    return [SymbolSignature(name.name, len(entry.arguments)) for entry in name.pool]


def theory_atom_signature(atom: TheoryAtom) -> SymbolSignature:
    """
    Return the name and arity of a theory atom.

    If an atom under ``not`` still has a pool like ``&p(1;2)``, this is the first entry.
    """
    return theory_atom_signatures(atom)[0]


def is_clingcon_atom(context: RewriteContext, signature: SymbolSignature) -> bool:
    """
    Return whether clingcon handles the theory atoms with the given signature.

    A program may define ``&sum`` itself and use other atoms of clingcon.
    """
    return (
        context.theory is not None
        and signature in CLINGCON_ATOMS
        and signature not in context.theory_atoms
    )


def theory_term_signature(term: Any) -> SymbolSignature | None:
    """Return the name and arity of a theory term, or None if it is not a function."""
    if isinstance(term, ast.theory.TheoryTermFunction):
        return SymbolSignature(term.name, len(term.arguments))
    if (
        isinstance(term, ast.theory.TheoryTermSymbolic)
        and term.symbol.type == SymbolType.Function
    ):
        return SymbolSignature(term.symbol.name, len(term.symbol.arguments))
    return None


def _is_shown_signature(term: Any) -> bool:
    """Return whether a theory term has the form ``name/arity``."""
    return (
        isinstance(term, ast.theory.TheoryTermUnparsed)
        and len(term.elements) == 2
        and isinstance(term.elements[0].term, ast.theory.TheoryTermSymbolic)
        and not term.elements[0].operators
        and list(term.elements[1].operators) == ["/"]
    )


def has_own_scope(
    context: RewriteContext,
    element: ast.theory.TheoryAtomElement,
    signature: SymbolSignature,
) -> bool:
    """Return whether the functions in an element are evaluated in its condition."""
    return bool(element.condition) or signature in context.theory_directives


class TheoryAtomUnnester:
    """Replace the intensional functions in theory atoms by variables."""

    def __init__(
        self, context: RewriteContext, variable_generator: FreshVariableGenerator
    ) -> None:
        """Initialize the unnester with the generator for the fresh variables."""
        self.context = context
        self.library = context.lib.library
        self.var_gen = variable_generator

    def _transformer(self) -> UnnestFunctionsInLiteralsTransformer:
        """Return a transformer that collects the equations of one scope."""
        return UnnestFunctionsInLiteralsTransformer(
            self.library, self.context.intensional_functions, self.var_gen
        )

    def _is_intensional(self, term: Any) -> bool:
        """Return whether a theory term is an intensional function term."""
        return theory_term_signature(term) in self.context.intensional_functions

    def _to_term(self, theory_term: Any) -> ast.terms.Term:
        """
        Convert a theory term into the clingo term with the same text.

        Theory terms are sequences of terms and operators. Parsing the text
        applies the precedence of the operators in clingo.
        """
        location = theory_term.location

        def relocate(node: Any) -> Any:
            """Replace the locations, which refer to the parsed text."""
            new = node.transform(self.library, relocate) or node
            if hasattr(new, "location"):
                return new.update(self.library, location=location)
            return new

        try:
            term = ast.parse_term(
                self.library, str(theory_term), Logger(lambda _: None)
            )
        except RuntimeError:
            message = f"invalid arguments in a constraint: '{theory_term}'"
            raise RewritingException([SemanticError(location, message)]) from None
        result = relocate(term)
        assert isinstance(result, ast.terms.Term)
        return result

    def _evaluate_arithmetic(
        self, node: Any, transformer: UnnestFunctionsInLiteralsTransformer
    ) -> Any | None:
        """
        Replace an arithmetic expression that may be undefined by a variable.

        Returns None if the theory term is not such an expression. Intervals are left
        to clingcon, which rejects them.
        """
        term = self._to_term(node)
        if (
            not isinstance(
                term, ast.terms.TermBinaryOperation | ast.terms.TermUnaryOperation
            )
            or is_number(term)
            # An interval in the argument of a function goes to its equation.
            or has_several_values(self._transformer().unnest(term, outer=False) or term)
        ):
            return None
        term = transformer.unnest(term, outer=False) or term
        variable = self.var_gen.fresh_variable(self.library, node.location, "NUM")
        transformer.unnested_functions.append(
            make_equation(self.library, node.location, variable, term)
        )
        return ast.theory.TheoryTermVariable(
            self.library, node.location, variable.name, False
        )

    def _unnest_term(
        self,
        node: Any,
        transformer: UnnestFunctionsInLiteralsTransformer,
        is_clingcon: bool,
        is_argument: bool = False,
    ) -> Any | None:
        """
        Replace the functions in a theory term or guard by variables.

        In constraints of clingcon, this includes the arithmetic in arguments.
        """
        if self._is_intensional(node):
            variable = transformer.unnest(self._to_term(node), outer=False)
            assert isinstance(variable, ast.terms.TermVariable)
            return ast.theory.TheoryTermVariable(
                self.library, node.location, variable.name, False
            )
        if isinstance(
            node, ast.theory.TheoryTermSymbolic | ast.theory.TheoryTermVariable
        ):
            return None
        if (
            is_clingcon
            and is_argument
            and isinstance(node, ast.theory.TheoryTermUnparsed)
        ):
            variable = self._evaluate_arithmetic(node, transformer)
            if variable is not None:
                return variable
        is_argument = is_argument or isinstance(
            node, ast.theory.TheoryTermFunction | ast.theory.TheoryTermTuple
        )
        return node.transform(
            self.library, self._unnest_term, transformer, is_clingcon, is_argument
        )

    def _unnest_element(
        self,
        element: ast.theory.TheoryAtomElement,
        signature: SymbolSignature,
        outer: UnnestFunctionsInLiteralsTransformer,
    ) -> ast.theory.TheoryAtomElement | None:
        """Rewrite an element, leaving equations for the body in ``outer``."""
        in_condition = has_own_scope(self.context, element, signature)
        is_clingcon = is_clingcon_atom(self.context, signature)
        transformer = self._transformer() if in_condition else outer
        terms = map_none(
            lambda term: (
                None
                if is_clingcon
                and signature == ("show", 0)
                and _is_shown_signature(term)
                else self._unnest_term(term, transformer, is_clingcon)
            ),
            element.tuple,
        )
        condition = map_none(transformer.unnest_positive, element.condition)
        update: dict[str, Any] = {}
        if terms is not None:
            update["tuple"] = terms
        if in_condition and (equations := transformer.pop_all_unnested_functions()):
            condition = [
                *(condition or element.condition),
                *(
                    equation.update(self.library, sign=ast.literals.Sign.NoSign)
                    for equation in equations
                ),
            ]
        if condition is not None:
            update["condition"] = condition
        return element.update(self.library, **update) if update else None

    def unnest[A: (ast.body.BodyTheoryAtom, ast.head.HeadTheoryAtom)](
        self, atom: A
    ) -> tuple[A | None, _Comparisons]:
        """
        Return the rewritten atom and the equations to add to the body.

        The atom is None if nothing has been replaced.
        """
        signature = theory_atom_signature(atom)
        outer = self._transformer()
        update: dict[str, Any] = {}
        elements = map_none(
            lambda element: self._unnest_element(element, signature, outer),
            atom.elements,
        )
        if elements is not None:
            update["elements"] = elements
        if atom.right is not None:
            right = self._unnest_term(
                atom.right, outer, is_clingcon_atom(self.context, signature)
            )
            if right is not None:
                update["right"] = right
        # The name of the atom itself is not a function.
        name = outer.unnest(atom.name, outer=True)
        if name is not None:
            update["name"] = name
        equations = outer.pop_all_unnested_functions()
        if equations and signature in self.context.theory_directives:
            raise RewritingException(
                [
                    SemanticError(
                        equation.location,
                        "intensional functions are not allowed in the guard or the "
                        f"arguments of a theory directive: '{equation.left}'",
                    )
                    for equation in equations
                ]
            )
        return atom.update(self.library, **update) if update else None, equations

    def unnest_conditions(
        self, atom: ast.body.BodyTheoryAtom
    ) -> ast.body.BodyTheoryAtom | None:
        """
        Rewrite only the elements whose functions are evaluated in their conditions.

        The other functions of a negated atom like ``not &sum{x} <= f`` are left in place.
        """
        signature = theory_atom_signature(atom)
        elements = map_none(
            lambda element: (
                self._unnest_element(element, signature, self._transformer())
                if has_own_scope(self.context, element, signature)
                else None
            ),
            atom.elements,
        )
        return (
            None if elements is None else atom.update(self.library, elements=elements)
        )

    def extract_several_values(
        self, atom: ast.body.BodyTheoryAtom
    ) -> tuple[ast.body.BodyTheoryAtom, _Comparisons]:
        """
        Replace functions with intervals, like ``f(1..2)``, by variables.

        This returns the atom with an equation like ``f(1..2) = VAL`` for each of them.
        Functions that are evaluated in the condition of an element are left alone.
        """
        equations: _Comparisons = []

        def extract(node: Any) -> Any:
            if isinstance(node, ast.terms.TermFunction) or (
                isinstance(node, ast.theory.TheoryAtomElement) and node.condition
            ):
                return None
            if not self._is_intensional(node):
                if isinstance(
                    node, ast.theory.TheoryTermSymbolic | ast.theory.TheoryTermVariable
                ):
                    return None
                return node.transform(self.library, extract)
            term = self._to_term(node)
            if not has_several_values(term):
                return None
            variable = self.var_gen.fresh_variable(self.library, node.location, "VAL")
            equations.append(make_equation(self.library, node.location, term, variable))
            return ast.theory.TheoryTermVariable(
                self.library, node.location, variable.name, False
            )

        return extract(atom) or atom, equations

    def body_equations(self, atom: TheoryAtom) -> _Comparisons:
        """Return the equations that rewriting the atom adds to the body."""
        node: Any = atom
        return self.unnest(node)[1]


def theory_atoms(statement: ast.statements.Statement) -> Iterable[TheoryAtom]:
    """Return the theory atoms in the head and body of a statement."""
    literals: list[Any] = [
        getattr(statement, "head", None),
        *getattr(statement, "body", ()),
    ]
    return [literal for literal in literals if isinstance(literal, TheoryAtom)]


def _rename_own_atoms(
    context: RewriteContext, statement: ast.statements.Statement, *, restore: bool
) -> ast.statements.Statement:
    """
    Hide the theory atoms that the program defines itself from clingcon.

    Clingcon recognizes its atoms by their names, so that ``&sum`` becomes ``&__own_sum``.
    With ``restore``, they get their names back.
    """
    library = context.lib.library

    def rename(node: Any) -> Any:
        if not isinstance(node, TheoryAtom):
            return None
        name = node.name
        assert isinstance(name, ast.terms.TermFunction)
        own = name.name.removeprefix(_OWN_PREFIX) if restore else name.name
        signature = theory_atom_signature(node)._replace(name=own)
        if signature not in CLINGCON_ATOMS & context.theory_atoms:
            return None
        new = own if restore else f"{_OWN_PREFIX}{own}"
        return node.update(library, name=name.update(library, name=new))

    return statement.transform(library, rename) or statement


def rewrite_theory_atoms(
    context: RewriteContext, statement: ast.statements.Statement
) -> list[ast.statements.Statement]:
    """Let the theory solver of the context, if any, rewrite a statement."""
    if context.theory is None:
        return [statement]
    has_own = bool(CLINGCON_ATOMS & context.theory_atoms)
    if has_own:
        statement = _rename_own_atoms(context, statement, restore=False)
    result: list[ast.statements.Statement] = []
    try:
        context.theory.rewrite(statement, result.append)
    except RuntimeError as e:
        message = str(e).removeprefix(f"{statement.location}: ")
        raise RewritingException([SemanticError(statement.location, message)]) from e
    if has_own:
        result = [_rename_own_atoms(context, new, restore=True) for new in result]
    return result
