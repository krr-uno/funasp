r"""
Declarations of integer functions with ``&int { f\1, g\2 }.``

A function assigned by rules has to be declared to occur in a constraint of clingcon,
such as ``&sum { f(X); y } <= 3``. It is an error to use other functions there, except
in arguments, like ``g`` in ``f(g(X))``, and in conditions. Other terms, like
``y`` if no rule assigns it, are integer variables of clingcon. They must not be declared.

A declared function is an intensional function even if no rule assigns it. It is undefined
then. For complete programs, an info message says so, since declaring a variable of clingcon
by mistake would silently disable the constraints over it.

The values of a declared function are integers. An assignment of another value has no
effect, like one of an undefined term. To achieve this, zero is added to the assigned
value unless it is surely an integer. Clingo ignores rules and elements of choices with
undefined arithmetic::

    f(X) := Y :- p(X,Y).

    Ff(X,Y+0) :- p(X,Y).

In a ``#some`` assignment, zero is also added to the values that are counted in the body, since
the choice would otherwise require a value if there are only others.

The declaration itself is removed. It is an ordinary theory atom if the program defines
``&int`` with ``#theory``.
"""

from typing import Any

from clingo_funasp import ast, symbol
from clingo_funasp.core import MessageCode

from funasp.ast import PARSER_PREFIX
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.theory_atoms import (
    CLINGCON_ATOMS,
    TheoryAtom,
    is_clingcon_atom,
    theory_atom_signature,
    theory_atoms,
    theory_term_signature,
)
from funasp.ast._rewritings.types import SymbolSignature
from funasp.util.ast import RewritingException, SemanticError

_DECLARATION = SymbolSignature("int", 0)

#: The theory atoms in which functions have to be integer functions. The atom ``&show``
#: is not a constraint.
_CONSTRAINTS = CLINGCON_ATOMS - {SymbolSignature("show", 0)}


def _declared_function(term: Any) -> SymbolSignature | None:
    r"""Return the function in a theory term of the form ``name\arity``, if any."""
    if (
        not isinstance(term, ast.theory.TheoryTermUnparsed)
        or len(term.elements) != 2
        or term.elements[0].operators
        or list(term.elements[1].operators) != ["\\"]
    ):
        return None
    name, arity = (element.term for element in term.elements)
    if (
        not isinstance(name, ast.theory.TheoryTermSymbolic)
        or not isinstance(arity, ast.theory.TheoryTermSymbolic)
        or name.symbol.type != symbol.SymbolType.Function
        or arity.symbol.type != symbol.SymbolType.Number
    ):
        return None
    return SymbolSignature(name.symbol.name, arity.symbol.number)


def _report_if_unassigned(
    context: RewriteContext, function: SymbolSignature, term: Any
) -> None:
    """
    Report a declared function that no rule assigns.

    If the program is not complete, a rule may still be added later. A function that is
    declared several times is reported once.
    """
    if (
        context.is_complete
        and function not in context.intensional_functions
        and function not in context.integer_functions
    ):
        context.lib.clingo_logger.log(
            MessageCode.Info,
            f"no rule assigns the integer function {function.name}\\{function.arity}, "
            "so it is undefined",
            term.location,
        )


def declare_integer_functions(
    context: RewriteContext, statement: ast.statements.Statement
) -> list[ast.statements.Statement]:
    """Add the functions of a declaration to the context and remove the statement."""
    if _DECLARATION in context.theory_atoms:
        return [statement]
    atoms = [
        atom
        for atom in theory_atoms(statement)
        if theory_atom_signature(atom) == _DECLARATION
    ]
    if not atoms:
        return [statement]
    atom = atoms[0]
    if (
        not isinstance(atom, ast.head.HeadTheoryAtom)
        or not isinstance(statement, ast.statements.StatementRule)
        or statement.body
        or atom.right is not None
        or any(element.condition for element in atom.elements)
    ):
        message = (
            "'&int' must be a fact without conditions, like '&int { f\\1, g\\2 }.'"
        )
        raise RewritingException([SemanticError(atom.location, message)])
    for element in atom.elements:
        for term in element.tuple:
            function = _declared_function(term)
            if function is None:
                message = f"expected a function like 'f\\1' in '&int' but got '{term}'"
                raise RewritingException([SemanticError(term.location, message)])
            _report_if_unassigned(context, function, term)
            context.integer_functions.add(function)
            context.intensional_functions.add(function)
    return []


def _is_integer(context: RewriteContext, term: Any) -> bool:
    """Return whether the values of a term are integers wherever it is defined."""
    if isinstance(term, ast.terms.TermSymbolic):
        return term.symbol.type == symbol.SymbolType.Number or (
            term.symbol.type == symbol.SymbolType.Function
            and term.symbol.is_positive
            and SymbolSignature(term.symbol.name, len(term.symbol.arguments))
            in context.integer_functions
        )
    if isinstance(term, ast.terms.TermFunction):
        return not term.external and all(
            SymbolSignature(term.name, len(entry.arguments))
            in context.integer_functions
            for entry in term.pool
        )
    if (
        isinstance(term, ast.terms.TermUnaryOperation)
        and term.operator_type == ast.terms.UnaryOperator.Minus
    ):
        # The term ``-a`` is defined, too.
        return _is_integer(context, term.right)
    return isinstance(
        term,
        ast.terms.TermBinaryOperation
        | ast.terms.TermUnaryOperation
        | ast.terms.TermAbsolute,
    )


def _restrict_candidates(
    context: RewriteContext, statement: ast.statements.StatementRule
) -> ast.statements.StatementRule:
    """
    Count the values that the choice of a rewritten ``#some`` assignment assigns.

    The aggregate that requires a value is the first one in the body. Its elements
    correspond to those of the choice.
    """
    library = context.lib.library
    assert isinstance(statement.head, ast.head.HeadSetAggregate)
    body = list(statement.body)
    index, count = next(
        (i, literal)
        for i, literal in enumerate(body)
        if isinstance(literal, ast.body.BodyAggregate)
    )
    elements: list[ast.body.BodyAggregateElement] = []
    for choice, element in zip(statement.head.elements, count.elements, strict=True):
        assert isinstance(choice.literal, ast.literals.LiteralSymbolic)
        assert isinstance(choice.literal.atom, ast.terms.TermFunction)
        value = choice.literal.atom.pool[0].arguments[-1]
        assert isinstance(value, ast.terms.Term)
        elements.append(element.update(library, tuple=[value]))
    body[index] = count.update(library, elements=elements)
    return statement.update(library, body=body)


def restrict_integer_functions(
    context: RewriteContext,
    statement: ast.statements.Statement,
    *,
    is_some: bool = False,
) -> ast.statements.Statement:
    """
    Ensure that a rule assigns only integers to integer functions.

    If ``is_some`` is true, the rule is a rewritten ``#some`` assignment.
    """
    if not context.integer_functions or not isinstance(
        statement, ast.statements.StatementRule
    ):
        return statement
    library = context.lib.library

    def restrict(entry: ast.terms.ArgumentTuple, name: str) -> ast.terms.ArgumentTuple:
        """Add zero to the value in the arguments of a prefixed atom."""
        *arguments, value = entry.arguments
        function = SymbolSignature(name, len(arguments))
        if function not in context.integer_functions or _is_integer(context, value):
            return entry
        assert isinstance(value, ast.terms.Term)
        zero = ast.terms.TermSymbolic(
            library, value.location, symbol.Number(library, 0)
        )
        term = ast.terms.TermBinaryOperation(
            library, value.location, value, ast.terms.BinaryOperator.Plus, zero
        )
        return entry.update(library, arguments=[*arguments, term])

    def visit(node: Any) -> Any:
        """Rewrite the assignments in the head of a rule."""
        if isinstance(node, ast.literals.LiteralSymbolic):
            atom = node.atom
            if not isinstance(atom, ast.terms.TermFunction) or not atom.name.startswith(
                PARSER_PREFIX
            ):
                return None
            name = atom.name.removeprefix(PARSER_PREFIX)
            pool = [restrict(entry, name) for entry in atom.pool]
            return node.update(library, atom=atom.update(library, pool=pool))
        if isinstance(
            node,
            ast.head.HeadSetAggregate
            | ast.head.HeadAggregate
            | ast.head.HeadSimpleLiteral
            | ast.head.HeadAggregateElement
            | ast.aggregates.SetAggregateElement,
        ):
            return node.transform(library, visit)
        return None

    head = visit(statement.head)
    if head is None:
        return statement
    statement = statement.update(library, head=head)
    return _restrict_candidates(context, statement) if is_some else statement


def _check_constraint(context: RewriteContext, atom: TheoryAtom) -> None:
    """Raise an exception if a constraint has functions that are not declared."""
    errors: list[SemanticError] = []

    def visit(node: Any) -> None:
        """Check the functions in a theory term, but not those in arguments."""
        function = theory_term_signature(node)
        if function in context.intensional_functions - context.integer_functions:
            assert function is not None
            term = f"{function.name}\\{function.arity}"
            message = (
                f"function '{term}' must be an integer function to occur in '&{atom.name}', "
                f"add '&int {{ {term} }}.'"
            )
            errors.append(SemanticError(node.location, message))
        if isinstance(
            node,
            ast.theory.TheoryTermUnparsed
            | ast.theory.UnparsedElement
            | ast.theory.TheoryRightGuard,
        ):
            node.visit(visit)

    def visit_variable(node: Any) -> None:
        """Check the right side of ``&dom``, which has to be the name of a variable."""
        function = theory_term_signature(node)
        # Clingcon fails if the value of an integer function takes the place of the name.
        if function in context.intensional_functions and (
            function not in context.integer_functions
            or function in context.constrained_functions
        ):
            assert function is not None
            message = (
                f"function '{function.name}\\{function.arity}' cannot occur on the right "
                "of '&dom', which has to be a variable of clingcon"
            )
            errors.append(SemanticError(node.location, message))
        if isinstance(
            node,
            ast.theory.TheoryTermUnparsed
            | ast.theory.UnparsedElement
            | ast.theory.TheoryRightGuard,
        ):
            node.visit(visit_variable)

    for element in atom.elements:
        for term in element.tuple:
            visit(term)
    if atom.right is not None:
        is_domain = theory_atom_signature(atom) == SymbolSignature("dom", 0)
        (visit_variable if is_domain else visit)(atom.right)
    if errors:
        raise RewritingException(errors)


def check_constraints(
    context: RewriteContext, statement: ast.statements.Statement
) -> ast.statements.Statement:
    """Check that the constraints in a statement only have integer functions."""
    for atom in theory_atoms(statement):
        signature = theory_atom_signature(atom)
        if signature in _CONSTRAINTS and is_clingcon_atom(context, signature):
            _check_constraint(context, atom)
    return statement
