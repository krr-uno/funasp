from itertools import count
from typing import (
    Any,
    Callable,
    Iterable,
    NamedTuple,
    Optional,
    Sequence,
    TypeGuard,
)

from clingo_funasp import ast
from clingo_funasp.core import Library, Location, Position
from clingo_funasp.symbol import Function, Symbol, SymbolType

AST = (
    ast.statements.Statement
    | ast.terms.Term
    | ast.literals.Literal
    | ast.terms.ArgumentTuple
    | ast.body.BodyLiteral
    | ast.body.BodyAggregateElement
    | ast.statements.Edge
    | ast.head.HeadAggregateElement
    | ast.head.HeadLiteral
    | ast.literals.LeftGuard
    | ast.statements.OptimizeElement
    | ast.statements.OptimizeTuple
    | ast.statements.ProgramPart
    | ast.terms.Projection
    | ast.literals.RightGuard
    | ast.aggregates.SetAggregateElement
    | ast.statements.TheoryAtomDefinition
    | ast.theory.TheoryAtomElement
    | ast.statements.TheoryGuardDefinition
    | ast.statements.TheoryOperatorDefinition
    | ast.theory.TheoryRightGuard
    | ast.statements.TheoryTermDefinition
    | ast.theory.TheoryTermFunction
    | ast.theory.TheoryTermSymbolic
    | ast.theory.TheoryTermTuple
    | ast.theory.TheoryTermUnparsed
    | ast.theory.TheoryTermVariable
    | ast.theory.UnparsedElement
)


FunctionLikeAST = (
    ast.terms.TermFunction | ast.terms.TermSymbolic | ast.terms.TermTuple | Symbol
)


class SyntacticError(NamedTuple):
    """
    Represents a syntactic error in the AST.

    Attributes:
        location: The location in the source code where the error occurred.
        message (str): The error message.
        information (any): Additional information about the error.
    """

    location: Location
    message: str
    information: Optional[Any] = None

    def __str__(self) -> str:  # pragma: no cover
        """Return the clingo-style string representation of this syntax error."""
        return f"{self.location}: error: syntax error, {self.message}"


class SemanticError(NamedTuple):
    """
    Represents a semantic error in the AST.

    Attributes:
        location: The location in the source code where the error occurred.
        message (str): The error message.
    """

    location: Location
    message: str

    def __str__(self) -> str:
        """Return the clingo-style string representation of this semantic error."""
        return f"{self.location}: error: {self.message}"


def create_literal(
    library: Library,
    atom: ast.terms.Term,
    sign: ast.literals.Sign = ast.literals.Sign.NoSign,
) -> ast.literals.Literal:
    """Create a symbolic literal from the given term."""
    if hasattr(atom, "location"):
        location = atom.location
    else:  # pragma: no cover
        position = Position(library, "<aux>", 0, 0)
        location = Location(position, position)
    return ast.literals.LiteralSymbolic(library, location, sign, atom)


def generated_location(library: Library) -> Location:
    """Return the location of statements that do not belong to one of the program."""
    position = Position(library, "<functional>", 0, 0)
    return Location(position, position)


def parameter_terms(
    library: Library, location: Any, parameters: Iterable[str]
) -> list[ast.terms.Term]:
    """Return the terms for the parameters of a program part."""
    return [
        ast.terms.TermSymbolic(library, location, Function(library, name))
        for name in parameters
    ]


def create_body_literal(
    library: Library,
    atom: ast.terms.Term,
    sign: ast.literals.Sign = ast.literals.Sign.NoSign,
) -> ast.body.BodySimpleLiteral:
    """
    Create a body literal from a term AST.

    Args:
        library (Library): The library to use for creating the literal.
        atom (ast.terms.Term): The term AST to create the literal from.
        sign (ast.literals.Sign): The sign of the literal.

    Returns:
        BodySimpleLiteral: The created body literal.
    """
    return ast.body.BodySimpleLiteral(library, create_literal(library, atom, sign))


def is_function(
    node: AST,
) -> TypeGuard[ast.terms.TermFunction | ast.terms.TermSymbolic]:
    """Return whether the given AST node represents a function term that is not external."""
    return (isinstance(node, ast.terms.TermFunction) and not node.external) or (
        isinstance(node, ast.terms.TermSymbolic)
        and node.symbol.type == SymbolType.Function
    )


def positive_atom(atom: ast.terms.Term) -> ast.terms.Term:
    """Return an atom without its classical negation, which is a unary minus in the AST."""
    if (
        isinstance(atom, ast.terms.TermUnaryOperation)
        and atom.operator_type == ast.terms.UnaryOperator.Minus
    ):
        return atom.right
    return atom


def is_constraint(statement: ast.statements.Statement) -> bool:
    """Return whether a statement is a constraint, possibly a weak one, and derives nothing."""
    if not isinstance(statement, ast.statements.StatementRule):
        return isinstance(statement, ast.statements.StatementWeakConstraint)
    head = statement.head
    return (
        isinstance(head, ast.head.HeadSimpleLiteral)
        and isinstance(head.literal, ast.literals.LiteralBoolean)
        and not head.literal.value
    )


def is_test_for_value(literal: ast.literals.Literal) -> bool:
    """Return whether a literal has the form ``t = _`` or ``_ = t``."""
    return (
        isinstance(literal, ast.literals.LiteralComparison)
        and len(literal.right) == 1
        and literal.right[0].relation == ast.literals.Relation.Equal
        and any(
            isinstance(term, ast.terms.TermVariable) and term.anonymous
            for term in (literal.left, literal.right[0].term)
        )
    )


def function_arguments(
    node: FunctionLikeAST,
) -> tuple[str, Sequence[ast.terms.TermOrProjection] | Sequence[Symbol]]:
    """Return the function name and positional arguments for a function-like node."""
    if isinstance(node, ast.terms.TermTuple):
        name = ""
        assert len(node.pool) == 1 and isinstance(
            node.pool[0], ast.terms.ArgumentTuple
        ), f"Terms must be unpooled {node}"
        arguments = node.pool[0].arguments
    elif isinstance(node, ast.terms.TermFunction):
        name = node.name
        assert len(node.pool) == 1, f"Terms must be unpooled {node}"
        arguments = node.pool[0].arguments
    else:
        if isinstance(node, ast.terms.TermSymbolic):
            node = node.symbol
        if node.type == SymbolType.Tuple:  # pragma: no cover
            name = ""
        else:
            assert (
                node.type == SymbolType.Function
            ), f"Expected a symbol function, got {node}: {node.type}"
            name = node.name
        arguments = node.arguments
    return name, arguments


def function_arguments_ast(
    library: Library,
    node: ast.terms.TermFunction | ast.terms.TermSymbolic,
) -> tuple[str, Sequence[ast.terms.TermOrProjection]]:
    """Return function arguments as AST terms for the given function-like node."""
    name, arguments = function_arguments(node)
    new_arguments: list[ast.terms.TermOrProjection] = []
    for a in arguments:
        if isinstance(a, Symbol):
            new_arguments.append(ast.terms.TermSymbolic(library, node.location, a))
        else:
            new_arguments.append(a)

    return name, new_arguments

    # if arguments and isinstance(arguments[0], ast.terms.Term):
    #     return name, cast(Sequence[ast.terms.Term], arguments)
    # return name, [
    #     ast.terms.TermSymbolic(library, node.location, cast(Symbol, a)) for a in arguments
    # ]


def true_over_variables(
    library: Library, literal: ast.literals.Literal
) -> ast.literals.LiteralComparison:
    """Return the literal ``(X,) = (X,)``, which is true and has the same variables."""
    names: set[str] = set()

    def visit(node: AST) -> None:
        if isinstance(node, ast.terms.TermVariable):
            names.add(node.name)
        elif not isinstance(node, ast.terms.TermSymbolic):
            node.visit(visit)

    visit(literal)
    arguments = [
        ast.terms.TermVariable(library, literal.location, name)
        for name in sorted(names - {"_"})
    ]
    entry = ast.terms.ArgumentTuple(library, arguments)
    variables = ast.terms.TermTuple(library, literal.location, [entry])
    return make_equation(library, literal.location, variables, variables)


class FreshVariableGenerator:
    """
    Class to generate fresh variables given a set of already-used names.

    Usage:
        gen = FreshVariableGenerator(used_vars)
        v1 = gen.fresh_variable(lib, loc, "X")
    """

    def __init__(self, used: set[str] | None = None):
        """Initialize the generator with the set of already-used variable names."""
        self.used: set[str] = set(used) if used else set()
        # For each name, the first number that may still be available.
        self._next: dict[str, int] = {}

    def fresh_variable(
        self, lib: Library, location: Location, name: str = "V"
    ) -> ast.terms.TermVariable:
        """Create a fresh variable name that does not clash with previously used names."""
        if name not in self.used:
            self.used.add(name)
            return ast.terms.TermVariable(lib, location, name, False)

        for i in count(self._next.get(name, 2)):
            candidate = f"{name}{i}"
            if candidate not in self.used:
                self.used.add(candidate)
                self._next[name] = i + 1
                return ast.terms.TermVariable(lib, location, candidate, False)

        assert False, "This will never happen, but makes mypy happy"  # pragma: no cover


class ParsingException(Exception):
    """
    Exception raised when parsing fails.
    """

    def __init__(self, errors: list[SyntacticError]) -> None:
        """Initialize the exception with the collected syntactic errors."""
        self.errors = errors
        messages = "\n".join(str(error) for error in errors)
        super().__init__(f"Parsing failed with {len(errors)} error(s):\n{messages}")


class RewritingException(Exception):
    """
    Exception raised when rewriting fails.
    """

    def __init__(self, errors: list[SemanticError]) -> None:
        """Initialize the exception with the collected semantic errors."""
        self.errors = errors
        messages = "\n".join(str(error) for error in errors)
        super().__init__(f"Rewriting failed with {len(errors)} error(s):\n{messages}")


# These operations are undefined for some numbers, as in ``1/0``.
_PARTIAL_OPERATORS = (
    ast.terms.BinaryOperator.Division,
    ast.terms.BinaryOperator.Modulo,
    ast.terms.BinaryOperator.Power,
)


def is_partial_operation(term: AST) -> bool:
    """Return whether a term is an operation that is undefined for some numbers."""
    return (
        isinstance(term, ast.terms.TermBinaryOperation)
        and term.operator_type in _PARTIAL_OPERATORS
    )


def is_number(term: AST) -> bool:
    """Return whether a term is a number or total arithmetic over numbers."""
    if isinstance(term, ast.terms.TermSymbolic):
        return term.symbol.type == SymbolType.Number
    if isinstance(term, ast.terms.TermUnaryOperation):
        return is_number(term.right)
    if isinstance(term, ast.terms.TermBinaryOperation):
        return (
            not is_partial_operation(term)
            and term.operator_type != ast.terms.BinaryOperator.Interval
            and is_number(term.left)
            and is_number(term.right)
        )
    return False


def contains(node: AST, predicate: Callable[[AST], bool]) -> bool:
    """Return whether the predicate holds for the node or one of its descendants."""
    found = predicate(node)

    def visit(child: AST) -> None:
        nonlocal found
        found = found or contains(child, predicate)

    if not found and not isinstance(
        node, ast.terms.TermSymbolic | ast.terms.TermVariable
    ):
        node.visit(visit)
    return found


def is_interval_or_pool(node: AST) -> bool:
    """Return whether the node itself is an interval or a pool."""
    return (
        isinstance(node, ast.terms.TermBinaryOperation)
        and node.operator_type == ast.terms.BinaryOperator.Interval
    ) or (
        isinstance(
            node, ast.terms.TermAbsolute | ast.terms.TermFunction | ast.terms.TermTuple
        )
        and len(node.pool) > 1
    )


def has_several_values(node: AST) -> bool:
    """Return whether a term contains an interval or a pool."""
    return contains(node, is_interval_or_pool)


def is_total(node: AST) -> bool:
    """
    Return whether a term has exactly one value, whatever its variables stand for.

    Arithmetic may be undefined and external functions may return any number of values.
    Intensional functions are not detected.
    """
    if isinstance(node, ast.terms.TermVariable | ast.terms.TermSymbolic):
        return True
    if not isinstance(node, ast.terms.TermFunction | ast.terms.TermTuple):
        return False
    if isinstance(node, ast.terms.TermFunction) and node.external:
        return False
    return len(node.pool) == 1 and (
        is_total(entry)
        if not isinstance(entry := node.pool[0], ast.terms.ArgumentTuple)
        else all(map(is_total, entry.arguments))
    )


def make_equation(
    library: Library,
    loc: Location,
    left: ast.terms.Term,
    right: ast.terms.Term,
    sign: ast.literals.Sign | None = None,
) -> ast.literals.LiteralComparison:
    """Build an equality comparison linking an unnested function to a fresh variable."""
    return ast.literals.LiteralComparison(
        library,
        loc,
        (
            ast.literals.Sign.Double
            if sign == ast.literals.Sign.Double
            else ast.literals.Sign.NoSign
        ),
        left,
        [ast.literals.RightGuard(library, ast.literals.Relation.Equal, right)],
    )
