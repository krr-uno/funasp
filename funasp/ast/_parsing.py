from typing import Callable, Sequence

from clingo_funasp import ast
from clingo_funasp.core import Library, Location, Message, Position

from funasp import core
from funasp.util.ast import ParsingException, SyntacticError

from ._core import Statement


def _process_error(library: Library, message: Message) -> SyntacticError:
    """Convert a clingo parsing error message into a SyntacticError."""
    location = message.location
    if location is None:  # pragma: no cover
        position = Position(library, "<unknown>", 0, 0)
        location = Location(position, position)
    return SyntacticError(location, message.text)


def _parse(
    library: core.Library,
    parse: Callable[[Callable[[ast.statements.Statement], None]], None],
) -> list[Statement]:
    """
    Return the statements that a parser passes to its callback.

    If parsing fails, the errors of this call are raised as a ParsingException. Errors
    of previous operations are kept in the library.
    """
    parsed: list[Statement] = []
    saved_errors = library.error_messages
    library.error_messages = []
    try:
        parse(lambda stmt: parsed.append(Statement(library.library, stmt)))
    except RuntimeError as e:
        if str(e) != "parsing failed":  # pragma: no cover
            raise e
        raise ParsingException(
            [_process_error(library.library, m) for m in library.error_messages]
        )
    finally:
        library.error_messages = saved_errors
    return parsed


def parse_string(library: core.Library, code: str) -> list[Statement]:
    """
    Parse a string into a list of AST statements.

    Args:
        library (Library): The library to use for parsing.
        code (str): The code string to parse.

    Returns:
        list[Statement]: The list of parsed statements.

    Raises:
        Raises ParsingError if parsing fails.
    """
    return _parse(
        library,
        lambda callback: ast.parse_string(
            library.library, code, callback, logger=library.clingo_logger
        ),
    )


def parse_files(library: core.Library, files: Sequence[str]) -> list[Statement]:
    """
    Parse the given files into a list of AST statements.

    Args:
        library (Library): The library to use for parsing.
        files (Sequence[str]): The paths of the files to parse.

    Returns:
        list[Statement]: The list of parsed statements.

    Raises:
        Raises ParsingError if parsing fails.
    """
    return _parse(
        library,
        lambda callback: ast.parse_files(
            library.library, files, callback, logger=library.clingo_logger
        ),
    )
