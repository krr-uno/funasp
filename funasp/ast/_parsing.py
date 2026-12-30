from typing import Sequence

from clingo_funasp import ast
from clingo_funasp.core import Library, Location, Message, MessageCode, Position

from funasp import core
from funasp.util.ast import ParsingException, SyntacticError

from ._core import Statement


def _syntactic_errors(library: core.Library) -> list[SyntacticError]:
    """Return the errors that the parser reported, without other messages."""
    return [
        _process_error(library.library, message)
        for message in library.error_messages
        if message.code == MessageCode.Error
    ]


def _process_error(library: Library, message: Message) -> SyntacticError:
    """Convert a clingo parsing error message into a SyntacticError."""
    location = message.location
    if location is None:  # pragma: no cover
        position = Position(library, "<unknown>", 0, 0)
        location = Location(position, position)
    return SyntacticError(location, message.text)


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
    parsed: list[Statement] = []
    # The error messages are stored to restore them after parsing
    # The library is set to have no error messages during parsing
    # This avoids mixing errors from previous operations with parsing errors
    # This errors will be returned in the ParsingError if parsing fails
    saved_errors = library.error_messages
    library.error_messages = []
    try:
        ast.parse_string(
            library.library,
            code,
            lambda stmt: parsed.append(Statement(library.library, stmt)),
            logger=library.clingo_logger,
        )
    except RuntimeError as e:
        if str(e) != "parsing failed":  # pragma: no cover
            raise e
        raise ParsingException(_syntactic_errors(library))
    finally:
        library.error_messages = saved_errors
    return parsed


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
    parsed: list[Statement] = []
    # The error messages are stored to restore them after parsing
    # The library is set to have no error messages during parsing
    # This avoids mixing errors from previous operations with parsing errors
    # This errors will be returned in the ParsingError if parsing fails
    saved_errors = library.error_messages
    library.error_messages = []
    try:
        ast.parse_files(
            library.library,
            files,
            lambda stmt: parsed.append(Statement(library.library, stmt)),
            logger=library.clingo_logger,
        )
    except RuntimeError as e:
        if str(e) != "parsing failed":  # pragma: no cover
            raise e
        raise ParsingException(_syntactic_errors(library))
    finally:
        library.error_messages = saved_errors
    return parsed
