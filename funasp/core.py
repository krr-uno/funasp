"""
Core funasp utilities shared across the package.

Currently this hosts :class:`Library`, a wrapper around the clingo
``Library`` that captures and normalizes log messages (e.g. rewriting
"undefined predicate F..." into "undefined intensional function ...") and
carries the ``processing_statement`` text used in error reports.
"""

import argparse
import typing
from collections.abc import Sequence

from clingo_funasp import ast
from clingo_funasp.core import Library as ClingoLibrary
from clingo_funasp.core import Logger as ClingoLogger
from clingo_funasp.core import MessageType

_INFO_TYPES = {
    "atom-undefined": MessageType.AtomUndefined,
    "file-included": MessageType.FileIncluded,
    "global-variable": MessageType.GlobalVariable,
    "operation-undefined": MessageType.OperationUndefined,
}


class Logger(ClingoLogger):
    """
    Clingo logger that forwards messages to a callback.

    At most ``message_limit`` messages are reported. As in clingo's default
    logger, errors are always reported and, like trace and debug messages, do
    not count towards the limit.

    Clingo applies ``--log-level`` and ``--info`` only to messages of the
    control object. This logger applies them to all messages, so that they also
    select the ones reported while parsing and rewriting.
    """

    def __init__(
        self, callback: typing.Callable[[MessageType, str], None], message_limit: int
    ) -> None:
        """Initialize the logger with its callback and message limit."""
        super().__init__()
        self._callback = callback
        self._remaining = message_limit
        self._level = MessageType.Info
        self._disabled: set[MessageType] = set()

    def configure(self, options: Sequence[str]) -> None:
        """
        Apply the options ``--log-level`` and ``--info`` (``-W``).

        All other options are ignored. The options must be valid, which holds
        if clingo accepted them.
        """
        parser = argparse.ArgumentParser(add_help=False)
        parser.add_argument("--log-level", type=str.capitalize)
        parser.add_argument("-W", "--info", type=str.lower, action="append", default=[])
        args, _ = parser.parse_known_args(options)
        if args.log_level is not None:
            self._level = MessageType[args.log_level]
        for value in args.info:
            if value == "all":
                self._disabled.clear()
            elif value == "none":
                self._disabled.update(_INFO_TYPES.values())
            elif value.startswith("no-"):
                self._disabled.add(_INFO_TYPES[value[3:]])
            else:
                self._disabled.discard(_INFO_TYPES[value])

    def check(self, message_type: MessageType) -> bool:
        """Decide whether to report a message (clingo never asks for errors)."""
        if message_type < self._level or message_type in self._disabled:
            return False
        if message_type < MessageType.Info:
            return True
        if self._remaining <= 0:
            return False
        self._remaining -= 1
        return True

    def log(self, message_type: MessageType, message: str) -> None:
        """Forward the message to the callback."""
        self._callback(message_type, message)


class Library:

    def __init__(
        self,
        *,
        shared: bool = True,
        slotted: bool = True,
        logger: typing.Callable[[MessageType, str], None] | None = None,
        message_limit: int = 25,
    ) -> None:
        """Initialize the clingo library wrapper and its message handling state."""
        self.error_messages: list[tuple[MessageType, str]] = []
        self.last_error_reported = 0
        self.shared = shared
        self.slotted = slotted
        self.logger = logger
        self.message_limit = message_limit
        self.library = ClingoLibrary(
            shared=shared,
            slotted=slotted,
        )
        # Clingo libraries do not report messages: pass this logger to every
        # clingo object and function that does (controls, programs, rewrite
        # contexts, applications and the parse functions).
        self.clingo_logger = Logger(self.handle_log_message, message_limit)
        self.original_statements: dict[str, list[ast.statements.Statement]] = {}
        self.ignore_info = False
        self._processing_statement: str | None = None

    def processing_statement(self, statement: str) -> None:
        """Set the currently processing statement for more informative logging."""
        self._processing_statement = statement

    def clear_processing_statement(self) -> None:
        """Clear the currently processing statement."""
        self._processing_statement = None

    # def add_original_statement(self, statement: ast.statements.Statement) -> None:
    #     file = statement.location.begin.file
    #     if file not in self.original_statements:
    #         self.original_statements[file] = []
    #     self.original_statements[file].append(statement)

    def handle_log_message(self, msg_type: MessageType, message: str) -> None:
        """Capture, normalize, and optionally forward messages emitted by clingo."""
        self.error_messages.append((msg_type, message))
        new_message = self.normalize_log_message(msg_type, message)
        if (
            new_message
            and self.logger is not None
            and (
                not self.ignore_info
                or msg_type not in {MessageType.Info, MessageType.OperationUndefined}
            )
        ):  # pragma: no cover
            self.logger(msg_type, new_message)

    def normalize_log_message(self, msg_type: MessageType, message: str) -> str | None:
        """Normalize selected clingo messages for FASP-specific reporting."""
        if "unsafe variable" in message:
            lines = message.split("\n")
            if self._processing_statement is None:  # pragma: no cover
                lines[0] = lines[0][9:-3]
                lines.pop(1)
            else:
                lines[1] = f"  {self._processing_statement}"
            message = "\n".join(lines)
        elif (
            "operation undefined" in message and self._processing_statement is not None
        ):
            lines = message.split("\n")
            lines[0] = lines[0][:-1] + " in:"
            lines.insert(1, f"  {self._processing_statement}")
            lines.insert(2, "note: the following operations are undefined:")
            message = "\n".join(lines)
        elif "undefined predicate F" in message:
            if message.startswith("<functional>:0:0-0:"):
                return None
            message = message.replace(
                "undefined predicate F", "undefined intensional function "
            )
        return message

    def __enter__(self) -> typing.Self:
        """Enter the managed context and return this library wrapper."""
        return self

    def __exit__(
        self, exc_type: typing.Any, exc_value: typing.Any, traceback: typing.Any
    ) -> None:
        """Exit the managed context; clingo's Library needs no explicit close."""
