"""
Core funasp utilities shared across the package.

Currently this hosts :class:`Library`, a wrapper around the clingo
``Library`` that captures and normalizes log messages (e.g. rewriting
"undefined predicate F..." into "undefined intensional function ...") and
carries the ``processing_statement`` text used in error reports.
"""

import re
import typing

from clingo_funasp.core import Library as ClingoLibrary
from clingo_funasp.core import Logger, Message, MessageCode, Note

#: The prefix of auxiliary predicates. Users cannot write such names, since
#: predicate names cannot start with an uppercase letter.
AUXILIARY_PREFIX = "AUX"

_PREFIXES = {
    MessageCode.Trace: "trace",
    MessageCode.Debug: "debug",
    MessageCode.Warn: "warning",
    MessageCode.Error: "error",
}


def maybe_defined_name(function: str, prefix: str) -> str:
    """
    Return the name of the auxiliary predicate for the terms of a function that may be defined.

    It is ``MDF_f`` for a function ``f`` and the prefix ``F``. It differs from the names
    of all prefixed functions, since an uppercase letter cannot start a function name.
    """
    return f"MD{prefix}_{function}"


def surely_defined_name(function: str, prefix: str) -> str:
    """
    Return the name of the auxiliary predicate for terms that are surely defined.

    It is ``SDF_f`` for a function ``f`` and the prefix ``F``.
    """
    return f"SD{prefix}_{function}"


def is_auxiliary_name(name: str, prefix: str) -> bool:
    """
    Return whether a predicate name was generated for an auxiliary predicate.

    The ``prefix`` is the one of function predicates.
    """
    if name.startswith(AUXILIARY_PREFIX):
        return name[len(AUXILIARY_PREFIX) :].isdigit()
    return name.startswith(
        (maybe_defined_name("", prefix), surely_defined_name("", prefix))
    )


def format_message(message: Message) -> str:
    """
    Format a message as clingo prints it to standard error.

    The first line has the form ``<location>: <type>: <text>`` and is followed
    by one ``<location>: note: <text>`` per note. Missing locations are omitted.
    """
    items = [(message.location, _PREFIXES.get(message.code, "info"), message.text)]
    items.extend((note.location, "note", note.text) for note in message.notes)
    return "\n".join(
        f"{prefix}: {text}" if location is None else f"{location}: {prefix}: {text}"
        for location, prefix, text in items
    )


class Library:
    """
    Wrapper around the clingo library that captures and normalizes messages.

    The callback ``logger`` receives the code and the formatted text of each
    reported message. At most ``message_limit`` info messages and warnings are
    reported (0 for no limit); errors are always reported. The options
    ``--log-level``, ``--info`` and ``--message-limit`` of a control configure
    the clingo logger of the library, which all clingo objects share.
    """

    def __init__(
        self,
        *,
        shared: bool = True,
        slotted: bool = True,
        logger: typing.Callable[[MessageCode, str], None] | None = None,
        message_limit: int = 25,
    ) -> None:
        """Initialize the clingo library wrapper and its message handling state."""
        #: The errors reported so far, without other messages.
        self.error_messages: list[Message] = []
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
        #: The prefixes of function predicates in the programs rewritten so far.
        self.function_prefixes: set[str] = set()
        self.ignore_info = False
        self._processing_statement: str | None = None
        self._auxiliary_count = 0
        self._part_names: set[tuple[str, int]] = set()

    def fresh_auxiliary_name(self) -> str:
        """
        Return a new name for an auxiliary predicate.

        Names are unique per library, so that programs parsed in several steps
        into the same control do not share auxiliary predicates.
        """
        self._auxiliary_count += 1
        return f"{AUXILIARY_PREFIX}{self._auxiliary_count}"

    def fresh_part_name(self, name: str, arity: int, part: str) -> str:
        """
        Return a new name for an auxiliary predicate that belongs to a program part.

        The given name is followed by the one of the part, unless this is ``base``. A
        number follows if a predicate with this name and ``arity`` exists.
        """
        base = name if part == "base" else f"{name}_{part}"
        name, count = base, 1
        while (name, arity) in self._part_names:
            count += 1
            name = f"{base}_{count}"
        self._part_names.add((name, arity))
        return name

    def processing_statement(self, statement: str) -> None:
        """Set the currently processing statement for more informative logging."""
        self._processing_statement = statement

    def clear_processing_statement(self) -> None:
        """Clear the currently processing statement."""
        self._processing_statement = None

    def handle_log_message(self, message: Message) -> None:
        """Capture, normalize, and optionally forward messages emitted by clingo."""
        if message.code == MessageCode.Error:
            self.error_messages.append(message)
        new_message = self.normalize_log_message(message)
        if (
            new_message
            and self.logger is not None
            and (
                not self.ignore_info
                or message.code
                not in {MessageCode.Info, MessageCode.OperationUndefined}
            )
        ):  # pragma: no cover
            self.logger(message.code, format_message(new_message))

    def normalize_log_message(self, message: Message) -> Message | None:
        """Normalize selected clingo messages for FASP-specific reporting."""
        statement = self._processing_statement
        if message.text.startswith("unsafe variables in:"):
            if statement is None:  # pragma: no cover
                return message._replace(text="unsafe variables")
            return message._replace(text=f"unsafe variables in:\n  {statement}")
        if message.text.startswith("operation undefined:") and statement is not None:
            _, _, operations = message.text.partition("\n")
            note = Note(f"the following operations are undefined:\n{operations}")
            return message._replace(
                text=f"operation undefined in:\n  {statement}",
                notes=(note, *message.notes),
            )
        if match := re.fullmatch(r"undefined predicate (\S+)/(\d+)", message.text):
            return self._normalize_undefined_predicate(message, match[1], int(match[2]))
        return message

    def _normalize_undefined_predicate(
        self, message: Message, name: str, arity: int
    ) -> Message | None:
        """
        Report undefined functions as such and drop messages about generated atoms.

        An atom ``Ff(t,v)`` has one argument more than the function ``f(t)``.
        """
        if str(message.location).startswith("<functional>") or any(
            is_auxiliary_name(name, prefix) for prefix in self.function_prefixes
        ):
            return None
        for prefix in sorted(self.function_prefixes, key=len, reverse=True):
            if name.startswith(prefix):
                function = f"{name[len(prefix) :]}\\{arity - 1}"
                return message._replace(
                    text=f"undefined intensional function {function}"
                )
        return message

    def __enter__(self) -> typing.Self:
        """Enter the managed context and return this library wrapper."""
        return self

    def __exit__(
        self, exc_type: typing.Any, exc_value: typing.Any, traceback: typing.Any
    ) -> None:
        """Exit the managed context; clingo's Library needs no explicit close."""
