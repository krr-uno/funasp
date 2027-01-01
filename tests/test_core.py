"""Tests for the funasp Library and its clingo logger."""

import unittest

from clingo_funasp.core import Location, Message, MessageCode, Note, Position
from clingo_funasp.ground import GroundResult

from funasp.control import Control
from funasp.core import Library, format_message


class TestLogger(unittest.TestCase):

    def test_message_limit(self):
        """Info messages and warnings count towards the limit, debug messages do not."""
        logger = Library(message_limit=2).clingo_logger
        logger.level = MessageCode.Debug
        self.assertTrue(logger.check(MessageCode.Debug))
        self.assertTrue(logger.check(MessageCode.Info))
        self.assertTrue(logger.check(MessageCode.Warn))
        self.assertFalse(logger.check(MessageCode.Info))
        self.assertFalse(logger.check(MessageCode.Warn))
        self.assertTrue(logger.check(MessageCode.Debug))

    def test_format_message(self):
        """Messages are formatted as clingo prints them, with or without locations."""
        lib = Library().library
        loc = Location(Position(lib, "<string>", 1, 2), Position(lib, "<string>", 1, 5))
        for message, expected in [
            (Message(MessageCode.Error, "a"), "error: a"),
            (Message(MessageCode.Warn, "a", loc), "<string>:1:2-5: warning: a"),
            (
                Message(
                    MessageCode.AtomUndefined, "a", loc, (Note("b"), Note("c", loc))
                ),
                "<string>:1:2-5: info: a\nnote: b\n<string>:1:2-5: note: c",
            ),
        ]:
            with self.subTest(expected=expected):
                self.assertEqual(format_message(message), expected)

    def enabled(self, *options):
        """Return the codes of messages reported with the given options."""
        library = Library(message_limit=0)
        Control(library, options)
        return {t for t in MessageCode if library.clingo_logger.check(t)}

    def test_configure(self):
        """The log options of a control configure the logger of the library."""
        default = {t for t in MessageCode if t >= MessageCode.Info}
        specific = {
            MessageCode.AtomUndefined,
            MessageCode.FileIncluded,
            MessageCode.GlobalVariable,
            MessageCode.OperationUndefined,
        }
        operation = {MessageCode.OperationUndefined}
        for options, expected in [
            ([], default),
            (["0", "--mode=rewrite"], default),
            (["--log-level=trace"], set(MessageCode)),
            (["--log-level", "WARN"], {MessageCode.Warn, MessageCode.Error}),
            (["--log-l=error"], {MessageCode.Error}),
            (["--info=none"], default - specific),
            (["-Wnone"], default - specific),
            (["--info=none", "--info=all"], default),
            (["--info=no-operation-undefined"], default - operation),
            (
                ["--info=None", "--info=operation-undefined"],
                default - specific | operation,
            ),
        ]:
            with self.subTest(options=options):
                self.assertEqual(self.enabled(*options), expected)

    def test_options_apply_to_rewriting(self):
        """The options of a control also select messages of the rewriting."""
        for options in (["--info=none"], ["--log-level=error"]):
            with self.subTest(options=options):
                messages = []
                library = Library(logger=lambda _, message: messages.append(message))
                Control(library, options).parse_string("f := a+1.")
                self.assertEqual(messages, [])

    def test_errors_ignore_limit(self):
        """Errors are reported even if the message limit is exhausted."""
        messages = []
        library = Library(logger=lambda t, _: messages.append(t), message_limit=1)
        control = Control(library)
        with self.assertRaises(RuntimeError):
            control.parse_string("f := a+1. g := a+1. p(X) :- q.")
        self.assertEqual(messages, [MessageCode.OperationUndefined, MessageCode.Error])

    def test_limit_shared_by_rewriting(self):
        """The limit holds for the library, not for each clingo object."""
        messages = []
        library = Library(logger=lambda t, _: messages.append(t), message_limit=1)
        for _ in range(2):
            Control(library).parse_string("f := a+1.")
        self.assertEqual(messages, [MessageCode.OperationUndefined])

    def test_control_reports_via_library(self):
        """Messages emitted while grounding reach the logger of the library."""
        messages = []
        library = Library(logger=lambda _, message: messages.append(message))
        control = Control(library)
        control.parse_string("a :- b.")
        self.assertEqual(control.ground(), GroundResult.Ok)
        self.assertEqual(messages, ["<string>:1:6-7: info: undefined predicate b/0"])

    def test_undefined_function(self):
        """Undefined functions are reported with their own arity."""
        messages = []
        library = Library(logger=lambda _, message: messages.append(message))
        control = Control(library)
        control.parse_string("p :- q(1). #show f\\1. #show g\\0.")
        control.ground()
        self.assertCountEqual(
            messages,
            [
                "<string>:1:6-10: info: undefined predicate q/1",
                "<string>:1:12-22: info: undefined intensional function f\\1",
                "<string>:1:23-33: info: undefined intensional function g\\0",
            ],
        )

    def test_undefined_predicate_with_prefix(self):
        """Atoms that cannot represent a function are reported as predicates."""
        messages = []
        library = Library(logger=lambda _, message: messages.append(message))
        control = Control(library, prefix="p")
        control.parse_string("a :- p, pa, p(1). #show f\\0.")
        control.ground()
        self.assertCountEqual(
            [message.partition("info: ")[2] for message in messages],
            [
                "undefined predicate p/0",
                "undefined predicate pa/0",
                "undefined predicate p/1",
                "undefined intensional function f\\0",
            ],
        )

    def test_generated_predicates(self):
        """Messages do not mention predicates that the rewriting generates."""
        cases = {
            "p :- f(1)=2. { f(1):=1 } :- #false.": [
                "<string>:1:6-12: info: undefined intensional function f\\1"
            ],
            "p :- f(1)=2. #show f\\1.": [
                "<string>:1:14-24: info: undefined intensional function f\\1"
            ],
        }
        for prefix in ("F", "G", "Fun_"):
            for program, expected in cases.items():
                with self.subTest(prefix=prefix, program=program):
                    messages = []
                    library = Library(logger=lambda _, text: messages.append(text))
                    control = Control(library, prefix=prefix)
                    control.parse_string(program)
                    control.ground()
                    self.assertEqual(messages, expected)
