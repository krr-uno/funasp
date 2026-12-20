"""Tests for the funasp Library and its clingo logger."""

import unittest

from clingo_funasp.core import MessageType
from clingo_funasp.ground import GroundResult

from funasp.control import Control
from funasp.core import Library, Logger


class TestLogger(unittest.TestCase):

    def test_message_limit(self):
        """Info messages and warnings count towards the limit, debug messages do not."""
        logger = Logger(lambda _, message: None, 2)
        logger.configure(["--log-level=debug"])
        self.assertTrue(logger.check(MessageType.Debug))
        self.assertTrue(logger.check(MessageType.Info))
        self.assertTrue(logger.check(MessageType.Warn))
        self.assertFalse(logger.check(MessageType.Info))
        self.assertFalse(logger.check(MessageType.Warn))
        self.assertTrue(logger.check(MessageType.Debug))

    def enabled(self, *options):
        """Return the types of messages reported with the given options."""
        logger = Logger(lambda _, message: None, 100)
        logger.configure(options)
        return {t for t in MessageType if logger.check(t)}

    def test_configure(self):
        """The logger applies the log options as clingo does."""
        default = {t for t in MessageType if t >= MessageType.Info}
        specific = {
            MessageType.AtomUndefined,
            MessageType.FileIncluded,
            MessageType.GlobalVariable,
            MessageType.OperationUndefined,
        }
        operation = {MessageType.OperationUndefined}
        for options, expected in [
            ([], default),
            (["0", "file.lp", "--mode=rewrite"], default),
            (["--log-level=trace"], set(MessageType)),
            (["--log-level", "WARN"], {MessageType.Warn, MessageType.Error}),
            (["--log-l=error"], {MessageType.Error}),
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
        library = Library(logger=lambda t, _: messages.append(t), message_limit=0)
        control = Control(library)
        with self.assertRaises(RuntimeError):
            control.parse_string("f := a+1. p(X) :- q.")
        self.assertEqual(messages, [MessageType.Error])

    def test_limit_shared_by_rewriting(self):
        """The limit holds for the library, not for each clingo object."""
        messages = []
        library = Library(logger=lambda t, _: messages.append(t), message_limit=1)
        for _ in range(2):
            Control(library).parse_string("f := a+1.")
        self.assertEqual(messages, [MessageType.OperationUndefined])

    def test_control_reports_via_library(self):
        """Messages emitted while grounding reach the logger of the library."""
        messages = []
        library = Library(logger=lambda _, message: messages.append(message))
        control = Control(library)
        control.parse_string("a :- b.")
        self.assertEqual(control.ground(), GroundResult.Ok)
        self.assertEqual(messages, ["<string>:1:6-7: info: undefined predicate b/0"])
