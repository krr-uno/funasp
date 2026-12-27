from contextlib import redirect_stderr
import io
from os import PathLike
from pathlib import Path
import sys
import textwrap
from typing import Iterable
import unittest

from clingo_funasp.symbol import Number

from funasp.ast import RewriteContext, parse_string, rewrite_statements
from funasp.control import Control
from funasp.core import Library
from funasp.solve import Model
from funasp.util.ast import RewritingException

from tests.examples import EXAMPLES

TEST_EXAMPLES_PATH = Path(__file__).parent / "examples"


class TestControl(unittest.TestCase):

    def setUp(self):
        """Set up test fixtures for each test."""
        self.library = Library()

    def get_models(self, files: PathLike) -> Iterable[Model]:
        """Return models."""
        control = Control(self.library, ["0"])

        control.parse_files(list(map(str, files)))
        control.ground()
        for model in control.solve():
            yield model

    def assert_models(self, files: PathLike, expected_models):
        """Assert models."""
        models = [str(model) for model in self.get_models(files)]
        self.assertCountEqual(models, expected_models)

    def test_app(self):
        """Test app."""
        for i, example in enumerate(EXAMPLES):
            file_names = [f.name for f in example.files]
            with self.subTest(f"{i}: {file_names}"):
                self.assert_models(example.files, example.models)

    def test_functions_of_earlier_calls(self):
        """Functions assigned in earlier calls are known in later ones."""
        cases = {
            "atom": (["f(1) := 2.", "p(f(1))."], ["p(2)\nf(1)=2"]),
            "body": (["f := 2.", "q :- f > 1. r :- not f = 2."], ["q\nf=2"]),
            "third call": (["f := 2.", "g := f+1.", "h := f+g."], ["f=2 g=3 h=5"]),
            "two values": (["f := 1.", "f := 2."], []),
        }
        for name, (programs, expected) in cases.items():
            with self.subTest(name):
                control = Control(self.library, ["0"])
                for program in programs:
                    control.parse_string(program)
                control.ground()
                self.assertEqual([str(model) for model in control.solve()], expected)

    def test_constraints_of_earlier_calls(self):
        """The uniqueness constraint of a function is not repeated in later calls."""
        control = Control(self.library, ["0"])
        control.parse_string("f := 1.")
        control.parse_string("p(f).")
        self.assertEqual(
            control.get_rewritten_program(), "#program base.\np(FUN) :- Ff(FUN)."
        )

    def test_functions_of_failed_calls(self):
        """A call that fails does not declare its functions."""
        control = Control(self.library, ["0"])
        with self.assertRaises(RewritingException):
            control.parse_string("f := 1. p(f) ; q.")
        control.parse_string("p(f).")
        control.ground()
        self.assertEqual([str(model) for model in control.solve()], ["p(f)"])

    def test_no_rewritten_program(self):
        """The rewritten program is only available after parsing."""
        with self.assertRaisesRegex(ValueError, "No program has been parsed yet"):
            Control(self.library).get_rewritten_program()

    def test_undefined_operation_fun(self):
        """Test unsafe.

        Note: with the clingo_funasp parser the location points at the
        undefined operation in the source.
        """
        library = Library(logger=lambda _, message: print(message, file=sys.stderr))
        control = Control(library, ["0"])
        out = io.StringIO()
        with redirect_stderr(out):
            control.parse_string("""
                f := a+1.
                """)
            captured_output = out.getvalue().strip()
            self.assertEqual(
                textwrap.dedent(captured_output),
                textwrap.dedent("""\
                <string>:2:22-25: info: operation undefined in:
                  f := a+1.
                note: the following operations are undefined:
                  a+1"""),
            )
        out = io.StringIO()
        with redirect_stderr(out):
            control.ground()
            captured_output = out.getvalue().strip()
            self.assertEqual(captured_output, "")

    def get_string_models(self, programs, options=(), parts=(("base", ()),)):
        """Parse the programs one after the other; return messages and models."""
        messages = []
        library = Library(logger=lambda _, message: messages.append(message))
        control = Control(library, ["0", *options])
        for program in programs:
            control.parse_string(program)
        control.ground(parts)
        models = [str(model) for model in control.solve()]
        self.assertEqual(messages, [])
        return models

    def test_constants(self):
        """Terms over constants are evaluated with the value of the constant."""
        some = "f := #some{1..n}."
        override = ["-c", "n=2"]
        cases = {
            "range": (["#const n=3. q(1..n)."], [], ["q(1) q(2) q(3)"]),
            "range, -c": (["#const n=3. q(1..n)."], override, ["q(1) q(2)"]),
            "range, only -c": (["q(1..n)."], override, ["q(1) q(2)"]),
            "some": (["#const n=3. " + some], [], ["f=1", "f=2", "f=3"]),
            "some, -c": (["#const n=3. " + some], override, ["f=1", "f=2"]),
            "some, only -c": ([some], override, ["f=1", "f=2"]),
            "defined after use": (["q(n+1). #const n=3."], [], ["q(4)"]),
            "defined by a constant": (
                ["#const n=m+1. #const m=1. q(1..n)."],
                [],
                ["q(1) q(2)"],
            ),
            "defined in an earlier call": (
                ["#const n=3.", "q(n+1)."],
                [],
                ["q(4)"],
            ),
            "assignment and body": (
                ["#const n=3. f(n) := n+1. g :- f(3) = n+1."],
                [],
                ["g\nf(3)=4"],
            ),
            "aggregate": (
                ["#const n=3. f(X) := #sum{ Y+n : Y=1..n } :- X=n-1."],
                [],
                ["f(2)=15"],
            ),
        }
        for name, (programs, options, expected) in cases.items():
            with self.subTest(name):
                models = self.get_string_models(programs, options)
                self.assertCountEqual(models, expected)

    def test_program_parameters(self):
        """Parameters are protected, but only in their own program part."""
        library = Library()
        models = self.get_string_models(
            ["#program step(t). f(t+1) := t. #program base. r(t)."],
            parts=(("base", ()), ("step", (Number(library.library, 4),))),
        )
        self.assertEqual(models, ["r(t)\nf(5)=4"])
        context = RewriteContext(library)
        statements = parse_string(library, "#program step(t). #program base. q(t+1).")
        rewritten = rewrite_statements(context, statements)
        self.assertEqual(rewritten[-1].rewritten, [])
