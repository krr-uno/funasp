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

    def test_program_parts(self):
        """Functions have unique values whichever program parts are grounded."""
        base = ("base", ())
        step = [("step", (Number(self.library.library, t),)) for t in (1, 2)]
        cases = {
            "ends in another part": (
                "f := 1. f := 2. #program step(t). q(t).",
                [[base]],
                [],
            ),
            "in a part before the last": (
                "#program step(t). f(t) := 1. f(t) := 2. #program check(t). q(t).",
                [[base], [step[0]]],
                [],
            ),
            "across parts": (
                "f := 1. #program step(t). f := t. #program check(t). q(t).",
                [[base], [step[0]], [step[1]]],
                [],
            ),
            "same value across parts": (
                "f := 1. #program step(t). f := t. #program check(t). q(t).",
                [[base], [step[0]]],
                ["f=1"],
            ),
            "base after another part": (
                "#program step(t). f := t. #program base. f := 2.",
                [[step[0]], [base]],
                [],
            ),
            "renamed parameter": (
                "f(0) := 0. #program step(t). f(t) := f(t-1)+1. "
                "#program step(s). g := f(s) :- s = 2.",
                [[base], [step[0]], [step[1]]],
                ["f(0)=0 f(1)=1 f(2)=2 g=2"],
            ),
            "auxiliary atom for an aggregate": (
                "#show f\\1. q(1..2). p(1). #program step(t). q(t+10). "
                "f(t) := N :- N = #count{ X : q(X) }, not p(N..N+1).",
                [[base], [step[0]], [step[1]]],
                ["f(1)=3 f(2)=4"],
            ),
        }
        for name, (program, calls, expected) in cases.items():
            with self.subTest(name):
                control = Control(self.library, ["0"])
                control.parse_string(program)
                for parts in calls:
                    control.ground(parts)
                self.assertEqual([str(model) for model in control.solve()], expected)

    def test_program_parts_rewriting(self):
        """Constraints are added to the parts that assign the function."""
        control = Control(self.library, ["0"])
        control.parse_string("f := 1. #program step(t). g(t) := 1. #program check(t).")
        self.assertEqual(
            control.get_rewritten_program(),
            textwrap.dedent("""\
                #program base.
                Ff(1).
                MDF_f.
                #program step(t).
                Fg(t,1).
                MDF_g_step(t,t).
                #program check(t).
                #program base.
                 :- MDF_f; 1 < #count { V: Ff(V) }.
                #program step(t).
                 :- MDF_g_step(X0,t); 1 < #count { V: Fg(X0,V) }."""),
        )

    def test_long_prefix(self):
        """Function names are printed without the whole prefix."""
        for prefix in ("G", "Fun", "fun_"):
            with self.subTest(prefix):
                control = Control(self.library, ["0"], prefix)
                control.parse_string("f(1) := 2. g := f(1). p(g).")
                control.ground()
                self.assertEqual(
                    [str(model) for model in control.solve()], ["p(2)\nf(1)=2 g=2"]
                )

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
        """The program has all calls, and a uniqueness constraint is not repeated."""
        control = Control(self.library, ["0"])
        control.parse_string("f := 1.")
        control.parse_string("p(f).")
        self.assertEqual(
            control.get_rewritten_program(),
            "#program base.\nFf(1).\nMDF_f.\n"
            " :- MDF_f; 1 < #count { V: Ff(V) }.\n"
            "#program base.\np(FUN) :- Ff(FUN).",
        )

    def test_function_that_does_not_depend_on_reassigned_one(self):
        """No constraint is added if the auxiliary atoms do not use the other function."""
        control = Control(self.library, ["0"])
        control.parse_string("f(1) := 1. g := 1 :- f(X) = Y.")
        control.parse_string("f(2) := 2.")
        rewritten = control.get_rewritten_program()
        self.assertIn("\nMDF_g.\n", rewritten)
        self.assertEqual(rewritten.count("V: Fg(V)"), 1)

    def test_functions_of_failed_calls(self):
        """A call that fails does not declare its functions."""
        control = Control(self.library, ["0"])
        with self.assertRaises(RewritingException):
            control.parse_string("f := 1. p(f) ; q.")
        control.parse_string("p(f).")
        control.ground()
        self.assertEqual([str(model) for model in control.solve()], ["p(f)"])

    def test_function_assigned_in_several_parts(self):
        """Values are unique if parts are grounded and solved one after the other."""
        control = Control(self.library, ["0"])
        control.parse_string(
            "{ a(1..2) }. f := 0 :- a(0). #program step(t). f := t :- a(t)."
        )
        control.ground()
        self.assertEqual(len(list(control.solve())), 4)
        expected = [4, 3]
        for step, number in enumerate(expected, start=1):
            control.ground([("step", (Number(self.library.library, step),))])
            self.assertEqual(len(list(control.solve())), number)

    def test_function_of_reassigned_function(self):
        """Values are unique if they stem from a function that is assigned again."""
        for first, second in (
            ("g(X) := f(X).", ""),
            ("g(X) := f(X). h(X) := g(X).", ""),
            ("", "g(X) := f(X)."),
            ("g(X) := f(X).", "g(X) := f(X)+1."),
        ):
            with self.subTest(first=first, second=second):
                control = Control(self.library, ["0"])
                control.parse_string(f"f(1) := 1. {first}")
                control.parse_string(f"{{ f(2) := 1..2 }}. {{ g(2) := 5 }}. {second}")
                control.ground()
                models = [
                    sorted(map(str, model.function_symbols(atoms=True)))
                    for model in control.solve()
                ]
                for model in models:
                    terms = [symbol.split("=")[0] for symbol in model]
                    self.assertEqual(len(terms), len(set(terms)))
                # The value of ``f(2)`` excludes the other one of ``g(2)``. The last
                # program assigns two values to ``g(1)``.
                self.assertEqual(len(models), 0 if first and second else 4)

    def test_names_of_auxiliary_predicates(self):
        """The names contain the function and the part, and are unique."""
        control = Control(self.library)
        control.parse_string(
            "f := 1. f(1) := 1. f_step(1,2) := 3. #program step(t). f(t) := 1."
        )
        rewritten = control.get_rewritten_program().splitlines()
        for atom in ("MDF_f.", "MDF_f(1).", "MDF_f_step(1,2).", "MDF_f_step_2(t,t)."):
            with self.subTest(atom):
                self.assertIn(atom, rewritten)
        control.parse_string("f(2) := 2.")
        self.assertIn("MDF_f_2(2).", control.get_rewritten_program().splitlines())

    def test_auxiliary_atoms_are_hidden(self):
        """Models do not contain auxiliary atoms, whatever the prefix is."""
        for prefix in ("F", "M", "MD", "MDM", "A", "MDF"):
            with self.subTest(prefix):
                control = Control(Library(), prefix=prefix)
                control.parse_string(
                    "f(1) := 1. p(1..2). q. g(X) := 2 :- p(X), q. h(X) := g(X)."
                )
                control.ground()
                self.assertEqual(
                    [str(model) for model in control.solve()],
                    ["p(1) p(2) q\nf(1)=1 g(1)=2 g(2)=2 h(1)=2 h(2)=2"],
                )

    def test_defined_in_later_steps(self):
        """Tests whether functions are defined cover values from later steps."""
        control = Control(self.library, ["0"])
        control.parse_string("""
            q(1..2). { c }. { g(X) := 1..3 } :- q(X).
            1 { f(X) := 1..2 } 1 :- q(X), c.
            f2(X) := f(X).
            p(X) :- q(X), not f(X)=_.
            p2(X) :- q(X), f2(X)=_.
            #program step(t).
            f(X) := g(X)+t :- g(X) = t.
            """)
        control.ground()
        control.ground([("step", (Number(self.library.library, 3),))])
        number = 0
        for model in control.solve():
            number += 1
            predicates = set(map(str, model.predicate_symbols(atoms=True)))
            functions = {
                str(symbol).split("=")[0]
                for symbol in model.function_symbols(atoms=True)
            }
            for x in (1, 2):
                self.assertNotEqual(f"p({x})" in predicates, f"f({x})" in functions)
        self.assertEqual(number, 52)

    def test_search_without_conflicts(self):
        """Requiring a value for many arguments does not lead to conflicts.

        With one conflict for each argument, the search for the first answer set
        takes quadratic time.
        """
        choice = "{ f(X) := A : A=1..10 }"
        for program in (
            "f(X) := #some{1..10} :- X=1..100.",
            "f(X) := #some{1..10} :- X=1..100. f(0) := 1.",
            "f(X) := #some{1..10} :- q(X,Y). q(X,1..2) :- X=1..100.",
            f"1 {choice} 1 :- X=1..100.",
            f"{choice} :- X=1..100. :- X=1..100, not f(X)=_.",
            "f(X) := #some{1..10} :- X=1..100. g(X) := f(X) :- X=1..100.",
            "f(X) := #some{1..10} :- X=1..100. g(X) := f(X). h(X) := g(X)+1.",
            "f(X) := #some{1..10} :- X=1..100. #program base. g(X,Y) := (f(X),f(Y)) :- X=Y.",
            "f(X) := #some{1..10} :- X=1..100. p(X) :- f(X)=_.",
            "f(X) := #some{1..10} :- X=1..100. p(X) :- X=1..100, not f(X)=_.",
            f"{choice} = 1 :- X=1..100. h(X) := (f(X),a). p(X) :- h(X)=_.",
            "{ b(1..100) }. f(X) := #some{1..10} :- b(X). p(X) :- f(X)=_. "
            ":- X=1..100, not p(X).",
            "{ b(1..100) }. { f(X) := 1..10 } :- b(X). h(X) := f(X)+1. "
            "p(X) :- h(X)=_. :- X=1..100, not p(X).",
            "f(X) := #some{1..10} :- X=1..100. h(X) := f(X). h(X) := k(X). k(X) := h(X).",
            "f(X) := #some{1..10} :- X=1..100. h(X) := Y :- f(X)=Y, Y>0.",
            "f(X) := #some{1..10} :- q(X). h(X) := Y :- q(X), f(X)=Y. q(1..100).",
            "{ q(1..100) }. f(X) := #some{1..10} :- q(X). f(X) := 0 :- X=1..100, not q(X).",
        ):
            with self.subTest(program):
                control = Control(self.library, ["1", "--stats"], is_complete=True)
                control.parse_string(program)
                control.ground()
                self.assertEqual(len(list(control.solve())), 1)
                solvers = control.clingo_control.stats["solving"]["solvers"]
                self.assertEqual(solvers["conflicts"].value, 0)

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

    def test_messages_with_several_prefixes(self):
        """Messages use the prefix of their control if several share a library."""
        cases = [
            # The prefixed name ``Funit`` also starts with the prefix ``Fun``.
            ("Fun", "#show unit\\1.", "undefined intensional function unit\\1"),
            # The predicate name starts with the prefix of the other control.
            ("p", "a :- person(1).", "undefined predicate person/1"),
        ]
        for other_prefix, program, expected in cases:
            with self.subTest(program):
                messages: list[str] = []
                library = Library(logger=lambda _, message: messages.append(message))
                control = Control(library)
                control.parse_string(program)
                other = Control(library, prefix=other_prefix)
                other.parse_string("f := 1.")
                other.ground()
                self.assertEqual(messages, [])
                control.ground()
                (message,) = messages
                self.assertTrue(message.endswith(f"info: {expected}"), message)

    def test_messages_of_main(self):
        """The function ``main`` uses the prefix of its control, too."""
        messages: list[str] = []
        library = Library(logger=lambda _, message: messages.append(message))
        control = Control(library)
        control.parse_string("#show unit\\1.")
        other = Control(library, prefix="Fun")
        other.parse_string("f := 1.")
        other.ground()
        control.main()
        (message,) = messages
        self.assertTrue(
            message.endswith("info: undefined intensional function unit\\1"), message
        )

    def test_predicates_with_prefix(self):
        """Predicates whose names start with the prefix are not taken for functions."""
        control = Control(Library(), ["0"], prefix="p")
        control.parse_string("p. pa. p(1). -p(2). -pa(1). f(1) := 2.")
        control.ground()
        models = [
            (
                sorted(map(str, model.predicate_symbols(atoms=True))),
                list(map(str, model.function_symbols(atoms=True))),
                str(model).count("f(1)=2"),
            )
            for model in control.solve()
        ]
        atoms = ["-p(2)", "-pa(1)", "p", "p(1)", "pa"]
        self.assertEqual(models, [(atoms, ["f(1)=2"], 1)])

    def test_atoms_and_terms_of_functions(self):
        """Functions represented by an atom and a shown term are listed once."""
        control = Control(Library(), ["0"], show_assignments=True)
        control.parse_string("#const c=1. c := 2. f(1,a) := 1. f(2,a) := 1.")
        control.ground()
        for model in control.solve():
            symbols = model.function_symbols(atoms=True, terms=True)
            self.assertCountEqual(map(str, symbols), ["c=2", "f(1,a)=1", "f(2,a)=1"])

    def test_fixed_bugs_of_clingo(self):
        """The required build of clingo-funasp has fixes for wrong answer sets."""
        cases = {
            "arithmetic under double negation": (
                "q(1). p(1). a(X) :- q(X), not not p(X*X). c :- not p(X*X) : q(X).",
                ["a(1) p(1) q(1)"],
            ),
            "positive loop through a count constraint": (
                """{a}. {d}. b :- not a. b :- c. c :- a, b.
                :- #count{ 1: a; 2: not c; 3: d; 4: not a; 5: c; 6: not b } >= 3.""",
                ["b"],
            ),
        }
        for name, (program, expected_models) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(
                    self.get_string_models([program]), expected_models
                )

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
