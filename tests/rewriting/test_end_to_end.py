"""
End-to-end tests: parse with the new parser, rewrite with the new pipeline,
then ground and solve, asserting the expected models of the example programs
(the same expectations as ``tests/test_control.py``, without ``Control``).
"""

import unittest

from clingo_funasp import ast
from clingo_funasp.control import Control as ClingoControl

from funasp.ast import RewriteContext, parse_string, rewrite_statements
from funasp.core import Library
from funasp.solve import Model
from tests.examples import EXAMPLES


class TestEndToEnd(unittest.TestCase):
    def setUp(self):
        """Set up test fixtures for each test."""
        self.library = Library()

    def get_models(self, program: str, prefix: str = "F") -> list[str]:
        """Parse, rewrite, ground, and solve a program; return model strings."""
        context = RewriteContext(self.library, prefix)
        statements = parse_string(self.library, program)
        rewritten = rewrite_statements(context, statements)
        control = ClingoControl(self.library.library, ["0"])
        prog = ast.Program(self.library.library, self.library.clingo_logger)
        for wrapper in rewritten:
            for statement in wrapper.rewritten:
                prog.add(statement)
        control.join(prog)
        control.ground([("base", ())])
        models = []
        with control.start_solve(yield_=True) as handle:
            for model in handle:
                models.append(str(Model(model, prefix)))
        return models

    def test_examples(self):
        """All example programs yield their expected models."""
        for i, example in enumerate(EXAMPLES):
            file_names = [f.name for f in example.files]
            with self.subTest(f"{i}: {file_names}"):
                program = "\n".join(f.read_text() for f in example.files)
                models = self.get_models(program)
                self.assertCountEqual(models, example.models)

    def test_ground_arguments(self):
        """Intensional functions with ground arguments.

        The parser may fold ground terms such as ``f(a)`` into symbolic terms
        instead of function terms; both forms must be rewritten alike.
        """
        facts = "country(a) country(b) country(c) neighbor(a,b) neighbor(b,c)"
        cases = {
            "assignments and body comparisons": (
                """
                f(a) := 1. f(b) := 2.
                g := f(a) + f(b).
                ok :- f(a) = 1.
                nok :- f(b) = 1.
                h(c) := f(a).
                :- f(a) = f(b).
                """,
                ["ok\nf(a)=1 f(b)=2 g=3 h(c)=1"],
            ),
            "comparisons between ground functions": (
                """
                country(a;b;c). neighbor(a,b). neighbor(b,c).
                color(X) := #some{r;g;b} :- country(X).
                :- neighbor(C,D), color(C)=color(D).
                :- color(a) = r.
                same :- color(a) = color(c).
                """,
                [
                    f"{facts}\ncolor(a)=b color(b)=g color(c)=r",
                    f"{facts}\ncolor(a)=b color(b)=r color(c)=g",
                    f"{facts}\ncolor(a)=g color(b)=b color(c)=r",
                    f"{facts}\ncolor(a)=g color(b)=r color(c)=b",
                    f"{facts} same\ncolor(a)=b color(b)=g color(c)=b",
                    f"{facts} same\ncolor(a)=b color(b)=r color(c)=b",
                    f"{facts} same\ncolor(a)=g color(b)=b color(c)=g",
                    f"{facts} same\ncolor(a)=g color(b)=r color(c)=g",
                ],
            ),
            "choices, undefinedness and aggregates": (
                """
                { x(a) := 1..3 }.
                y(b) := x(a) + 1.
                z :- not x(a) = _.
                cnt := #count{ V : x(a) = V }.
                """,
                [
                    "cnt=1 x(a)=1 y(b)=2",
                    "cnt=1 x(a)=2 y(b)=3",
                    "cnt=1 x(a)=3 y(b)=4",
                    "z\ncnt=0",
                ],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(program), expected)

    def test_nested_function_scopes(self):
        """Functions in conditional literals and set-aggregate guards.

        Covers items A2 and A3 of the bug report of 2026-07-03. Functions in
        disjunctions (A1) are rejected.
        """
        cases = {
            "conditional literal": (
                """
                q(1). q(2). f(1) := 3. f(2) := 4. p(3). { p(4) }.
                r :- p(f(X)) : q(X).
                """,
                [
                    "p(3) q(1) q(2)\nf(1)=3 f(2)=4",
                    "p(3) p(4) q(1) q(2) r\nf(1)=3 f(2)=4",
                ],
            ),
            "conditional literal, undefined function": (
                "q(1). q(2). p(3). f(1) := 3. { f(2) := 3 }. r :- p(f(X)) : q(X).",
                ["p(3) q(1) q(2)\nf(1)=3", "p(3) q(1) q(2) r\nf(1)=3 f(2)=3"],
            ),
            "conditional literal, doubly negated": (
                """
                q(1). q(2). p(3). f(1) := 3. { f(2) := 3 }.
                r :- not not p(f(X)) : q(X).
                """,
                ["p(3) q(1) q(2)\nf(1)=3", "p(3) q(1) q(2) r\nf(1)=3 f(2)=3"],
            ),
            "conditional literal, no self-support": (
                "q(1). p(3). f(1) := 3 :- r. r :- p(f(X)) : q(X).",
                ["p(3) q(1)"],
            ),
            "defined in all cases": (
                "q(1). q(2). f(1) := 3. { f(2) := 4 }. r :- f(X) = _ : q(X).",
                ["q(1) q(2)\nf(1)=3", "q(1) q(2) r\nf(1)=3 f(2)=4"],
            ),
            "set aggregate, left guard": (
                "f(a) := 1. p(1). r :- f(a) { p(X) }.",
                ["p(1) r\nf(a)=1"],
            ),
            "set aggregate, right guard": (
                "f(a) := 0. p(1). r :- { p(X) } f(a).",
                ["p(1)\nf(a)=0"],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(program), expected)

    def test_pools_with_functions(self):
        """An undefined function in a pool does not affect the other entries."""
        choice = "{ f := 1 }. q(2). g(2) := 5. #show r/1. #show a/0. "
        cases = {
            "head": ("r(f;2).", ["r(2)", "r(1) r(2)"]),
            "body": ("a :- q(f;2).", ["a", "a"]),
            "negated body": ("a :- not q(f;3).", ["a", "a"]),
            "doubly negated body": ("a :- not not q(f;3).", ["", ""]),
            "comparison": ("r(X) :- X = (f;2).", ["r(2)", "r(1) r(2)"]),
            "nested": ("r(g(f;2)).", ["r(5)", "r(5)"]),
            "pool in a pool": (
                "r(((f;3),4;5)).",
                ["r((3,4)) r(5)", "r((1,4)) r((3,4)) r(5)"],
            ),
            "absolute value": ("r(|f;-2|).", ["r(2)", "r(1) r(2)"]),
            "aggregate element": (
                "r(X) :- X = #count{ Y : Y = (f;2) }.",
                ["r(1)", "r(2)"],
            ),
            "aggregate bound": ("a :- (f;2) < #sum{ 3 }.", ["a", "a"]),
            "head aggregate": ("2 { r(f;2) }.", ["r(1) r(2)"]),
            "condition": ("a :- q(2) : q(f;2).", ["a", "a"]),
            "conditional literal": ("a :- q(f;2) : g(2) = 5.", ["", ""]),
            "weak constraint": (":~ q(2). [(-f;2),7]", ["", ""]),
            "minimize": ("#minimize{ X : X = (-f;2) }.", ["", ""]),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(choice + program), expected)

    def test_coloring_prefix(self):
        """The coloring example solves with a custom prefix too."""
        coloring = EXAMPLES[7]
        assert coloring.files[0].name == "coloring.lp"
        program = coloring.files[0].read_text()
        models = self.get_models(program, prefix="G")
        self.assertCountEqual(models, coloring.models)
