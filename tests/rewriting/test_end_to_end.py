"""
End-to-end tests: parse with the new parser, rewrite with the new pipeline,
then ground and solve, asserting the expected models of the example programs
(the same expectations as ``tests/test_control.py``, without ``Control``).
"""

import unittest

from clingo_funasp import ast
from clingo_funasp.control import Control as ClingoControl
from clingo_funasp.symbol import Number, Symbol

from funasp.ast import RewriteContext, parse_string, rewrite_statements
from funasp.control import Control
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

    def test_some_with_pools_and_intervals(self):
        """Each function on the left of ``#some`` gets its own value."""

        def models(first: str, second: str) -> list[str]:
            values = [(x, y) for x in (1, 2) for y in (1, 2)]
            return [f"{first}={x} {second}={y}" for x, y in values]

        cases = {
            "f(3;4) := #some{1;2}.": models("f(3)", "f(4)"),
            "f((1;3)*2) := #some{1;2}.": models("f(2)", "f(6)"),
            "f(1..2) := #some{1..2}.": models("f(1)", "f(2)"),
            "f((3;4),5) := #some{1;2}.": models("f(3,5)", "f(4,5)"),
            "g(1) := 3. g(2) := 4. #show f\\1. f(g((1;2))) := #some{1;2}.": models(
                "f(3)", "f(4)"
            ),
            "f(1..2,0..1) := #some{a}.": ["f(1,0)=a f(1,1)=a f(2,0)=a f(2,1)=a"],
            "f(1..2) := #some{ X : p(X) }. #defined p/1.": [""],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertCountEqual(self.get_models(program), expected)

    def test_some_with_undefined_arguments(self):
        """``#some`` assigns nothing where an argument is undefined."""
        show = "#show f\\1. "
        one = ["f(2)=1", "f(2)=2"]
        cases = {
            "d(1;a). f(X+1) := #some{1;2} :- d(X).": one,
            "d(a). f(X+1) := #some{1;2} :- d(X).": [""],
            "d(1;a). f(X+1) := #some{ Y : p(X,Y) } :- d(X). p(1,1..2). p(a,3).": one,
            "d(1;a). f(g(X+1)) := #some{1;2} :- d(X).": ["f(g(2))=1", "f(g(2))=2"],
            "d(1;2). h(1) := 2. f(h(X)) := #some{1;2} :- d(X).": one,
            "d(1;2). h(1) := 1. h(2) := a. f(h(X)+1) := #some{1;2} :- d(X).": one,
            "{ h := 2 }. f(h) := #some{1;2}.": ["", *one],
            "{ h := 2 }. f(h;3) := #some{1}.": ["f(3)=1", "f(2)=1 f(3)=1"],
            "d(1;a). f(X+1) := #some{1;2} :- d(X). q :- f(2) = _. :- not q.": one,
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertCountEqual(self.get_models(show + program), expected)

    def test_nested_intervals(self):
        """A negated literal holds if an interval has no value for one of the others."""
        cases = {
            "p(1..3). f(1):=1. ok :- not p(f(1..2)..3).": ["ok"],
            "p(1..3). f(1..2):=1. ok :- not p(f(1..2)..3).": [""],
            "p(1..3). ok :- not p((1/(0..1))..3).": ["ok"],
            "p(1..3). ok :- not p((2..4)..3).": ["ok"],
            "p(1..3). ok :- not p((2..3)..3).": [""],
            "p(1..2). ok :- not p((2..3)..3).": ["ok"],
            "p(1..3). ok :- not p(((1..2)..2)..3).": [""],
            "p(1..3). ok :- not p(((1..3)..2)..3).": ["ok"],
            "p(5,1..3). ok :- not p(X,(2..3)..3).": [""],
            "p(5,2). p(6,3). ok :- not p(X,(2..3)..3).": [""],
            "p(5,2). ok :- not p(X,(2..3)..3).": ["ok"],
            "p(5,2). p(6,3). ok :- not p(_,(2..3)..3).": [""],
            "p(5,2). ok :- not p(_,(2..3)..3).": ["ok"],
            "q(2). p(1..3). ok :- q(X), not p((X..3)..3).": [""],
            "q(2). p(1..2). ok :- q(X), not p((X..3)..3).": ["ok"],
            "q(2..3). ok :- not #count{X:q(X)} = (1..2)..2.": ["ok"],
            "q(2..3). ok :- not #count{X:q(X)} = (2..2)..2.": [""],
            "q(1). p(1..3). ok(N) :- N = #count{ X : q(X), not p((X..2)..3) }.": [
                "ok(0)"
            ],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                show = "#show ok/0. #show ok/1. "
                self.assertCountEqual(self.get_models(show + program), expected)

    def test_partial_operations_in_conditional_literals(self):
        """A conditional literal requires nothing where an operation is undefined."""
        cases = {
            "q(0). p(9). ok :- p((1..2)/X) : q(X).": ["ok"],
            "q(1). p(1..2). ok :- p((1..2)/X) : q(X).": ["ok"],
            "q(1). p(1). ok :- p((1..2)/X) : q(X).": [""],
            "q(1). p(1). ok :- p(1/(0..1)) : q(1).": ["ok"],
            "q(1). p(1..2). ok :- p(2/(1..2)) : q(1).": ["ok"],
            "q(0). p(1..9). ok :- p((1..2)/0) : q(X).": ["ok"],
            "q(0). p(1..9). ok :- p((1..2)\\X+3) : q(X).": ["ok"],
            "q(1). p(1..9). ok :- p(6/((1..2)..3)) : q(X).": ["ok"],
            "q(1). p(0..9). ok :- p(6/((0..2)..3)) : q(X).": ["ok"],
            "q(1). f(1):=0. p(0..9). ok :- p((1..2)/f(X)) : q(X).": ["ok"],
            "q(1). f(1):=1. p(0..9). ok :- p((1..2)/f(X)) : q(X).": ["ok"],
            "q(1). f(1):=1. p(0..9). ok :- p(f(1..2)/X) : q(X).": ["ok"],
            "q(1). p(0..9). ok :- p((2..1)/X) : q(X).": ["ok"],
            "q(0). p(0..9). ok :- p(1..X) : q(X).": ["ok"],
            "q(0..1). p(0..9). ok :- p(1..X) : q(X).": ["ok"],
            "q(1..2). p(1..2). ok :- p(1..X) : q(X).": ["ok"],
            "q(1..2). p(1). ok :- p(1..X) : q(X).": [""],
            "q(0). p(0..9). ok :- not not p(1..X) : q(X).": ["ok"],
            "q(0). p(0..9). ok :- not p(1..X) : q(X).": ["ok"],
            "q(0). p(0..9). ok :- X < 1..X : q(X).": ["ok"],
            "p(0..9). ok :- p((2..4)..3).": ["ok"],
            "q(1). p(0..9). ok :- p((2..4)..3) : q(1).": ["ok"],
            "q(1). p(1). { p(2) }. ok :- p(1..2) : q(1).": ["", "ok"],
            "q(1). p(1). p(2) :- ok. ok :- p(1..2) : q(1).": [""],
            "q(1). p(1). p(2) :- ok. ok :- not not p(1..2) : q(1).": ["", "ok"],
            "q(a). p(0..9). ok :- p((2..1)/X) : q(X).": ["ok"],
            "q(1). p(0..9). ok :- p((1..X)/0) : q(X).": ["ok"],
            "q(0). p(9). ok :- not not p((1..2)/X) : q(X).": ["ok"],
            "q(1). p(2). ok :- not not p(f(X)+1) : q(X). f(1) := 1 :- ok.": ["ok"],
            "q(1). p(2). ok :- p(f(X)+1) : q(X). f(1) := 1 :- ok.": ["ok"],
            "q(1). p(1..2). ok :- not not p((1..2)/f(X)) : q(X). f(1) := 1 :- ok.": [
                "ok"
            ],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertCountEqual(
                    self.get_models("#show ok/0. " + program), expected
                )

    def assert_models(self, cases: dict[str, list[str]]):
        """Check the answer sets of several programs."""
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertCountEqual(self.get_models(program), expected)

    def test_predicates_named_like_functions(self):
        """The predicate of an atom like ``-f(X)`` or ``f(X)`` is not a function."""
        self.assert_models(
            {
                "f := 1. -f.": ["-f\nf=1"],
                "f := 1. -f | a.": ["-f\nf=1", "a\nf=1"],
                "f(1) := 1. -f(1..2). r(X) :- X = 1..3, not -f(X). #show r/1.": [
                    "r(3)"
                ],
                "f(1) := 2. -f(2). r :- -f(f(1)). #show r/0.": ["r"],
                "f(1) := 1. { -f(X) : X = 1..2 } = 1. #show -f/1.": ["-f(1)", "-f(2)"],
                "f(1) := 1. #external -f(1). r :- not -f(1). #show r/0.": ["r"],
                "f(1) := 1. -f(1). #project -f(1). #show r/0.": [""],
                # In a comparison, ``-f`` is arithmetic.
                "f := 1. r :- -f = -1. #show r/0.": ["r"],
                # The auxiliary atoms for the arguments of g do not depend on the function.
                "f(1). f(2) := 3. g(X) := 1 :- f(X). g(X) := 2 :- f(X).": [],
                "-f(1). f(2) := 3. g(X) := 1..2 :- -f(X).": [],
            }
        )

    def test_functions_bind_variables(self):
        """Values of functions bind variables of the generated rules."""
        facts = (
            "q(1..2). p(2). f(1) := 5. f(2) := 6. #show s/1. #show ok/0. #show g\\1. "
        )
        self.assert_models(
            {
                "f(1) := 2. h(3) := 4. g(X) := 1 :- f(X) = Y, h(X+Y) = Z. #show g\\1.": [
                    "g(1)=1"
                ],
                "f(1) := 2. h(3) := 4. g(X) := 1..2 :- f(X) = Y, h(X+Y) = Z.": [],
                "f(1) := 2. { g(X,Z) := 1 : Z = Y } :- f(X) = Y. #show g\\2.": [
                    "",
                    "g(1,2)=1",
                ],
                "g(1) := 2. p(1). { f(X) := g(Y) : p(X), Y > 0 }. #show f\\1.": [
                    "",
                    "f(1)=2",
                ],
                "p(1). f(1) := 2. g(Y) := f(Y) :- p(_), Y = _. #show g\\1.": ["g(1)=2"],
                "p(1). f(1) := 2. g(X) := 1 :- p(_), f(X) = Y, Y = _, X < Y. #show g\\1.": [
                    "g(1)=1"
                ],
                facts + "not s(f(X)) :- 0 = #count{ Y : q(Y), not p(X+Y) }.": [""],
                facts
                + "#heuristic f(X) : 0 = #count{ Y : q(Y), not p(X+1) }. [f(X),true]": [
                    ""
                ],
                facts + "s(N) :- N = #count{ f(X) : not p(X+1) }.": ["s(1)"],
                facts + "s(N) :- N = #count{ f(X) : not p(X..2) }.": ["s(1)"],
                facts + "s(N) :- N = { q(f(X)-4) : not p(X+1) }.": ["s(1)"],
                facts + "{ s(f(X)) : not p(X+1) }.": ["", "s(6)"],
                facts + "1 = #count{ f(X) : s(f(X)) : not p(X+1) }.": ["s(6)"],
                facts + "{ g(X) := f(X) : not p(X+1) }.": ["", "g(2)=6"],
                facts + "ok :- f(X) = 6 : not p(X+1).": ["ok"],
                facts + "ok :- f(X) = 5 : not p(X+1).": [""],
                # The aggregate gets a rule, which must not depend on f(X).
                "d(1..2). c(X) :- X+1 = #count{ Z : d(Z) }; f(X) = 1 : not p(X+2..3). "
                "p(1). f(5) := 1. #show c/1.": ["c(1)"],
            }
        )

    def test_functions_in_theory_elements(self):
        """Functions in the terms of theory elements bind variables of conditions."""
        self.assert_models(
            {
                "#theory t { a { + : 1, binary, left }; &s/0 : a, any }. "
                "p(2). f(1) := 5. f(2) := 6. &s { f(X)+1 : not p(X..2) }. "
                "#show ok/0.": [""],
            }
        )

    def test_empty_some(self):
        """A function assigned by an empty ``#some`` is undefined."""
        cases = {
            "f(1) := #some{}. a :- f(1) != 2. b :- not f(1) = 2.": ["b"],
            "f(1) := #some{}. a :- f(1) = f(1).": [""],
            "q(1). f(X) := #some{} :- q(X).": ["q(1)"],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertCountEqual(self.get_models(program), expected)
        with self.assertRaises(RuntimeError):
            self.get_models("f(X) := #some{}.")

    def test_external_functions(self):
        """External functions differ from intensional functions with the same name."""

        class Context:
            """Functions for the grounder."""

            def __init__(self, library: Library) -> None:
                self.library = library.library

            def f(self, value: Symbol) -> Symbol:
                """Add 100 to a number."""
                return Number(self.library, value.number + 100)

            def g(self) -> Symbol:
                """Return a constant."""
                return Number(self.library, 7)

        cases = {
            "f(1) := 2. p(@f(1)).": ["p(101) f(1)=2"],
            "f(1) := 2. p(X) :- @f(1) = X.": ["p(101) f(1)=2"],
            "f(1) := 2. a :- not @f(1) = 2.": ["a f(1)=2"],
            "f(1) := @f(1).": ["f(1)=101"],
            "g := 2. p(@g). p(g).": ["p(2) p(7) g=2"],
            # Two values for h(2).
            "f(1) := 1. q(2). p(102). h(X) := 1..2 :- p(@f(X)), q(X).": [],
            # The argument of an external function is not bound by it.
            "f(1) := 1. d(1..2). p(101,1). n := #count{ X : d(X), not p(@f(X),f(1)) }.": [
                "d(1) d(2) p(101,1) f(1)=1 n=1"
            ],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                library = Library()
                control = Control(library, ["0"])
                control.parse_string(program)
                control.ground(context=Context(library))
                models = [" ".join(str(model).split()) for model in control.solve()]
                self.assertEqual(models, expected)

    def test_some_with_unsafe_arguments(self):
        """The body has to bind the variables in the arguments of ``#some``."""
        facts = "p(1,1..2). p(2,1..2). "
        unsafe = [
            "f(X) := #some{ Y : p(X,Y) }.",
            "f(X+1) := #some{ Y : p(X,Y) }.",
            "f(g(X),3) := #some{ Y : p(X,Y) } :- #count{ X : p(X,_) } > 0.",
        ]
        for program in unsafe:
            with self.subTest(program), self.assertRaises(RuntimeError):
                self.get_models(facts + program)
        safe = [
            "f(X) := #some{ Y : p(X,Y) } :- p(X,_).",
            "f(X) := #some{ Y : p(X,Y) } :- X = 1..2.",
        ]
        for program in safe:
            with self.subTest(program):
                self.assertEqual(len(self.get_models(facts + program)), 4)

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
                ["p(3) q(1) q(2) r\nf(1)=3", "p(3) q(1) q(2) r\nf(1)=3 f(2)=3"],
            ),
            "conditional literal, doubly negated": (
                """
                q(1). q(2). p(3). f(1) := 3. { f(2) := 3 }.
                r :- not not p(f(X)) : q(X).
                """,
                ["p(3) q(1) q(2) r\nf(1)=3", "p(3) q(1) q(2) r\nf(1)=3 f(2)=3"],
            ),
            "conditional literal, assigned function": (
                "q(1). p(3). f(1) := 3 :- r. r :- p(f(X)) : q(X).",
                ["p(3) q(1) r\nf(1)=3"],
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

    def test_tuples(self):
        """Functions are evaluated inside tuples without variables.

        The parser folds such tuples into a single symbolic term.
        """
        cases = {
            "atoms": (
                "f := 1. f(1) := 5. p((f,2)). p((f,)). p(((f(1),f),a)). p(h((f,2))).",
                ["p((1,2)) p((1,)) p(((5,1),a)) p(h((1,2)))\nf(1)=5 f=1"],
            ),
            "values and arguments": (
                "f := 1. t := (f,2). g((f,2)) := 3.",
                ["f=1 g((1,2))=3 t=(1,2)"],
            ),
            "comparisons": (
                "f := 1. q :- (f,2) = (1,2). r :- (f,2) != (1,2).",
                ["q\nf=1"],
            ),
            "undefined function": (
                "{ f := 1 }. p((f,2)). q :- not p((f,2)). c := #count{ (f,2) }.",
                ["q\nc=0", "p((1,2))\nc=1 f=1"],
            ),
            "no function": ("f := 1. p((g,2)). p(()).", ["p((g,2)) p(())\nf=1"]),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(
                    [self.sort_atoms(m) for m in self.get_models(program)],
                    [self.sort_atoms(m) for m in expected],
                )

    @staticmethod
    def sort_atoms(model: str) -> list[list[str]]:
        """Sort the atoms in each line of a model."""
        return [sorted(line.split()) for line in model.split("\n")]

    def test_format_strings(self):
        """Format strings work as in clingo, and functions are evaluated in them."""
        cases = {
            "no function": ('p(f"x{1+1}y").', ['p("x2y")']),
            "variable": ('q(1). p(f"{X:>3}") :- q(X).', ['p("  1") q(1)']),
            "function": (
                'f := 1. f(1) := 2. p(f"{f}-{f(f)+1}").',
                ['p("1-3")\nf(1)=2 f=1'],
            ),
            "assigned value": ('f := 1. g := f"v{f}".', ['f=1 g="v1"']),
            "body": ('f := 1. q :- f"v{f}" = "v1".', ["q\nf=1"]),
            "undefined function": (
                '{ f := 1 }. p(f"{f}"). q :- not p(f"{f}"). '
                'r :- #count{ X : X = 1, not p(f"{f}") } = 1.',
                ["q r", 'p("1")\nf=1'],
            ),
            # The value ``a`` does not have the format of a number.
            "undefined format in a condition": (
                'q(1;a). p("1"). n := #count{ X : q(X), not p(f"{X:x}") }.',
                ['p("1") q(1) q(a)\nn=1'],
            ),
            "undefined format in a bound": (
                'q(1;a). p("1"). r(X) :- q(X), not #max{ Y : p(Y) } = f"{X:x}".',
                ['p("1") q(1) q(a) r(a)'],
            ),
            "undefined format with an interval": (
                'q(1;a). p("1",1..2). r(X) :- q(X), not p(f"{X:x}",1..2).',
                ['p("1",1) p("1",2) q(1) q(a) r(a)'],
            ),
            "conversion that is always defined": (
                'q(a). p("a"). r(X) :- q(X), not #max{ Y : p(Y) } = f"{X!s}".',
                ['p("a") q(a)'],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(program), expected)

    def test_negated_aggregates(self):
        """A negated aggregate holds if a function in its bounds is undefined."""
        cases = {
            "single": (
                "{ f := 3 }. r :- not #count{ X : X = 1..3 } = f. "
                "s :- not #count{ X : X = 1..2 } = f.",
                ["r s", "s\nf=3"],
            ),
            "double": (
                "{ f := 3 }. r :- not not #count{ X : X = 1..3 } = f.",
                ["", "r\nf=3"],
            ),
            "double, self-support": (
                "f := 1 :- not not #count{ X : X = 1 } = f.",
                ["", "f=1"],
            ),
            "set aggregate, left guard": (
                "{ f := 1 }. { a }. r :- not f { a }.",
                ["r", "a r", "r\nf=1", "a\nf=1"],
            ),
            "global variable": (
                "f(1) := 1. f(2) := 5. e(1..2,1). r(X) :- X = 1..3, "
                "not #count{ Y : e(X,Y) } = f(X). #show r/1.",
                ["r(2) r(3)"],
            ),
            "assigned variable": (
                "f(2) := 3. v(1..2). r(N) :- N = #count{ Y : v(Y) }, "
                "not #sum{ Y : v(Y) } != f(N). #show r/1.",
                ["r(2)"],
            ),
            "assignment and disjunction": (
                "f(1) := 1. v(1..2). g(X) := 1 :- v(X), not { v(3) } != f(X). "
                "a | b : v(3) :- not { v(3) } = f(1). #show a/0. #show g\\1.",
                ["a\ng(2)=1"],
            ),
            "weak constraint": (
                "{ f(1) := 0 } = 1. v(1..2). "
                ":~ v(X), not { v(3) } = f(X). [1,X] #show f\\1.",
                ["f(1)=0"],
            ),
            "negated condition": (
                "{ f := 1 }. v(1). r :- not #count{ Y : v(Y), not v(f) } = f. "
                "#show r/0. #show f\\0.",
                ["r", "r\nf=1"],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(program), expected)

    def test_unsafe_negated_aggregate(self):
        """A negated aggregate does not bind the variables of its bounds."""
        with self.assertRaises(RuntimeError):
            self.get_models("f(1) := 1. r(X) :- not #count{ Y : Y = 1 } = f(X).")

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
            "conditional literal": ("a :- q(f;2) : g(2) = 5.", ["a", ""]),
            "weak constraint": (":~ q(2). [(-f;2),7]", ["", ""]),
            "minimize": ("#minimize{ X : X = (-f;2) }.", ["", ""]),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(choice + program), expected)

    def test_pools_as_in_clingo(self):
        """Pools stand for several rules, also in negated literals and with functions."""
        facts = "d(1..2). f(1) := 1. f(5) := 5. #show a/0. #show r/1. "
        cases = {
            "negated atom": ("a :- not d(1;3).", ["a"]),
            "negated comparison": ("a :- not f(1) = (1;2).", ["a"]),
            "bound of a negated aggregate": (
                "a :- not #count{ X : d(X) } < (1;5).",
                ["a"],
            ),
            "functions in the bound of a negated aggregate": (
                "a :- not #count{ X : d(X) } < f(1;5).",
                ["a"],
            ),
            "negated literal with a variable": (
                "r(X) :- d(X), not d(1;X+1).",
                ["r(2)"],
            ),
            "undefined arithmetic": ("a :- X = b, not d(1;X+1).", ["a"]),
            "undefined function": ("r(X) :- d(X), not d(f(1;X)).", ["r(2)"]),
            "pool with an interval": (
                "a :- not d(1;1..2). r(1) :- not d(1;1..3).",
                ["r(1)"],
            ),
            "pool with an interval and a variable": (
                "r(X) :- d(X), not f((1..X;X)) = _.",
                ["r(2)"],
            ),
            "interval in the bound of a negated aggregate": (
                "a :- not #count{ X : d(X) } < (3;1..2).",
                ["a"],
            ),
            "negated condition": (
                "r(N) :- N = #sum{ X : d(X), not d(1;X+1) }.",
                ["r(2)"],
            ),
            "several arities": ("r(X) :- X = f(1;1,2).", ["r(1) r(f(1,2))"]),
            "several arities in a value": (
                "h(X) := f(X;2,3) :- d(X), X > 1. r(X) :- h(X) = _.",
                ["r(2)"],
            ),
            "nested in a function": ("r(X) :- d(X), not not f(u(1;X)) = _.", [""]),
            "disjunction": (
                "a | r(1;2). a | r(3;4) : d(1).",
                ["a", "r(1) r(2) r(3)", "r(1) r(2) r(4)"],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(facts + program), expected)

    def test_negated_intervals(self):
        """A negated literal holds if it fails for a value of an interval or if there is none."""
        facts = "p(1). q(0..2). r(3,1). f(1) := 1. #show a/0. #show a/1. "
        cases = {
            "some value": ("a :- not p(1..2).", ["a"]),
            "no value fails": ("a :- not p(1..1).", [""]),
            "empty": ("a :- not p(1..0).", ["a"]),
            "undefined bound": ("a :- not p(1..b).", ["a"]),
            "explicit condition": ("a :- #false : p(1..2).", [""]),
            "double negation": ("a(X) :- q(X), not not p(1..X).", ["a(1) a(2)"]),
            "variable": ("a(X) :- q(X), not p(1..X).", ["a(0) a(2)"]),
            "local names": ("a(Y) :- q(Y), not p(1..Y).", ["a(0) a(2)"]),
            "comparison": ("a(X) :- q(X), not X = 1..1.", ["a(0) a(2)"]),
            "comparison, several values": (
                "a(X) :- q(X), not X = 1..2.",
                ["a(0) a(1) a(2)"],
            ),
            "two intervals": ("a(X) :- q(X), not r(3..X+2,1..X).", ["a(0) a(2)"]),
            "bounded variable": ("a(X) :- q(X), X > 0, not p(X..f(1)).", ["a(2)"]),
            "nested in a function": ("a(X) :- q(X), not p(f(1..X)).", ["a(0) a(2)"]),
            "nested in arithmetic": ("a(X) :- q(X), not p(1/(X..1)).", ["a(0) a(2)"]),
            "function in a bound": ("a(X) :- q(X), not p(1..f(X)).", ["a(0) a(2)"]),
            "definedness": ("a(X) :- q(X), not f(1..X) = _.", ["a(0) a(2)"]),
            "anonymous variable": ("a(X) :- q(X), not r(_,1..X).", ["a(0) a(2)"]),
            "condition": ("a(N) :- N = #sum{ X : q(X), not p(1..X) }.", ["a(2)"]),
            "choice": ("{ a(X) : q(X), not p(1..X) } = 2.", ["a(0) a(2)"]),
            "conditional literal": ("a :- X > 0 : q(X), not p(1..X).", [""]),
            "directive": ("#show a : not p(1..0). #show b : not p(1..1).", ["a"]),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(facts + program), expected)

    def test_undefined_bounds_of_negated_aggregates(self):
        """A negated aggregate holds if one of its bounds is undefined."""
        facts = "q(0..2). f(1) := 3. f(2) := b. #show a/1. d(1). d(2). d(b). "
        aggregate = "#count{ Y : q(Y) }"
        cases = {
            "right": (f"a(X) :- d(X), not {aggregate} = X+1.", ["a(1) a(b)"]),
            "left": (f"a(X) :- d(X), not X+1 = {aggregate}.", ["a(1) a(b)"]),
            "both": (f"a(X) :- d(X), not 1/(X-1) < {aggregate} < X+9.", ["a(1) a(b)"]),
            "set aggregate": ("a(X) :- d(X), not { q(Y) } = X+1.", ["a(1) a(b)"]),
            "double negation": (f"a(X) :- d(X), not not {aggregate} = X+1.", ["a(2)"]),
            "no negation": (f"a(X) :- d(X), {aggregate} = X+1.", ["a(2)"]),
            "function": (f"a(X) :- d(X), not {aggregate} = f(X)+0.", ["a(2) a(b)"]),
            "interval": (f"a(X) :- d(X), not {aggregate} = 3..X+2.", ["a(2) a(b)"]),
            "interval in a function": (
                f"a(X) :- d(X), not {aggregate} = f(1..X).",
                ["a(2) a(b)"],
            ),
            "empty interval": (
                f"a(X) :- d(X), not {aggregate} = 3..X.",
                ["a(1) a(2) a(b)"],
            ),
            "pool with an interval": (
                f"a(X) :- d(X), not {aggregate} = (3;3..X+2).",
                ["a(2) a(b)"],
            ),
            "local variable": (
                "a(X) :- d(X), not #sum{ Y : q(Y), Y < 3 } = 3..X+2.",
                ["a(2) a(b)"],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(facts + program), expected)

    def test_variables_bound_by_aggregates(self):
        """Aggregates may bind the variables of literals with an auxiliary rule."""
        facts = "p(3). q(1..2). f(2) := 7. #show a/1. "
        count = "#count{ Y : q(Y) }"
        unknown = "X = #count{ Y : q(Y), not p(Y+1) }"
        below = "#count{ A : q(A), A < V }"
        cases = {
            "variable": (f"a(X) :- X = {count}, not p(X..3).", ["a(2)"]),
            "sum": (f"a(X) :- X+1 = {count}, not p(X..3).", ["a(1)"]),
            "sum on the right": (f"a(X) :- {count} = X+1, not p(X..3).", ["a(1)"]),
            "set aggregate": ("a(X) :- 2*X = { q(Y) }, not p(X..3).", ["a(1)"]),
            "tuple": (
                "a(X) :- (X+1,1) = #max{ (Y,1) : q(Y) }, not p(X..3).",
                ["a(1)"],
            ),
            "function": (f"a(X) :- f(X)-5 = {count}, not p(X..3).", ["a(2)"]),
            "in a condition": (
                f"a(X) :- X+1 = {count}, 1 = #count{{ Z : q(Z), not p(X..Z) }}, "
                "2 = #count{ Z : q(Z), not p(X+Z) }.",
                [""],
            ),
            "chain": (
                f"a(X) :- Z+1 = {count}, X = #sum{{ Y : q(Y), Y <= Z }}, not p(X..3).",
                ["a(1)"],
            ),
            "chain with a function in the head": (
                "a(f(Z)) :- X = #sum{ Y : q(Y), Y < Z }, not p(X..3).",
                ["a(7)"],
            ),
            "own aggregate": (f"a(X) :- {unknown}, X < 5.", ["a(1)"]),
            "two aggregates and an equation": (
                "a(X) :- V = W, W+X = f(Y), q(W), q(Z), not p(X..Z), "
                f"X = {below}, Z = {below}.",
                [""],
            ),
            "two aggregates and an equation between tuples": (
                f"a(V) :- (V,W+X) = (W,3), q(W), X = {below}, Z = {below}, "
                "not p(X+1..Z+1).",
                ["a(2)"],
            ),
            "equation with the own aggregate": (
                f"a(X) :- {unknown}, Z = X+1, Z < 5.",
                ["a(1)"],
            ),
            "aggregate over the variable of the own aggregate": (
                f"a(Z) :- {unknown}, Z+1 = #count{{ Y : q(Y), not p(Y+X) }}.",
                ["a(0)"],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(facts + program), expected)

    def test_pools_in_counted_comparisons(self):
        """A pool does not change how often a comparison counts, as in clingo."""
        facts = "q(1..2). p(1). #show n/1. "
        cases = {
            "comparison": ("n(N) :- N = { X != (3;4) : q(X) }.", ["n(2)"]),
            "without variables": ("n(N) :- N = { 3 != (1;2) }.", ["n(1)"]),
            "negated": ("n(N) :- N = { not 3 = (1;2) }.", ["n(1)"]),
            "variable in the pool": (
                "n(N) :- N = { 1 != (X;4) : X = 2..3 }.",
                ["n(2)"],
            ),
            "global variable": (
                "n(X+N) :- X = 5, q(Y), N = { 1 < (X;Y;X*Y) }.",
                ["n(6)"],
            ),
            "condition": ("n(N) :- N = { 3 = 3 : 2 != (1;3) }.", ["n(1)"]),
            "truth value": ("n(N) :- N = { #true : q(1;2) }.", ["n(1)"]),
            "negated condition": (
                "n(N) :- N = { X < 5 : q(X;X), not p(X;3) }.",
                ["n(2)"],
            ),
            "several elements": ("n(N) :- N = { 3 != (1;2); 3 != (1;2) }.", ["n(2)"]),
            "atoms": ("n(N) :- N = { q(X) : q(X), X != (3;4) }.", ["n(2)"]),
            "choice": ("{ 3 != (1;2) } = 2.", []),
            "negated aggregate": (
                "n(Z) :- q(Z), not 2 { X != (Z;4) : q(X), X != Z }.",
                ["n(1) n(2)"],
            ),
            "function": (
                "f(1) := 1. n(N) :- N = { f(X) != (3;4) : q(X) }.",
                ["n(1)"],
            ),
            "undefined function in the pool": (
                "f(1) := 1. n(N) :- N = { X != (f(X);4) : q(X) }.",
                ["n(2)"],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(facts + program), expected)

    def test_negation_below_conditional_heads(self):
        """Negated literals do not make a condition depend positively on its head."""
        facts = "d(1..2). #show r/1. #show a/0. a | r(X) : q(X). "
        cases = {
            "atom": ("q(X) :- d(X), not r(X).", ["a"]),
            "arithmetic": ("q(X) :- d(X), not r(X+1).", ["a", "r(1)", "r(2)"]),
            "function": ("f(1) := 1. q(X) :- d(X), not r(f(X)).", ["a", "r(2)"]),
            "local variable": ("q(X) :- d(X), not s(X,Y). s(X,X) :- r(X).", ["a"]),
            "conditional literal": (
                "q(X) :- d(X), #false : r(X+1).",
                ["a", "r(1)", "r(2)"],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(facts + program), expected)

    def test_variables_bound_step_by_step(self):
        """Literals that need other variables are only used if these are available."""
        facts = "d(0..2). r(9,2). e(4,0..2). #show h/1. "
        count = "#count{ Z : d(Z) }"
        unknown = "#count{ Z : d(Z), not Z = W+1 }"
        cases = {
            "product": (f"h(W) :- N = {unknown}, r(N*N,W).", ["h(2)"]),
            "interval": (f"h(W) :- N = {unknown}, r(N+5..N+6,W).", ["h(2)"]),
            "nested term": (
                f"s((9,1),2). h(W) :- N = {unknown}, s((N*N,1),W).",
                ["h(2)"],
            ),
            "two aggregates for a variable": (
                f"h(W) :- N = {count}, W = N+1, not d(N..N+1), "
                "N = #count{ Z : e(W,Z) }.",
                ["h(4)"],
            ),
            "aggregate that needs the other": (
                "h(W) :- W = 0..2, V = #count{ Z : d(Z), not W..W+1 < Z }, "
                "#count{ Z : d(Z), not not W*W < -V } = W.",
                ["h(0)"],
            ),
            "literals that are not needed": (
                f"h(W) :- d(U), N = {unknown}, r(N*N,W), W+U = 3, U < 2, "
                f"M = {count}, V = M+W.",
                ["h(2)"],
            ),
            "arithmetic in a bound": (
                f"h(W) :- W+1 = {count}, Y = #count{{ Z : d(Z), not not Z = W }}, "
                "X+1 = Y, not d(W+X+1), r(W+Y+6,W).",
                ["h(2)"],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(facts + program), expected)

    def test_aggregates_are_grounded_once(self):
        """An auxiliary atom replaces an aggregate that binds a negated literal."""
        unknown = "X = #count{ Y : q(Y), not p(f(Y)) }"
        cases = {
            "two literals": "a(X) :- X = #count{ Y : q(Y) }, not p(X..3), not p(X+5..9).",
            "aggregate first": f"a(X) :- {unknown}, not p(X..3).",
            "aggregate last": f"a(X) :- not p(X..3), {unknown}.",
        }
        for name, program in cases.items():
            with self.subTest(name):
                control = Control(self.library, ["0"])
                control.parse_string(
                    "p(3). p(9). q(1..2). f(1) := 9. f(2) := 4. " + program
                )
                rewritten = control.get_rewritten_program()
                self.assertEqual(rewritten.count("X = #count"), 1, rewritten)
                self.assertEqual(rewritten.count("Ff(Y,FUN)"), int("f(Y)" in program))

    def test_recursive_sums_with_auxiliary_atoms(self):
        """Recursive sums keep their answer sets if an auxiliary atom replaces them."""
        rule = "f(1) := X :- X = #sum{{ {}, Y : q(Y), f(Y) = _ }}, not p(X..1)."
        cases = {
            # The sum is 0 without f(1), but not with it.
            "negative weight": (rule.format("-1"), []),
            "value as a weight": (rule.format("f(Y)"), ["f(1)=0"]),
            "supported by itself": (
                rule.format("-1") + " { f(2) := 1 }.",
                [],
            ),
            "not recursive": (
                "g := X :- X = #sum{ -1,Y : q(Y), f(Y) = _ }, not p(X..1). "
                "{ f(2) := 1 }.",
                ["g=0", "f(2)=1 g=-1"],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                facts = "p(3). q(1..2). #show f\\1. #show g\\0. "
                models = self.get_models(facts + program)
                self.assertCountEqual(models, expected)

    def test_negated_literals_do_not_copy_rules(self):
        """The number of rules is linear in the number of negated intervals and pools."""
        for literal in (
            "not p({0}..{0}+1)",
            "not p({0};{0}+1)",
            "not #count{{ X : p(X) }} = ({0};{0}+1)",
        ):
            for rule in ("a :- {}.", "a :- #count{{ X : p(X), {} }} > 0."):
                if "#count" in literal and "#count" in rule:
                    continue
                with self.subTest(literal=literal, rule=rule):
                    control = Control(Library(), ["0"])
                    body = ", ".join(literal.format(i) for i in range(20))
                    control.parse_string("p(1). " + rule.format(body))
                    rules = control.get_rewritten_program().splitlines()
                    self.assertEqual(sum(r.startswith("a :-") for r in rules), 1)
                    self.assertEqual(sum(r.startswith("AUX") for r in rules), 20)

    def test_undefined_constant_function_in_value(self):
        """A rule does not define a function if its value is an undefined function."""
        for value in ("g", "k(1)", "(g,1)"):
            with self.subTest(value):
                models = self.get_models(
                    "{ b }. f(X) := #some{ 1 } :- X = 1, b. f(X) := %s :- X = 1. "
                    "{ g := 1; k(1) := 1 } :- c. { c } :- #false. "
                    "a :- f(1) = _. #show a/0." % value
                )
                self.assertCountEqual(models, ["", "a"])

    def test_equations_with_anonymous_variables(self):
        """An equation with an anonymous variable does not split the other variable."""
        facts = "d(1..2). e(1,1). e(2,2). #show a/1. #show a/2. "
        cases = {
            "body": ("a(Y,Z) :- d(X), X = _, e(X,Y), e(X,Z).", "a(1,1) a(2,2)"),
            "head": ("a(X,X) :- d(X), X = _.", "a(1,1) a(2,2)"),
            "two equations": ("a(X) :- d(X), X = _, W = X, e(W,X).", "a(1) a(2)"),
            "function": (
                "f(X) := X :- d(X). a(f(X),f(X)) :- d(X), X = _.",
                "a(1,1) a(2,2)",
            ),
            "aggregate": (
                "a(N) :- N = #count{ X,Y : d(X), X = _, e(X,Y), e(X,X) }.",
                "a(2)",
            ),
            "choice": ("{ a(X,X) : d(X), X = _ } = 2.", "a(1,1) a(2,2)"),
            "separate variables": (
                "a(X) :- e(X,_), e(_,X), d(_).",
                "a(1) a(2)",
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertEqual(self.get_models(facts + program), [expected])

    def test_directives_with_functions(self):
        """Functions are evaluated in directives as in rules."""
        cases = {
            "show term": ("{ f := 1 }. #show p(f). #show.", ["", "p(1)"]),
            "show body": (
                "p(1). f := 1. #show a : p(f). #show b : p(f+1). #show.",
                ["a"],
            ),
            "show body, undefined": (
                "{ f := 1 }. #show a : f > 0. #show b : not f > 0. #show.",
                ["a", "b"],
            ),
            "show body, negation": (
                "p(1). { f := 1 }. #show a : not not p(f). #show b : not p(f). #show.",
                ["a", "b"],
            ),
            "external": (
                "f := 1. #external a(f) : f > 0. [true] #external a(2) : f > 1. [true]"
                "b(X) :- a(X). #show b/1.",
                ["b(1)"],
            ),
            "external type": (
                "f := true. #external a. [f] b :- a. #show b/0.",
                ["b"],
            ),
            "edge": (
                "f := 1. { a; b }. #edge (f,2) : a. #edge (2,f) : b. #show a/0. #show b/0.",
                ["", "a", "b"],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                self.assertCountEqual(self.get_models(program), expected)

    def test_disjunctions_with_conditions(self):
        """Negated literals do not depend positively on a conditional literal in a head."""
        facts = "q(1..2). a(X) : r(X) | b(X) :- q(X). "
        cases = {
            "r(X) :- 1 = X, not a(X).": ["b(1) r(1)"],
            "r(X) :- q(X+1), not a(X).": ["b(1) r(0) r(1)"],
            "r(X) :- (X,2) = (1,2), not a(X).": ["b(1) r(1)"],
            "r(X) :- X+1 = #count{ Y : q(Y) }, not a(X).": ["b(1) r(1)"],
            "r(1) :- not a(1;1).": ["b(1) r(1)"],
            "r(1) :- not -a(1,_).": ["a(1) r(1)", "b(1) r(1)"],
            "r(1) :- not a(h(_)).": ["a(1) r(1)", "b(1) r(1)"],
        }
        for rule, expected in cases.items():
            with self.subTest(rule):
                program = f"{facts} {rule} #show a/1. #show b(1) : b(1). #show r/1."
                models = self.get_models(program)
                self.assertCountEqual(
                    [" ".join(sorted(model.split())) for model in models], expected
                )

    def test_functions_in_heads_bind_variables(self):
        """Functions in bounds, tuples and values bind variables of assigned functions."""
        cases = {
            "bound": ("g(1) := 1. { f(X) := 1 } = g(X).", ["f(1)=1"]),
            "undefined bound": (
                "{ g(1) := 1 }. g(X) >= { f(X) := Y : Y = 1..2 }.",
                ["", "", "f(1)=1", "f(1)=2"],
            ),
            "undefined arithmetic": (
                "g(1) := 1. g(2) := a. { f(X) := 1 } = g(X)+0.",
                ["f(1)=1"],
            ),
            "interval": ("g(1,2) := 1. { f(X) := 1 } = g(X,1..2).", ["f(1)=1"]),
            "tuple": (
                "g(1) := 10. #count{ g(X) : f(X) := 1 } >= 0.",
                ["", "f(1)=1"],
            ),
            "tuple with condition": (
                "g(1) := 10. q(1..2). #count{ g(X),Y : f(X,Y) := 1 : q(Y) } >= 1.",
                ["f(1,1)=1", "f(1,2)=1", "f(1,1)=1 f(1,2)=1"],
            ),
            "bound with a computed value": (
                "g(1,1) := 1. q(3). { f(X) := 1 } = g(X,N*N) :- N = #count{ Y : q(Y) }.",
                ["f(1)=1"],
            ),
            "value with a variable of the body": (
                "{ g(1) := 2 }. { h(10,4) := 9 }. { f(A) := h(A,Y*Y) } :- g(X) = Y.",
                ["", "", "", "", "f(10)=9"],
            ),
            "tuple with a variable of the body": (
                "{ g(1) := 2 }. h(10,4) := 9. "
                "#count{ h(A,Y*Y) : f(A) := 1 } >= 1 :- g(X) = Y.",
                ["", "f(10)=1"],
            ),
            "unique value": ("g(1) := 1. 1 <= { f(X) := 1..2 } <= g(X)+1.", 2),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                models = [
                    " ".join(part for part in model.split() if part[0] == "f")
                    for model in self.get_models(program)
                ]
                if isinstance(expected, int):
                    self.assertEqual(len(models), expected)
                else:
                    self.assertCountEqual(models, expected)

    def test_literals_that_bind_variables(self):
        """Literals bind the variables of auxiliary rules wherever they do in clingo."""
        cases = {
            "negated atom in a set aggregate": (
                "f(1) := 10. a(N) :- N = { not p(f(X)) : not q(X*X) }.",
                ["a(1)"],
            ),
            "doubly negated atom in a set aggregate": (
                "f(1) := 10. a(N) :- N = { not not p(f(X)) : not q(1..X) }.",
                ["a(0)"],
            ),
            "pool with a local variable": (
                "d(1;2). p(1,1). p(2,1). a(X) :- d(X), not p((X;X*X),Y).",
                ["a(2)"],
            ),
            "aggregate with two bounds": (
                "r(4,1). q(1;2). a(X,N,M) :- r(N*N,X), M = #count{ Z : q(Z) } = 2, "
                "N = #count{ Y : q(Y), not p(X+M+Y) }.",
                ["a(1,2,2)"],
            ),
            "classical negation": (
                "-r(4,1). q(1;2). a(X,N) :- -r(N*N,X), N = #count{ Y : q(Y), not p(X+Y) }.",
                ["a(1,2)"],
            ),
            "predicate with the name of a function": (
                "f(N,X) := 1 :- q(N), q(X). f(4,1). q(1;2). "
                "a(X,N) :- f(N*N,X), N = #count{ Y : q(Y), not p(X+Y) }.",
                ["a(1,2)"],
            ),
        }
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                show = " ".join(f"#show a/{arity}." for arity in (1, 2, 3))
                models = self.get_models(f"{program} {show} #defined p/1. #defined q/1.")
                self.assertEqual(models, expected)

    def test_coloring_prefix(self):
        """The coloring example solves with a custom prefix too."""
        coloring = EXAMPLES[7]
        assert coloring.files[0].name == "coloring.lp"
        program = coloring.files[0].read_text()
        models = self.get_models(program, prefix="G")
        self.assertCountEqual(models, coloring.models)
