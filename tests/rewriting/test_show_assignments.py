import textwrap
import unittest

from clingo_funasp.symbol import Number

from funasp.control import Control
from funasp.core import Library
from funasp.symbol import FunctionSymbol


class TestShowAssignments(unittest.TestCase):
    """Test showing functions as assignments that clingo prints as such."""

    def setUp(self):
        """Set up test fixtures for each test."""
        self.library = Library()

    def control(self, program, prefix="F"):
        """Return a control object with the given program."""
        control = Control(self.library, ["0"], prefix, show_assignments=True)
        control.parse_string(program)
        return control

    def test_rewriting(self):
        """The atoms of functions are hidden and their assignments shown."""
        control = self.control("f(X) := X :- p(X).", "G")
        self.assertEqual(
            control.get_rewritten_program(),
            textwrap.dedent("""\
                #program base.
                Gf(X,X) :- p(X).
                MDG_f(X) :- p(X).
                #show Gf/2. [false]
                #show MDG_f/1. [false]
                 :- MDG_f(X0); 1 < #count { V: Gf(X0,V) }.
                #show __csp(f(X0),V): Gf(X0,V)."""),
        )

    def test_selection(self):
        """Show directives select functions as they do without assignments."""
        program = "a. -b. f := 1. f(1) := 2. g(1,2) := h(3). "
        everything = ["-b", "__csp(f(1),2)", "__csp(f,1)", "__csp(g(1,2),h(3))", "a"]
        cases = {
            "all": ("", everything),
            "terms": ("#show t.", [*everything, "t"]),
            "nothing": ("#show.", []),
            "predicate": ("#show a/0.", ["a"]),
            "function": ("#show f\\1.", ["__csp(f(1),2)"]),
            "both": ("#show f\\0. #show a/0.", ["__csp(f,1)", "a"]),
            "hidden": ("#show f\\0. [false]", [*everything[:2], *everything[3:]]),
            "hidden predicate": ("#show a/0. [false]", everything[:4]),
        }
        for name, (show, expected) in cases.items():
            with self.subTest(name):
                control = self.control(program + show)
                control.ground()
                (model,) = [
                    [str(symbol) for symbol in model.clingo_model.symbols(shown=True)]
                    for model in control.solve()
                ]
                self.assertCountEqual(model, expected)

    def test_auxiliary_atoms(self):
        """The atoms of auxiliary predicates are not shown."""
        cases = {
            "function": (
                "p(1..2). q(1). f(1) := 1. b :- #count{ X: p(X), not q(f(X)) } = 1.",
                ["__csp(f(1),1)", "b", "p(1)", "p(2)", "q(1)"],
            ),
            "arithmetic": (
                "p(1;a). q(2). b :- #count{ X: p(X), not q(X+1) } = 1.",
                ["b", "p(1)", "p(a)", "q(2)"],
            ),
            "program part": (
                "p(1). f(1) := 2. #program step(t). "
                "b(t) :- #count{ X: p(X), not p(f(X)) } = t.",
                ["__csp(f(1),2)", "b(1)", "p(1)"],
            ),
        }
        step = ("step", (Number(self.library.library, 1),))
        for name, (program, expected) in cases.items():
            with self.subTest(name):
                control = self.control(program)
                self.assertIn("AUX", control.get_rewritten_program())
                control.ground([("base", ()), step])
                (model,) = [
                    [str(symbol) for symbol in model.clingo_model.symbols(shown=True)]
                    for model in control.solve()
                ]
                self.assertCountEqual(model, expected)

    def test_program_parts(self):
        """Assignments are shown whichever program part makes them."""
        control = self.control("f(0) := 0. #program step(t). f(t) := t.")
        steps = [("step", (Number(self.library.library, t),)) for t in (1, 2)]
        models = []
        for part in [("base", ()), *steps]:
            control.ground([part])
            models.extend(str(model) for model in control.solve())
        self.assertEqual(models, ["f(0)=0", "f(0)=0 f(1)=1", "f(0)=0 f(1)=1 f(2)=2"])

    def test_parameter_named_like_function(self):
        """The name of a function is shown even if a parameter has the same name."""
        control = self.control("#program p(f). f := 1.")
        control.ground([("p", (Number(self.library.library, 10),))])
        self.assertEqual([str(model) for model in control.solve()], ["f=1"])

    def test_function_symbols(self):
        """Models give the shown assignments as function symbols."""
        control = self.control("#const c=9. a. c := 1. f(3) := 2.")
        control.ground()
        one, two, three = (Number(self.library.library, i) for i in (1, 2, 3))
        expected = [FunctionSymbol("c", one), FunctionSymbol("f", two, (three,))]
        for model in control.solve():
            symbols = model.function_symbols(shown=True)
            self.assertCountEqual(
                [(s.name, s.value, tuple(s.arguments)) for s in symbols],
                [(s.name, s.value, s.arguments) for s in expected],
            )
            self.assertEqual(
                [str(s) for s in model.predicate_symbols(shown=True)], ["a"]
            )
