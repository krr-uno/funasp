"""Tests for the auxiliary atoms that represent the assigned function terms."""

import textwrap
import unittest

from clingo_funasp.symbol import Number

from funasp.control import Control
from funasp.core import Library

#: Rules and their rewriting.
CASES = {
    "single literal": (
        "f(X) := 1 :- q(X).",
        """
        Ff(X,1) :- q(X).
        MDF_f(X) :- q(X).
        """,
    ),
    "some with constants": (
        "f(X) := #some{ 1;2 } :- q(X).",
        """
        #count { 0,Ff(X,1): Ff(X,1); 0,Ff(X,2): Ff(X,2) } = 1 :- q(X).
        MDF_f(X) :- q(X).
        """,
    ),
    "several literals": (
        "f(X) := Y :- q(X), r(X,Y), Y > 1.",
        """
        AUX1(X,Y) :- q(X); r(X,Y); Y>1.
        Ff(X,Y) :- AUX1(X,Y).
        MDF_f(X) :- AUX1(X,Y).
        """,
    ),
    "equal arguments": (
        "{ f(X) := 1; f(X) := 2; f(Y) := 3 } :- r(X,Y).",
        """
        #count { 0,Ff(X,1): Ff(X,1); 0,Ff(X,2): Ff(X,2); 0,Ff(Y,3): Ff(Y,3) } :- r(X,Y).
        MDF_f(X) :- r(X,Y).
        MDF_f(Y) :- r(X,Y).
        """,
    ),
    "local arguments": (
        "{ f(X) := Y : r(X,Y) } :- 1 <= #count{ X : q(X) }.",
        """
        #count { 0,Ff(X,Y): Ff(X,Y): r(X,Y) } :- 1 <= #count { X: q(X) }.
        MDF_f(X2) :- r(X2,*); 1 <= #count { X: q(X) }.
        """,
    ),
    "value binds an argument": (
        "f(X) := g(X).",
        """
        Ff(X,FUN) :- Fg(X,FUN).
        MDF_f(X) :- MDF_g_end(X).
        """,
    ),
    "arithmetic over functions in the value": (
        "f(X,Y) := g(X+1)+g(Y).",
        """
        Ff(X,Y,FUN+FUN2) :- Fg(1*X+1,FUN); Fg(Y,FUN2).
        MDF_f(X,Y) :- MDF_g_end(1*X+1); MDF_g_end(Y).
        """,
    ),
    "several values": (
        "f(X) := g(X)+(1..2) :- X < 0.",
        """
        Ff(X,FUN+__A_0) :- Fg(X,FUN); __A_0=1..2; X<0.
        MDF_f(X) :- MDF_g_end(X); X<0.
        """,
    ),
    "recursive function": (
        "f(X+1) := f(X)+1 :- f(X) < 5.",
        """
        AUX1(FUN,X) :- Ff(X,FUN); FUN<5.
        Ff(1*X+1,1*FUN+1) :- AUX1(FUN,X).
        MDF_f(1*X+1) :- AUX1(FUN,X).
        """,
    ),
    "value does not bind an argument": (
        "f(X) := g(X) :- q(X).",
        """
        Ff(X,FUN) :- q(X); Fg(X,FUN).
        MDF_f(X) :- q(X).
        """,
    ),
    "argument bound by an equation": (
        "f(X) := g(X) :- X = Y+1, Y = 1..2.",
        """
        AUX1(1*Y+1) :- Y=1..2.
        Ff(X,FUN) :- AUX1(X); Fg(X,FUN).
        MDF_f(X) :- AUX1(X).
        """,
    ),
    "value binds a variable of the body": (
        "f(X) := g(Y) :- q(X), not q(Y).",
        """
        Ff(X,FUN) :- q(X); Fg(Y,FUN); not q(Y).
        MDF_f(X) :- q(X).
        """,
    ),
    "body with an assigned variable": (
        "f(X) := N :- q(X), N = #sum{ Y : r(X,Y) }.",
        """
        Ff(X,N) :- q(X); N = #sum { Y: r(X,Y) }.
        MDF_f(X) :- q(X).
        """,
    ),
    "aggregates that depend on each other": (
        "f(X) := #sum{ Y : r(X,Y), Y < M, Y < Z } :- q(X), q(X,Z), M = #count{ Y : q(Y) }.",
        """
        AUX1(X,Z) :- q(X); q(X,Z).
        Ff(X,W) :- AUX1(X,Z); M = #count { Y: q(Y) }; W = #sum { Y: r(X,Y), Y<M, Y<Z }.
        MDF_f(X) :- AUX1(X,Z).
        """,
    ),
    "aggregate with a condition on its value": (
        "f(X) := N :- q(X), N = #sum{ Y : r(X,Y) }, N > 1.",
        """
        AUX1(N,X) :- q(X); N = #sum { Y: r(X,Y) }; N>1.
        Ff(X,N) :- AUX1(N,X).
        MDF_f(X) :- AUX1(N,X).
        """,
    ),
    "aggregate with another bound": (
        "f := N :- N = #sum{ Y : q(Y) } < 5.",
        """
        Ff(N) :- N = #sum { Y: q(Y) }; 5 > #sum { Y: q(Y) }.
        MDF_f :- N = #sum { Y: q(Y) }; 5 > #sum { Y: q(Y) }.
        """,
    ),
    "aggregate in an argument": (
        "f(N) := N :- N = #sum{ Y : q(Y) }.",
        """
        Ff(N,N) :- N = #sum { Y: q(Y) }.
        MDF_f(N) :- N = #sum { Y: q(Y) }.
        """,
    ),
    "aggregate in a function of the value": (
        "f := g(N*N) :- N = #sum{ Y : q(Y) }.",
        """
        Ff(FUN) :- N = #sum { Y: q(Y) }; Fg(1*__A_0+0,FUN); __A_0=N*N.
        MDF_f.
        """,
    ),
    "value used in the body": (
        "f(X) := Y :- g(X) = Y, Y > 1, r(Y,Z), b.",
        """
        Ff(X,Y) :- Fg(X,Y); r(Y,*); b; Y>1.
        MDF_f(X) :- MDF_g_end(X); b.
        """,
    ),
    "value joins the body": (
        "f(X,Z) := 1 :- g(X) = Y, g(Z) = Y.",
        """
        AUX1(X,Z) :- Fg(X,Y); Fg(Z,Y).
        Ff(X,Z,1) :- AUX1(X,Z).
        MDF_f(X,Z) :- AUX1(X,Z).
        """,
    ),
    "value of a function that joins the body": (
        "f(X,Y) := g((X,Y)) :- q(X), r(Y,1).",
        """
        Ff(X,Y,FUN) :- q(X); r(Y,1); Fg((X,Y),FUN).
        MDF_f(X,Y) :- q(X); r(Y,1); MDF_g_end((X,Y)).
        """,
    ),
    "value needed for an argument": (
        "f(X,Y+1) := 1 :- g(X) = Y.",
        """
        Ff(X,1*Y+1,1) :- Fg(X,Y).
        MDF_f(X,1*Y+1) :- Fg(X,Y).
        """,
    ),
    "value used in another function": (
        "f(X) := Z :- q(X), g(X) = Y, g(Y) = Z.",
        """
        Ff(X,Z) :- q(X); Fg(X,Y); Fg(Y,Z).
        MDF_f(X) :- q(X).
        """,
    ),
    "nested functions in the body": (
        "f(X) := Y :- g(g(X)) = Y.",
        """
        Ff(X,Y) :- Fg(FUN,Y); Fg(X,FUN).
        MDF_f(X) :- MDF_g_end(X).
        """,
    ),
    "value of a recursive function": (
        "f(X) := Y :- f(X-1) = Y, g(X) = Y.",
        """
        AUX1(X,Y) :- Ff(1*X+(-1),Y); Fg(X,Y).
        Ff(X,Y) :- AUX1(X,Y).
        MDF_f(X) :- AUX1(X,Y).
        """,
    ),
    "function in an argument with a value in the body": (
        "f(g(X)) := Y :- g(X) = Y.",
        """
        Ff(Y,Y) :- Fg(X,Y).
        MDF_f(Y) :- Fg(X,Y).
        """,
    ),
    "value used in a choice": (
        "{ f(X) := A : r(Y,A) } :- g(X) = Y.",
        """
        #count { 0,Ff(X,A): Ff(X,A): r(Y,A) } :- Fg(X,Y).
        MDF_f(X) :- MDF_g_end(X).
        """,
    ),
}

FACTS = "q(1..2). r(1,1..2). r(2,3). { g(X) := 1..2 } :- X=1..3. "


class TestAssignedTerms(unittest.TestCase):
    """Test the rules for the auxiliary atoms and that values remain unique."""

    def test_rewriting(self):
        """Each assigning rule derives the auxiliary atoms from its body."""
        for name, (rule, expected) in CASES.items():
            with self.subTest(name):
                control = Control(Library(logger=lambda _, message: None))
                control.parse_string(f"{rule} #program end. g(0) := 0.")
                rewritten = control.get_rewritten_program()
                lines = [line.strip() for line in rewritten.splitlines()]
                end = lines.index("#program end.")
                self.assertEqual(
                    lines[1:end], textwrap.dedent(expected).strip().splitlines()
                )

    def test_rejected_derivation(self):
        """A rule whose auxiliary atoms use its body adds no dependency for later rules."""
        control = Control(Library())
        control.parse_string("""
            { h(1) := 1..2 }.
            { f(X) := 1; h(X) := 2 } :- h(X) = Y, Y > 0.
            h(X) := f(X).
            """)
        lines = control.get_rewritten_program().splitlines()
        self.assertIn("MDF_h(X) :- MDF_f(X).", lines)
        self.assertNotIn("MDF_f(X) :- MDF_h(X).", lines)

    def test_unique_values(self):
        """A second value for a term assigned by the rule is a contradiction."""
        for name, (rule, _) in CASES.items():
            with self.subTest(name):
                control = Control(Library(logger=lambda _, message: None), ["0"])
                control.parse_string(FACTS + rule + " { f(X) := 9 } :- X=1..2.")
                control.ground()
                found = False
                for model in control.solve():
                    symbols = [
                        str(symbol).split("=")[0]
                        for symbol in model.function_symbols(atoms=True)
                    ]
                    self.assertEqual(len(symbols), len(set(symbols)))
                    found = True
                self.assertTrue(found)

    def rewrite(self, program: str, *, is_complete: bool = False) -> list[str]:
        """Return the lines of the rewritten program."""
        library = Library(logger=lambda _, message: None)
        control = Control(library, is_complete=is_complete)
        control.parse_string(program)
        return [line.strip() for line in control.get_rewritten_program().splitlines()]

    def test_surely_defined(self):
        """Clasp is told that functions are defined if the program tests for it."""
        rule = "1 { f(X) := A : r(X,A) } :- q(X). "
        self.assertFalse(any("SDF" in line for line in self.rewrite(rule)))
        lines = self.rewrite(
            rule + "h(X) := (f(X),k(X)). k(X) := 1 :- q(X). p(X) :- h(X) = _."
        )
        self.assertEqual(
            [line for line in lines if "SDF" in line or line.startswith("p")],
            [
                "p(X) :- Fh(X,*).",
                "SDF_f(X) :- q(X).",
                "SDF_h(X) :- SDF_f(X); SDF_k(X).",
                "SDF_k(X) :- q(X).",
                ":- SDF_h(X0); not Fh(X0,*).",
            ],
        )

    def test_surely_defined_in_parts(self):
        """Every part has its own statements for the functions it surely assigns."""
        lines = self.rewrite("""
            p(X) :- f(X) = _.
            #program step(t).
            f(t) := #some{1;2}. h(X) := f(X) :- X = t.
            #program check(t).
            f(X) := h(X).
            """)
        self.assertEqual(
            [line for line in lines if "SDF" in line or line.startswith("p")],
            [
                "p(X) :- Ff(X,__A_0).",
                "SDF_f_step(t,t).",
                "SDF_h_step(t,t) :- SDF_f_step(t,t).",
                ":- SDF_f_step(X0,t); not Ff(X0,*).",
                ":- SDF_h_step(X0,t); not Fh(X0,*).",
            ],
        )

    def models(self, program: str, *parts: tuple[str, *tuple[int, ...]]) -> list[str]:
        """Return the assignments in the answer sets after grounding the parts."""
        library = Library()
        control = Control(library, ["0"])
        control.parse_string(program)
        for name, *arguments in parts:
            symbols = [Number(library.library, argument) for argument in arguments]
            control.ground([(name, symbols)])
        return [
            " ".join(sorted(map(str, model.function_symbols(atoms=True))))
            for model in control.solve()
        ]

    def test_renamed_parameters(self):
        """The directives of a program part may name its parameters differently."""
        directives = "#program step(t). {} #program step(s). {}"
        cases = {
            ("f(1) := t.", "g(1) := s. g(1) := s+1."): [],
            ("f(t) := t.", "g(s) := s."): ["f(1)=1 g(1)=1"],
            (
                "{ h(t) := 1..2 } = 1.",
                "k(s) := #some{1;2}. b :- k(1) = _. c :- not h(2) = _.",
            ): [f"h(1)={x} k(1)={y}" for x in (1, 2) for y in (1, 2)],
        }
        for rules, expected in cases.items():
            for end in ("", " #program base."):
                program = directives.format(*rules) + end
                with self.subTest(program):
                    self.assertCountEqual(self.models(program, ("step", 1)), expected)
        swapped = "#program p(a,b). f(a) := b. #program p(b,a). f(b) := a+1."
        self.assertEqual(self.models(swapped, ("p", 1, 2)), [])

    def test_parameters_named_like_functions(self):
        """A parameter with the name of a function does not replace the function."""
        cases = {
            "f := 5. #program p(f). g(1) := 1. g(1) := 2.": [],
            "f := 5. #program p(f). g(1) := f.": ["f=5 g(1)=5"],
            "f := 5. #program p(f_). g(1) := f_. #program p(f). g(2) := f.": [
                "f=5 g(1)=10 g(2)=5"
            ],
            "f := 5. f_ := 6. #program p(f). g(1) := f_.": ["f=5 f_=6 g(1)=6"],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertEqual(self.models(program, ("base",), ("p", 10)), expected)
        # The new name is not one of a function in an earlier program either.
        library = Library()
        control = Control(library, ["0"])
        control.parse_string("f := 5. f_ := 6.")
        control.parse_string("#program p(f). g(1) := 1. g(1) := 2.")
        control.ground([("base", []), ("p", [Number(library.library, 10)])])
        self.assertEqual([*control.solve()], [])

    def test_defined_only_by_rules(self):
        """For complete programs, defined functions are bounded by the rules for them."""
        choice = "{ f(X) := 1..2 } :- q(X). "
        test = "p(X) :- f(X) = _. "
        bound = ":- Ff(X0,*); not MDF_f(X0)."
        cases = {
            choice + test: [bound],
            "f(X) := #some{1..2} :- q(X). " + test: [bound],
            choice: [],
            "f(X) := 1 :- q(X). " + test: [],
            choice
            + "h(X) := f(X)+1. p(X) :- h(X) = _.": [":- Fh(X0,*); not MDF_h(X0)."],
            f"{choice} {test} #program end. f(3) := 3.": [],
            f"#program step(t). {choice} {test}": [],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                lines = self.rewrite(program, is_complete=True)
                bounds = [line for line in lines if "not MDF" in line]
                self.assertEqual(bounds, expected)
                lines = self.rewrite(program)
                self.assertFalse(any("not MDF" in line for line in lines))

    def test_choices_of_a_value(self):
        """Only choices that surely assign one function term lead to constraints."""
        cases = {
            "1 { f(X) := 1..2 } :- q(X).": True,
            "0 < { f(X) := 1..2 } :- q(X).": True,
            "{ f(X) := 1..2 } >= 1 :- q(X).": True,
            "{ f(X) := 1..2 } > 0 :- q(X).": True,
            "{ f(X) := 1..2 } = 2 :- q(X).": True,
            "1 <= #count{ A : f(X) := A : r(X,A) } :- q(X).": True,
            "{ f(X) := 1..2 } :- q(X).": False,
            "0 { f(X) := 1..2 } 1 :- q(X).": False,
            "{ f(X) := 1..2 } < 2 :- q(X).": False,
            "{ f(X) := 1..2 } = N :- q(X), N = 1.": False,
            "1 <= #sum{ A : f(X) := A : r(X,A) } :- q(X).": False,
            "1 { f(X) := 1; f(1) := 2 } :- q(X).": False,
            "1 { f(X) := 1; q(X+1) } :- q(X).": False,
            "1 { f(X) := 1 : q(X) }.": False,
            "1 { f(1..2) := 1 }.": False,
            "1 { f(g(X)) := 1 } :- q(X).": False,
            "1 { f(X) := 1..2 } N :- q(X), N = 1.": True,
            "1 { f(X) := 1..2 } 1+1 :- q(X).": True,
            # The rule for SDF_f requires that functions in the other bound are defined.
            "1 { f(X) := 1..2 } <= g(X) :- q(X).": True,
            "g(X) <= { f(X) := 1..2 } = 1 :- q(X).": True,
            "1 { f(X) := 1..2 } <= g(1) :- q(X).": True,
            # The rule does not apply if the other bound has no value.
            "1 { f(X) := 1..2 } <= X+1 :- q(X).": False,
            "1 { f(X) := 1..2 } <= 1..0 :- q(X).": False,
            "1 <= #count{ A : f(X) := A : r(X,A) } <= g(X) :- q(X).": True,
            "1 { f(@two()) := 1 }.": False,
        }
        for rule, expected in cases.items():
            with self.subTest(rule):
                lines = self.rewrite(f"{rule} p(X) :- f(X) = _. g(1) := 1.")
                self.assertEqual(any("SDF" in line for line in lines), expected)

    def test_choices_with_undefined_bounds(self):
        """A test for a function does not change the answer sets."""
        choice = "g(1) := 1. 1 { f(X) := 1 } <= g(X) :- X = 1..2."
        self.assertEqual(self.models(choice, ("base",)), ["f(1)=1 g(1)=1"])
        self.assertEqual(
            self.models(f"{choice} p(X) :- f(X) = _.", ("base",)), ["f(1)=1 g(1)=1"]
        )

    def test_values_of_surely_defined_functions(self):
        """Operations in the value may be undefined, so nothing is known then."""
        choice = "f(X) := #some{1..2} :- q(X). p(X) :- h(X) = _. "
        cases = {
            "h(X) := f(X).": True,
            "h(X) := (f(X),k(1)).": True,
            "h(X) := f(X) :- not q(X+1), q(X).": True,
            "h(X) := f(X)+1.": False,
            "h(X) := (f(X),g(X)).": False,
            "h(X) := 1 :- q(X).": False,
            "h(X) := h(X).": False,
            "h(1..2) := f(1).": False,
        }
        for rule, expected in cases.items():
            with self.subTest(rule):
                lines = self.rewrite(f"{choice} {{ g(1) := 1 }}. {rule}")
                self.assertEqual(any("SDF" in line for line in lines), expected)
