"""Tests for leaving out redundant uniqueness constraints."""

import unittest

from funasp.control import Control
from funasp.core import Library

FACTS = "p(1..2,1). p(2..3,2). q(1,1..2). q(-1,1). g := 1. "

#: Rules that assign at most one value to each function term.
SINGLE_VALUED = (
    "f(X) := #some{ A : p(A,X) } :- q(X,_).",
    "f(X) := #some{ A : p(A,_) } :- q(X,_).",
    "f(X) := #some{ 1..3 } :- q(X,Y).",
    "f(X+1) := #some{ 1..3 } :- q(X,Y).",
    "f(X,(Y,2)) := #some{ A : p(A,Y) } :- q(X,Y).",
    "f(X) := #some{ A : p(A,Y) } :- q(X,_).",
    "f(X) := #some{ A : p(A,Y) } :- q(X,_), 1 <= #count{ Y : p(X,Y) }.",
    "f(X) := #some{ A : p(A,Y) } :- q(X,_), 1 <= { p(X,Y) }.",
    "f(X) := #some{ A : p(A,Y) } :- q(X,_), not p(X,Y) : q(Y,Y).",
    "1 { f(X) := A : p(A,X) } 1 :- q(X,_), X > 0.",
    "{ f(X) := A : p(A,X) } = 1 :- q(X,_), X > 0.",
    "{ f(X) := 1; f(X) := 2; f(X,X) := 3 } 1 :- q(X,_).",
    "{ f(X) := 1 : X > 0; r(X) } 1 :- q(X,_).",
    "{ f(X) := 1 : X > 0; not r(X) : X > 1 } 1 :- q(X,_).",
)

#: Rules that can assign several values if there is no uniqueness constraint, or for
#: which it is not detected that they cannot.
SEVERAL_VALUES = (
    "f(X) := #some{ A : p(A,Y) } :- q(X,Y).",
    "f(X) := #some{ Y+A : p(A,X) } :- q(X,Y).",
    "f(X) := #some{ A : p(A,Y) } :- q(X,_), Y = #count{ Z : q(X,Z) }.",
    "f(|X|) := #some{ A : p(A,_), A > X } :- q(X,_).",
    "f((X;Y)) := #some{ A : p(A,Y) } :- q(X,Y).",
    "{ f((X;Y),Z) := A : p(A,Y) } 1 :- q(X,Y), Z=1.",
    "{ f((X,1;Y,1)) := A : p(A,X) } 1 :- q(X,Y).",
    "{ f(X;Y) := A : A=1..2 } 1 :- q(X,Y).",
    "{ f(X,Y) := 1; f(Y,X) := 2 } 1 :- q(X,Y).",
    "f(g) := #some{ 1..2 }. f(1) := 3.",
    "f(1;2) := #some{ 1..2 }.",
    "{ f(X) := A : p(A,X) } :- q(X,_).",
    "{ f(X) := A : p(A,X) } 2 :- q(X,_).",
    "1 { f(X) := A : p(A,X) } :- q(X,_).",
    "f(X) := Y :- q(X,Y).",
    "f := #count{ X : q(X,_) }.",
    "#program step(t). f := #some{ A : p(A,t) }.",
)


class TestSingleValued(unittest.TestCase):
    """Uniqueness constraints are left out exactly where they are redundant."""

    def setUp(self):
        """Create a library that ignores messages."""
        self.library = Library(logger=lambda _, message: None)

    def constraints(self, program: str) -> int:
        """Return the number of uniqueness constraints for ``f``."""
        control = Control(self.library, ["0"])
        control.parse_string(program)
        lines = control.get_rewritten_program().splitlines()
        return sum(":- Ff(" in line and "{ V: Ff(" in line for line in lines)

    def test_single_valued(self):
        """The constraint is left out, and no function gets two values."""
        for rule in SINGLE_VALUED:
            with self.subTest(rule):
                self.assertEqual(self.constraints(FACTS + rule), 0)
                models = []
                # Adding a second rule brings the constraint back.
                for extra in (
                    "",
                    " f(X) := 0 :- #false, p(X,X). f(X,Y) := 0 :- #false, p(X,Y).",
                ):
                    control = Control(self.library, ["0"])
                    control.parse_string(FACTS + rule + extra)
                    control.ground()
                    models.append(sorted(str(model) for model in control.solve()))
                self.assertTrue(models[0])
                self.assertEqual(models[0], models[1])

    def test_several_values(self):
        """The constraint is kept."""
        for rule in SEVERAL_VALUES:
            with self.subTest(rule):
                self.assertGreater(self.constraints(FACTS + rule), 0)
