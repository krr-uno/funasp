"""Tests for the simplification of negated literals in the rewritten program."""

import unittest

from funasp.control import Control
from funasp.core import Library


class TestSimplifiedNegation(unittest.TestCase):
    """Tests for negated literals in the rewritten program."""

    def rewrite(self, rule: str) -> str:
        """Return the rewritten rule in a program with the functions f and g."""
        control = Control(Library())
        control.parse_string(f"{rule} f(1) := 1. g := 1.")
        return control.get_rewritten_program().splitlines()[1]

    def test_negated(self):
        """Literals with bound variables and defined terms are negated in place."""
        cases = {
            "r(X) :- q(X), not p(X).": "r(X) :- q(X); not p(X).",
            "r(X) :- q(X), not -p(X).": "r(X) :- q(X); not -p(X).",
            "r(X) :- q(X), not p(X,h(X),(1,X)).": (
                "r(X) :- q(X); not p(X,h(X),(1,X))."
            ),
            "r(X) :- q(X), not p(X,_).": "r(X) :- q(X); not p(X,*).",
            "r(X) :- q(X), not f(X) = 1.": "r(X) :- q(X); not Ff(X,1).",
            "r(X) :- q(X), not f(X) = _.": "r(X) :- q(X); not Ff(X,*).",
            "r(X,Y) :- q(X), Y = X+1, not p(Y).": (
                "r(X,1*X+1) :- q(X); not p(1*X+1)."
            ),
            "r :- not p.": "r :- not p.",
            "r(X) :- q(X), not -p(X,_).": "r(X) :- q(X); not -p(X,*).",
            "r(X) :- q(X+1), not p(X).": "r(X) :- q(1*X+1); not p(X).",
            "r(X) :- X+1 = #count{ Y : q(Y) }, not p(X).": (
                "r(X) :- 1*X+1 = #count { Y: q(Y) }; not p(X)."
            ),
        }
        for rule, expected in cases.items():
            with self.subTest(rule):
                self.assertEqual(self.rewrite(rule), expected)

    def test_conditional(self):
        """Literals with local variables or undefined terms stay conditional."""
        cases = {
            "r :- not p(X).": "r :- #false: p(*).",
            "r(X) :- q(X), not p(X,Y).": "r(X) :- q(X); #false: p(X,*).",
            "r(X) :- q(X), not p(h(_)).": "r(X) :- q(X); #false: p(h(*)).",
            "r(X) :- q(X), not p(X+1).": "r(X) :- q(X); #false: p(1*X+1).",
            "r(X) :- q(X), not p(@h(X)).": (
                "r(X) :- q(X); #false: p(__A_0), __A_0=@h(X)."
            ),
            "r(X) :- q(X), not f(X) != 1.": (
                "r(X) :- q(X); #false: Ff(X,FUN), FUN!=1."
            ),
            "r :- #false : not p.": "r :- #false: not p.",
            "r :- q : p.": "r :- q: p.",
            "r :- #false : #false.": "r.",
        }
        for rule, expected in cases.items():
            with self.subTest(rule):
                self.assertEqual(self.rewrite(rule), expected)


if __name__ == "__main__":
    unittest.main()
