"""Tests for the auxiliary atoms that represent the assigned function terms."""

import textwrap
import unittest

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
        MDF_f(X) :- Fg(X,FUN); __A_1=1..2; _=FUN+__A_1; X<0.
        """,
    ),
    "recursive function": (
        "f(X+1) := f(X)+1 :- f(X) < 5.",
        """
        Ff(1*X+1,1*FUN+1) :- Ff(X,FUN); Ff(X,FUN2); FUN2<5.
        MDF_f(1*X+1) :- Ff(X,FUN); FUN<5.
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
        Ff(X,FUN) :- q(X); Fg(Y,FUN); #false: q(Y).
        MDF_f(X) :- MDF_g_end(Y); q(X); #false: q(Y).
        """,
    ),
    "body with an assigned variable": (
        "f(X) := N :- q(X), N = #sum{ Y : r(X,Y) }.",
        """
        AUX1(N,X) :- q(X); N = #sum { Y: r(X,Y) }.
        Ff(X,N) :- AUX1(N,X).
        MDF_f(X) :- AUX1(N,X).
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
