"""
Tests for intensional functions in the theory atoms of a program's own theory.
"""

import unittest

from funasp.control import Control
from funasp.core import Library
from funasp.util.ast import RewritingException

THEORY = """
#theory t {
    a { / : 1, binary, left };
    &p/1 : a, {=}, a, any;
    &p/2 : a, any;
    &show/0 : a, any;
    &d/0 : a, {=}, a, directive;
    &d/1 : a, directive
}.
"""


class TestTheoryAtoms(unittest.TestCase):
    """Tests for functions outside of the elements of theory atoms."""

    def control(self, program: str) -> Control:
        """Return a control with the program and the theory."""
        control = Control(Library(), ["0"])
        control.parse_string(THEORY + program)
        return control

    def test_arguments(self):
        """Functions in the arguments of a theory atom are evaluated."""
        cases = {
            "f:=1. &p(1){a}. q :- &p(f){a}.": ["q f=1"],
            "f:=1. &p(f){a}. q :- &p(1){a}.": ["q f=1"],
            "f(1):=2. &p(2,1){a}. q(X) :- &p(f(X),X){a}.": ["q(1) f(1)=2"],
            # The name of the atom is not a function.
            "p(5):=1. &p(5){a}. q :- &p(5){a}.": ["q p(5)=1"],
            # The atom in the head is not imposed if the function is undefined.
            "g:=1 :- z. &p(g){a}. q :- &p(1){a}.": ["", "q"],
            "g:=1 :- z. &p(1){a}. q :- not &p(g){a}.": ["q"],
            "g:=1 :- z. &p(2){a}. q :- &p((g;2)){a}.": ["q"],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertEqual(self.models(program), expected)

    def test_negated_atoms_with_several_values(self):
        """A negated theory atom holds if it does for one value or if there is none."""
        facts = "&p(1){a}. &p(2){a}. q(1..2). r(a). f(1..2):=1. #show s/0. #show s/1. "
        cases = {
            "s :- not &p(1..2){a}.": "",
            "s :- not &p((1;2)){a}.": "",
            "s(X) :- q(X), not &p(X..2){a}.": "",
            "s(X) :- q(X), not &p((X..2)..2){a}.": "",
            "s :- not &p((2..3)..2){a}.": "s",
            "s(X) :- r(X), not &p(X+1){a}.": "s(a)",
            "s :- not &p(f(1..2)){a}.": "",
            "s :- not &p(f(1..3)){a}.": "s",
            "s :- not not &p(f(1..3)){a}.": "s",
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertEqual(self.models(facts + program), [expected])

    def test_negated_atoms_with_intervals_in_elements(self):
        """An interval in a function of an element is treated in the same way."""
        facts = "&p(1){1}. f(1..2):=1. f(3):=3. #show s/0. "
        cases = {
            "s :- not &p(1){f(1..2)}.": {""},
            # The atom with the value 3 may be true or false.
            "s :- not &p(1){f(2..3)}.": {"", "s"},
            "s :- not &p(1){f(3..4)}.": {"s"},
            "s :- not not &p(1){f(2..3)}.": {"s"},
            # Functions in elements with a condition are part of it.
            "s :- not &p(1){f(2..3) : f(1)=1}.": {"", "s"},
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertEqual(set(self.models(facts + program)), expected)

    def test_show(self):
        """The syntax ``name/arity`` is only special in ``&show`` of clingcon."""
        control = self.control("f:=10. &show{ f/2 }.")
        self.assertIn(
            "&show { (FUN / 2) } :- Ff(FUN).", control.get_rewritten_program()
        )

    def test_directives(self):
        """Functions are only allowed in the elements of a directive."""
        self.assertEqual(self.models("f:=1. &d{ f }. &d(1){ f }."), ["f=1"])
        for atom in ("&d{ a } = f", "&d(f){ a }"):
            with self.subTest(atom), self.assertRaises(RewritingException) as context:
                self.control(f"f:=1. {atom}.")
            self.assertIn(
                "not allowed in the guard or the arguments of a theory directive: 'f'",
                str(context.exception),
            )

    def test_pooled_name(self):
        """A pool of argument lists stands for several atoms, as in clingo."""
        cases = {
            "&p(1;2){a}. q(X) :- &p(X){a}, X = 1..2.": ["q(1) q(2)"],
            "f:=2. &p(1;f,3){a}. q :- &p(1){a}. r :- &p(2,3){a}.": ["q r f=2"],
            "&p(1){a}. q :- &p(1;2){a}.": ["q", "q"],
            "&p(1;3){a}. q :- not &p(1;3){a}.": [""],
            "f:=3. &p(1){a}. q :- not &p(1;f,2){a}.": ["f=3", "q f=3"],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertEqual(self.models(program), expected)

    def models(self, program: str) -> list[str]:
        """Return the sorted answer sets of a program."""
        control = self.control(program)
        control.ground()
        return sorted(" ".join(str(model).split()) for model in control.solve())
