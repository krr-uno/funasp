"""Tests for declarations of integer functions with ``&int``."""

import unittest

from funasp.ast import RewriteContext, parse_string, rewrite_statements
from funasp.control import Control
from funasp.core import Library
from funasp.util.ast import RewritingException


def models(program: str) -> list[str]:
    """Return the sorted models of a program."""
    control = Control(Library(), ["0"])
    control.parse_string(program)
    control.ground()
    return sorted(" ".join(str(model).split()) for model in control.solve())


class TestIntegerFunctions(unittest.TestCase):
    """Tests that do not need clingcon."""

    def assert_rewritten(self, program: str, expected: list[str]):
        """Check the statements for a program without those for uniqueness."""
        library = Library()
        statements = rewrite_statements(
            RewriteContext(library), parse_string(library, program)
        )
        rewritten = [str(s) for statement in statements for s in statement.rewritten]
        self.assertEqual(
            [s for s in rewritten if s.startswith(("F", "{", "1", "&"))], expected
        )

    def test_values(self):
        """Zero is added to a value unless it is an integer."""
        self.assert_rewritten(
            r"&int { f\1, g\0 }. &int { h\0 }. f(1) := 1. f(2) := g. h := X :- p(X). g := X+1 :- p(X).",
            [
                "Ff(1,1).",
                "Ff(2,FUN) :- Fg(FUN).",
                "Fh(1*X+0) :- p(X).",
                "Fg(1*X+1) :- p(X).",
            ],
        )
        self.assert_rewritten(
            r"&int { f\1 }. f(f(1)) := f(X) :- p(X). k := a. f(1,2) := a.",
            [
                "Ff(FUN,FUN2) :- p(X); Ff(1,FUN); Ff(X,FUN2).",
                "Fk(a).",
                "Ff(1,2,a).",
            ],
        )

    def test_no_declaration(self):
        """Values are unchanged without a declaration."""
        self.assert_rewritten("f := a.", ["Ff(a)."])
        self.assert_rewritten("&int { }. f := a.", ["Ff(a)."])

    def test_other_values_are_ignored(self):
        """Assignments of values that are not integers have no effect."""
        for program, expected in {
            r"&int{f\1}. p(1,1). p(2,a). f(X) := Y :- p(X,Y).": [
                "p(1,1) p(2,a) f(1)=1"
            ],
            r"&int{f\0}. {f := (1;a)} = 1.": ["f=1"],
            r"&int{f\0}. #count{X : f := X : X=(1;a)} = 1.": ["f=1"],
            r"&int{f\0}. f := #some{1;2;a}.": ["f=1", "f=2"],
            r"&int{f\0}. f := #some{a}.": [""],
            r"&int{f\0}. f := #some{1,2}.": [""],
            r"&int{f\0}. f := #some{}.": [""],
            r"&int{f\0}. p(a). f := #some{X : p(X)}.": ["p(a)"],
            r"&int{f\1}. p(a). q(1). f(X+1) := #some{Y : p(Y)} :- q(X), #count{Z : q(Z)} > 0.": [
                "p(a) q(1)"
            ],
            r"&int{f\0}. f := -a.": [""],
            r"&int{f\0, g\0}. g := 3. f := -g.": ["f=-3 g=3"],
            r"&int{f\1}. p(3). p(a). f(X) := -X :- p(X).": ["p(3) p(a) f(3)=-3"],
            r"&int{f\0}. f := ~3.": ["f=-4"],
            r"&int{f\0}. f := #max{1;a}.": [""],
            r"&int{f\0}. g := a. f := g. b :- not f = _.": ["b g=a"],
            r"&int{f\0, g\0}. g := 2. f := g.": ["f=2 g=2"],
            r"f := a. f := 1. &int{f\0}.": ["f=1"],
            r"{f := a}. &int{f\0}. {b}.": ["", "b"],
        }.items():
            with self.subTest(program):
                self.assertEqual(models(program), expected)

    def test_undefined(self):
        """Declared functions are evaluated and undefined if no rule assigns them."""
        for program, expected in {
            r"&int{f\0}. a :- f = 1. b :- not f = 1. c :- f = _. p(f).": ["b"],
            r"&int{f\1}. q(1). g(X) := f(X) :- q(X). s(X) :- q(X), not f(X) = _.": [
                "q(1) s(1)"
            ],
            r"&int{f\1}. h(X) := f(X).": [""],
            r"&int{f\1}. p(f(1,2)).": ["p(f(1,2))"],
        }.items():
            with self.subTest(program):
                self.assertEqual(models(program), expected)

    def test_unassigned_message(self):
        """Declared functions without a rule are reported if the program is complete."""
        program = r"&int{f\0, g\1}. &int{f\0, h\0}. {h := 1}. a :- f = 1."
        for is_complete, expected in (
            (
                True,
                [
                    "<string>:1:6-9: info: no rule assigns the integer function f\\0, "
                    "so it is undefined",
                    "<string>:1:11-14: info: no rule assigns the integer function g\\1, "
                    "so it is undefined",
                ],
            ),
            (False, []),
        ):
            with self.subTest(is_complete=is_complete):
                messages: list[str] = []
                library = Library(logger=lambda _, text: messages.append(text))
                rewrite_statements(
                    RewriteContext(library, is_complete=is_complete),
                    parse_string(library, program),
                )
                self.assertEqual(messages, expected)

    def test_later_assignment(self):
        """A declared function can be assigned in a later call."""
        control = Control(Library(), ["0"])
        control.parse_string(r"&int { f\0 }. a :- f = 1.")
        control.parse_string("{f := 1; f := 2; f := b}.")
        control.ground()
        found = sorted(" ".join(str(model).split()) for model in control.solve())
        self.assertEqual(found, ["", "a f=1", "f=2"])

    def test_errors(self):
        """Malformed declarations are reported."""
        fact = "1:1-{}: error: '&int' must be a fact without conditions"
        term = "1:6-{}: error: expected a function like 'f\\1' in '&int'"
        for program, expected in {
            r"&int{f\1} :- a.": fact.format(10),
            r"&int{f\1 : a}.": fact.format(14),
            r"&int{f\1} = 3.": fact.format(14),
            r"a :- &int{f\1}.": "1:6-15: error: '&int' must be a fact",
            r"&int{f/1}.": term.format(9),
            r"&int{f}.": term.format(7),
            r"&int{f\a}.": term.format(9),
            r"&int{f(1)\1}.": term.format(12),
            r"&int{f\1\2}.": term.format(11),
        }.items():
            with self.subTest(program):
                with self.assertRaises(RewritingException) as context:
                    models(program)
                self.assertIn(expected, str(context.exception))

    def test_own_theory(self):
        """Programs can define ``&int`` themselves."""
        self.assertEqual(
            models("#theory t { x { }; &int/0 : x, any }. &int { a }. f := a."), ["f=a"]
        )


if __name__ == "__main__":
    unittest.main()
