"""
Unit tests for ``funasp.ast._rewritings.shared_variables``.
"""

import unittest

from funasp.ast import RewriteContext, parse_string
from funasp.ast._rewritings.types import SymbolSignature
from funasp.ast._rewritings.unnesting import unnest_statement
from funasp.control import Control
from funasp.core import Library

#: The results of unnesting with the functions f/1, g/1 and c/0.
CASES = {
    "head and body": (
        "a(f(X)) :- p(f(X)), q(f(X)).",
        "a(FUN) :- p(FUN); q(FUN); f(X)=FUN.",
    ),
    "same literal": ("a :- p(f(X),f(X)).", "a :- p(FUN,FUN); f(X)=FUN."),
    "different terms": (
        "a :- p(f(X)), q(f(Y)).",
        "a :- p(FUN); q(FUN2); f(X)=FUN; f(Y)=FUN2.",
    ),
    "nested functions": (
        "a :- p(f(g(X))), q(f(g(X))).",
        "a :- p(FUN2); q(FUN2); g(X)=FUN; f(FUN)=FUN2.",
    ),
    "named value": ("a :- p(f(X)), f(X) = Y.", "a :- p(Y); f(X)=Y."),
    "named value first": ("a :- f(X) = Y, p(f(X)).", "a :- f(X)=Y; p(Y)."),
    "value named twice": (
        "a :- f(X) = Y, f(X) = Z, p(f(X)).",
        "a :- f(X)=Y; f(X)=Z; p(Y).",
    ),
    "equal functions": (
        "a :- f(X) = g(X), p(f(X)), q(g(X)).",
        "a :- f(X)=FUN; p(FUN); q(FUN); g(X)=FUN.",
    ),
    "equal functions with a named value": (
        "a :- f(X) = g(X), f(X) = Y.",
        "a :- f(X)=Y; g(X)=Y.",
    ),
    "anonymous value": (
        "a :- f(X) = _, p(f(X)).",
        "a :- f(X)=_; p(FUN); f(X)=FUN.",
    ),
    "anonymous argument": (
        "a :- p(f(_)), q(f(_)).",
        "a :- p(FUN); q(FUN2); f(_)=FUN; f(_)=FUN2.",
    ),
    "interval": (
        "a :- p(f(1..2)), q(f(1..2)).",
        "a :- p(FUN); q(FUN2); f(1..2)=FUN; f(1..2)=FUN2.",
    ),
    "external function": (
        "a :- p(f(@h)), q(f(@h)).",
        "a :- p(FUN); q(FUN2); f(@h)=FUN; f(@h)=FUN2.",
    ),
    "aggregate element": (
        "a :- p(f(X)), #sum { f(X),Y,f(Y): q(Y,f(Y)) } > f(X).",
        "a :- p(FUN); #sum { FUN,Y,FUN3: q(Y,FUN3), f(Y)=FUN3 } > FUN; f(X)=FUN.",
    ),
    "values named in the element and in the body": (
        "a :- p(f(X)), #sum { Y: f(X) = Y } > 1.",
        "a :- p(FUN); #sum { FUN } > 1; f(X)=FUN.",
    ),
    "value in the element that the body also uses": (
        "a(Y) :- p(f(X)), q(Y), #sum { 1: f(X) = Y } > 0.",
        "a(Y) :- p(FUN); q(Y); #sum { 1: f(X)=Y } > 0; f(X)=FUN.",
    ),
    "choice": (
        "{ a(f(X),Y) : q(Y) } :- p(f(X)).",
        "{ a(FUN2,Y): q(Y) } :- p(FUN2); f(X)=FUN2.",
    ),
    "conditional literal": (
        "a :- p(f(X),f(X)) : q(X).",
        "a :- p(FUN,FUN): q(X), f(X)=FUN.",
    ),
    "conditional literal, defined in the condition": (
        "a :- p(f(X)) : q(f(X)).",
        "a :- p(FUN): q(FUN), f(X)=FUN.",
    ),
    "conditional literal, defined in the body": (
        "a :- p(f(X)) : q(Y); r(f(X)).",
        "a :- p(FUN2): q(Y); r(FUN2); f(X)=FUN2.",
    ),
    "conditional literals with their own variables": (
        "a :- p(f(X)) : q(X); r(f(X)) : s(X).",
        "a :- p(FUN): q(X), f(X)=FUN; r(FUN2): s(X), f(X)=FUN2.",
    ),
    "different functions with the same value in a condition": (
        "a :- p(f(X),g(X)), b : q(Y), f(X) = g(X).",
        "a :- p(FUN,FUN2); b: q(Y), g(X)=FUN; f(X)=FUN; g(X)=FUN2.",
    ),
    "weak constraint": (
        ":~ p(f(X)). [f(X),X]",
        " :~ p(FUN); f(X)=FUN. [FUN,X]",
    ),
    "theory atom": (
        "&t { v(f(X)); w(f(X)): q(f(X)) } :- p(f(X)).",
        "&t { v(FUN); w(FUN): q(FUN) } :- p(FUN); f(X)=FUN.",
    ),
}


class TestSharedVariables(unittest.TestCase):

    def test_statements(self):
        """Equal terms get the same variable if they surely have the same value."""
        for name, (code, expected) in CASES.items():
            with self.subTest(name):
                library = Library()
                functions = {
                    SymbolSignature("f", 1),
                    SymbolSignature("g", 1),
                    SymbolSignature("c", 0),
                }
                context = RewriteContext(library, "F", intensional_functions=functions)
                _, statement = parse_string(library, code)
                result = unnest_statement(context, statement.original)
                self.assertEqual(str(result), expected)

    def test_terms_with_several_values(self):
        """Each occurrence of an interval or anonymous variable has its own value."""
        for term in ("f(1..2)", "f(_)"):
            with self.subTest(term):
                control = Control(Library(), ["0"])
                control.parse_string(
                    f"f(1) := 1. f(2) := 2. a({term},{term}). #show a/2."
                )
                control.ground()
                models = [model.to_str(ordered=True) for model in control.solve()]
                self.assertEqual(models, ["a(1,1) a(1,2) a(2,1) a(2,2)"])

    def test_number_of_ground_rules(self):
        """The number of ground rules is linear in the number of values."""
        base = (
            "s(1..3). d(1..20). f(S) := #some{ V : d(V) } :- s(S). { r(V) } :- d(V). "
        )
        for rule in (
            "a(S) :- s(S), r(f(S)), f(S) > 3, f(S) < 18.",
            "{ a(f(S),V) : d(V) } :- s(S), r(f(S)).",
        ):
            with self.subTest(rule):
                control = Control(Library(), ["1", "--stats=2"])
                control.parse_string(base + rule)
                control.ground()
                next(iter(control.solve()))
                program = control.clingo_control.stats["problem"]["lp"]
                self.assertLess(program["rules"].value, 3 * 20 * 40)


if __name__ == "__main__":
    unittest.main()
