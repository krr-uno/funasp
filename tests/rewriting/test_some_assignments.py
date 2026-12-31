"""
Unit tests for
``funasp.ast._rewritings.some_assignments.rewrite_some_assignments``.

The function rewrites the parser's ``FS``-marked ``#some`` head aggregate into
a choice with a count guard. Pools are expanded before.
"""

import unittest

from funasp.ast import RewriteContext, parse_string
from funasp.ast._rewritings.pools import expand_pools
from funasp.ast._rewritings.some_assignments import (
    bind_some_arguments,
    rewrite_some_assignments,
)
from funasp.ast._rewritings.types import SymbolSignature
from funasp.core import Library


class TestRewriteSomeAssignments(unittest.TestCase):
    def setUp(self):
        """Set up test fixtures for each test."""
        self.lib = Library()

    def rewrite(self, code: str) -> list[str]:
        """Parse a program and rewrite each statement (skipping the base directive)."""
        context = RewriteContext(self.lib, "F")
        statements = parse_string(self.lib, code)
        result: list[str] = []
        for statement in statements[1:]:
            result.extend(
                str(rewrite_some_assignments(context, new))
                for new in expand_pools(context, statement.original)
            )
        return result

    def test_single_pool_returns_one_statement(self):
        """An unpooled left term yields a single choice statement."""
        self.assertEqual(
            self.rewrite("f(a) := #some{X : p(X)}."),
            ["{ Ff(a,X): p(X) } = 1 :- #count { X: p(X) } >= 1."],
        )

    def test_multiple_pools_return_one_statement_each(self):
        """A pooled left term yields one choice statement per pool entry."""
        self.assertEqual(
            self.rewrite("f(a;b) := #some{X : p(X)}."),
            [
                "{ Ff(a,X): p(X) } = 1 :- #count { X: p(X) } >= 1.",
                "{ Ff(b,X): p(X) } = 1 :- #count { X: p(X) } >= 1.",
            ],
        )

    def bind(self, code: str, *functions: SymbolSignature) -> list[str]:
        """Rewrite a program and bind the arguments of its assignments."""
        context = RewriteContext(self.lib, "F")
        context.intensional_functions |= {*functions}
        return [
            str(bind_some_arguments(context, rewrite_some_assignments(context, new)))
            for statement in parse_string(self.lib, code)[1:]
            for new in expand_pools(context, statement.original)
        ]

    def test_bind_some_arguments(self):
        """Arguments that may not have exactly one value are moved to the body."""
        cases = {
            "f((1;3)*2,X) := #some{a} :- p(X).": [
                "{ Ff(ARG,X,a) } = 1 :- ARG=1*2; #count { a } >= 1; p(X).",
                "{ Ff(ARG,X,a) } = 1 :- ARG=3*2; #count { a } >= 1; p(X).",
            ],
            "f(1..2,g((1;3));7) := #some{a}.": [
                "{ Ff(ARG,g(1),a) } = 1 :- ARG=1..2; #count { a } >= 1.",
                "{ Ff(ARG,g(3),a) } = 1 :- ARG=1..2; #count { a } >= 1.",
                "{ Ff(7,a) } = 1 :- #count { a } >= 1.",
            ],
            "f(1..ARG) := #some{a} :- p(ARG).": [
                "{ Ff(ARG2,a) } = 1 :- ARG2=1..ARG; #count { a } >= 1; p(ARG)."
            ],
            "f(X+1,X) := #some{a;b} :- p(X).": [
                "{ Ff(ARG,X,a); Ff(ARG,X,b) } = 1 :- "
                "ARG=X+1; #count { a; b } >= 1; p(X)."
            ],
            "f(g(-X)) := #some{a} :- p(X).": [
                "{ Ff(ARG,a) } = 1 :- ARG=g(-X); #count { a } >= 1; p(X)."
            ],
            "f(@g(X)) := #some{a} :- p(X).": [
                "{ Ff(ARG,a) } = 1 :- ARG=@g(X); #count { a } >= 1; p(X)."
            ],
            "f(h(X),(c,d)) := #some{a} :- p(X).": [
                "{ Ff(ARG,ARG2,a) } = 1 :- "
                "ARG=h(X); ARG2=(c,d); #count { a } >= 1; p(X)."
            ],
            "f(X) := #some{Y : p(X,Y)}.": [
                "{ Ff(X,Y): p(X,Y) } = 1 :- X=X; #count { Y: p(X,Y) } >= 1."
            ],
            "f(g(X),(X,d),1) := #some{a} :- p(X).": [
                "{ Ff(g(X),(X,d),1,a) } = 1 :- #count { a } >= 1; p(X)."
            ],
        }
        functions = (SymbolSignature("h", 1), SymbolSignature("c", 0))
        for code, expected in cases.items():
            with self.subTest(code):
                self.assertEqual(self.bind(code, *functions), expected)

    def test_non_some_statement_passes_through(self):
        """A statement that is not a ``#some`` assignment is returned unchanged."""
        self.assertEqual(self.rewrite("p(X) :- q(X)."), ["p(X) :- q(X)."])
