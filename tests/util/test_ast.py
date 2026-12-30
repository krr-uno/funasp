from itertools import chain
import unittest

from clingo_funasp import ast
from clingo_funasp.core import Location, Position, Library
from clingo_funasp.symbol import Symbol, SymbolType, parse_term, parse_term

from funasp import core
from funasp.ast import parse_string
from funasp.util.ast import (
    ParsingException,
    SyntacticError,
)
from funasp.ast._rewritings.collectors import collect_variables
from funasp.util import ast as util_ast

def dummy_location(lib: Library) -> Location:
    """Return a dummy location created with the given library."""
    return Location(Position(lib, "<test>", 1, 1), Position(lib, "<test>", 1, 1))


def parse_symbolic_term(lib, term_str):
    """Parse a symbolic term from a string."""
    term = parse_term(lib, term_str)
    return ast.terms.TermSymbolic(lib, dummy_location(lib), term)


class TestVariableManager(unittest.TestCase):
    """Tests VariableCollector and FreshVariableGenerator."""

    def setUp(self):
        """Set up test fixtures for each test."""
        self.lib = Library()
        self.loc = Location(
            Position(self.lib, "<stdin>", 1, 1),
            Position(self.lib, "<stdin>", 1, 1),
        )
        self.ast = ast

    def parse_program(self, program: str):
        """Parse program."""
        stmts = []
        self.ast.parse_string(self.lib, program, stmts.append)
        return stmts

    # VariableCollector tests

    # FreshVariableGenerator tests

    def test_fresh_variable_simple_and_numbered(self):
        """Test fresh variable simple and numbered."""
        gen = util_ast.FreshVariableGenerator({"X"})
        v1 = gen.fresh_variable(self.lib, self.loc, name="X")
        v2 = gen.fresh_variable(self.lib, self.loc, name="X")
        v3 = gen.fresh_variable(self.lib, self.loc, name="Z")

        self.assertEqual(v1.name, "X2")
        self.assertEqual(v2.name, "X3")
        self.assertEqual(v3.name, "Z")

    def test_fresh_variable_with_empty_used(self):
        """Test fresh variable with empty used."""
        gen = util_ast.FreshVariableGenerator()
        v = gen.fresh_variable(self.lib, self.loc, name="Y")
        self.assertEqual(v.name, "Y")

    def test_is_number(self):
        """An interval over numbers is not a number."""
        for text, expected in {
            "1": True,
            "-1+2": True,
            "1/2": False,
            "1..2": False,
            "1+(1..2)": False,
            "a": False,
        }.items():
            with self.subTest(text):
                term = ast.parse_term(self.lib, text)
                self.assertEqual(util_ast.is_number(term), expected)

    def test_generator_isolated_instances(self):
        """Test generator isolated instances."""
        gen1 = util_ast.FreshVariableGenerator({"X"})
        gen2 = util_ast.FreshVariableGenerator({"Y"})

        v1 = gen1.fresh_variable(self.lib, self.loc, "X")
        v2 = gen2.fresh_variable(self.lib, self.loc, "Y")

        self.assertTrue(v1.name.startswith("X2"))
        self.assertTrue(v2.name.startswith("Y2"))

    # VariableCollector and FreshVariableGenerator integration tests

    def test_pipeline_basic_program(self):
        """Collector should feed into generator with proper fresh variables."""
        stmts = self.parse_program("p(X,Y). q(Z).")
        used = set(chain.from_iterable(collect_variables(stmt) for stmt in stmts))
        self.assertEqual(used, {"X", "Y", "Z"})

        gen = util_ast.FreshVariableGenerator(used)
        v1 = gen.fresh_variable(self.lib, self.loc, "X")
        v2 = gen.fresh_variable(self.lib, self.loc, "Y")
        v3 = gen.fresh_variable(self.lib, self.loc, "W")

        self.assertEqual(v1.name, "X2")
        self.assertEqual(v2.name, "Y2")
        self.assertEqual(v3.name, "W")

    def test_pipeline_multiple_rules(self):
        """Variables across multiple rules should all be collected and respected."""
        stmts = self.parse_program("p(A). q(B,C). r(D,E,F).")
        used = set(chain.from_iterable(collect_variables(stmt) for stmt in stmts))
        self.assertEqual(used, {"A", "B", "C", "D", "E", "F"})

        gen = util_ast.FreshVariableGenerator(used)
        v1 = gen.fresh_variable(self.lib, self.loc, "A")
        v2 = gen.fresh_variable(self.lib, self.loc, "C")
        v3 = gen.fresh_variable(self.lib, self.loc, "G")

        self.assertEqual(v1.name, "A2")
        self.assertEqual(v2.name, "C2")
        self.assertEqual(v3.name, "G")


class TestParseString(unittest.TestCase):
    """Tests for funasp.ast.parse_string."""

    def setUp(self):
        """Set up test fixtures for each test."""
        self.lib = core.Library()

    def assertCorrectParsing(self, program):
        """Assert correct parsing."""
        statements = [s.original for s in parse_string(self.lib, program)]
        statements = statements[1:]
        lines = program.strip().splitlines()
        lines = [sl for line in lines if (sl := line.strip())]
        self.assertEqual(list(map(str, statements)), lines)
        for stmt in statements:
            self.assertIsInstance(stmt, ast.statements.StatementRule)

    def test_parse_string_correct(self):
        """Test parse string correct."""
        self.assertCorrectParsing("""
            a :- b.
            b :- not c.
            c :- c.
            f=1 :- g=h.
            f=1 :- not g=h.
        """)

    def assertParsingException(self, program, expected_errors):
        """Assert parsing exception."""
        with self.assertRaises(ParsingException) as cm:
            parse_string(self.lib, program)
        self.assertEqual(cm.exception.errors, expected_errors)

    def test_parse_string_errors(self):
        """Test parse string errors."""
        self.assertParsingException(
            """\
            a :- b.
            c
            d.
            """,
            [
                SyntacticError(
                    location=Location(
                        Position(self.lib.library, "<string>", 3, 13),
                        Position(self.lib.library, "<string>", 3, 14),
                    ),
                    message="expected one of ':-' '.' but got <identifier>",
                    information=None,
                )
            ],
        )

        self.assertParsingException(
            """\
            a :- b.
            c d.
            """,
            [
                SyntacticError(
                    location=Location(
                        Position(self.lib.library, "<string>", 2, 15),
                        Position(self.lib.library, "<string>", 2, 16),
                    ),
                    message="expected one of ':-' '.' but got <identifier>",
                    information=None,
                )
            ],
        )

        self.assertParsingException(
            """\
            a :- b.
            c d.
            e
            f.
            """,
            [
                SyntacticError(
                    location=Location(
                        Position(self.lib.library, "<string>", 2, 15),
                        Position(self.lib.library, "<string>", 2, 16),
                    ),
                    message="expected one of ':-' '.' but got <identifier>",
                    information=None,
                ),
                SyntacticError(
                    location=Location(
                        Position(self.lib.library, "<string>", 4, 13),
                        Position(self.lib.library, "<string>", 4, 14),
                    ),
                    message="expected one of ':-' '.' but got <identifier>",
                    information=None,
                ),
            ],
        )


class TestFunctionArguments(unittest.TestCase):
    """Tests for the function_arguments helper."""

    def setUp(self):
        """Set up test fixtures for each test."""
        self.lib = Library()

    def test_term_tuple(self):
        """A term tuple has an empty name and its arguments."""
        position = Position(self.lib, "<test>", 1, 1)
        location = Location(position, position)
        terms = [
            ast.terms.TermVariable(self.lib, location, "X"),
            ast.terms.TermVariable(self.lib, location, "Y"),
        ]
        tuple_term = ast.terms.TermTuple(
            self.lib, location, [ast.terms.ArgumentTuple(self.lib, terms)]
        )
        name, arguments = util_ast.function_arguments(tuple_term)
        self.assertEqual(name, "")
        self.assertEqual([str(a) for a in arguments], ["X", "Y"])


class TestSymbolSignature(unittest.TestCase):
    """Tests for the SymbolSignature type."""

    def test_str(self):
        """The string form is name/arity."""
        from funasp.ast._rewritings.types import SymbolSignature

        self.assertEqual(str(SymbolSignature("f", 2)), "f/2")
