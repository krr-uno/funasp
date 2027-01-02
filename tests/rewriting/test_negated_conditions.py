"""Tests for negated condition literals over intensional functions."""

import re
import textwrap
import unittest

from clingo_funasp.symbol import Number

from funasp.ast import RewriteContext, parse_string
from funasp.ast._rewritings.negated_conditions import lift_negated_conditions
from funasp.control import Control
from funasp.core import Library

# f(3) is undefined.
FACTS = "q(1..3). f(1) := 1. f(2) := 2. g := 1. p(1)."

# Each literal with the values of X in q(X) for which it holds.
LITERALS = {
    "not p(f(X))": {2, 3},
    "not p(f(f(X)))": {2, 3},
    "not p(f(X)-1)": {1, 3},
    "not f(X) = 1": {2, 3},
    "not 1 = f(X)": {2, 3},
    "not f(X) = g": {2, 3},
    "not f(X) != 1": {1, 3},
    "not f(X) < 2": {2, 3},
    "not f(X)+0 = 1": {2, 3},
    "not f(X) = _": {3},
    "not not p(f(X))": {1},
    "not not f(X) != 1": {2},
}

# Programs that derive s(X) if the literal holds for X. The name of the
# variable is fixed by an equality where it is local.
POSITIONS = {
    "body": "s(X) :- q(X), LIT.",
    "body aggregate": "s(Y) :- q(Y), 1 <= #count{ X : q(X), X=Y, LIT }.",
    "body set aggregate": "s(Y) :- q(Y), 1 <= { q(X) : q(X), X=Y, LIT }.",
    "conditional literal": """
        t(Y) :- q(Y), #false : q(X), X=Y, LIT.
        s(Y) :- q(Y), not t(Y).
        """,
    "choice": "3 { s(X) : q(X), LIT; t(X) : q(X), not s(X) } 3.",
    "head aggregate": """
        3 = #count{ X : s(X) : q(X), LIT; X : t(X) : q(X), not s(X) }.
        """,
    "assignment aggregate": "h(Y) := #count{ X : q(X), X=Y, LIT } :- q(Y). s(Y) :- h(Y)=1.",
}


class TestNegatedConditions(unittest.TestCase):
    def setUp(self):
        """Set up test fixtures for each test."""
        self.library = Library()
        self.maxDiff = None

    def control(self, program: str, prefix: str = "F") -> Control:
        """Return a control with the parsed program."""
        control = Control(self.library, ["0"], prefix)
        control.parse_string(program)
        return control

    def models(self, program: str) -> list[str]:
        """Return the models of the program."""
        control = self.control(program)
        control.ground()
        return [str(model) for model in control.solve()]

    def assertRewritten(self, program: str, expected: str):
        """Assert that the program is rewritten as expected."""
        rewritten = self.control(program).get_rewritten_program()
        lines = [line.strip() for line in rewritten.splitlines()]
        # Leave out the uniqueness constraints.
        lines = [line for line in lines if "{ V: F" not in line]
        self.assertEqual(
            "\n".join(lines), "#program base.\n" + textwrap.dedent(expected).strip()
        )

    def test_values(self):
        """Negated literals hold for undefined functions in all conditions."""
        for position, rule in POSITIONS.items():
            for literal, expected in LITERALS.items():
                with self.subTest(position=position, literal=literal):
                    program = f"{FACTS} {rule.replace('LIT', literal)}"
                    control = self.control(program)
                    control.ground()
                    brave: set[int] = set()
                    for model in control.solve():
                        brave.update(
                            symbol.arguments[0].number
                            for symbol in model.predicate_symbols(atoms=True)
                            if symbol.name == "s"
                        )
                    self.assertEqual(brave, expected)

    def test_optimization(self):
        """Optimization statements and weak constraints use the same semantics."""
        for literal, expected in LITERALS.items():
            statements = [
                f"#minimize{{ 1,X : q(X), {literal} }}.",
                f":~ q(X), {literal}. [1,X]",
            ]
            for statement in statements:
                with self.subTest(statement):
                    control = self.control(f"{FACTS} {statement}")
                    control.ground()
                    costs = [tuple(m.clingo_model.cost) for m in control.solve()]
                    self.assertEqual(costs[-1], (len(expected),))

    def test_variables_bound_by_functions(self):
        """
        Functions in heads and bounds bind the variables of auxiliary rules.

        For instance, ``X`` in ``s(f(X)) :- 0 = #count{ Y : q(Y), not p(X+1) }.`` is bound by ``f(X)``.
        Each case has a program, its rewriting and its answer sets. In rewritten
        programs, ``*`` stands for an anonymous variable.
        """
        facts = "q(1). p(2). f(1) := 5. g(5) := 1. h(1,1) := 4."
        rewritten_facts = """
            q(1).
            p(2).
            Ff(1,5).
            MDF_f(1).
            Fg(5,1).
            MDF_g(5).
            Fh(1,1,4).
            MDF_h(1,1).
            """
        cases = {
            "function in the head": (
                "s(f(X)) :- 0 = #count{ Y : q(Y), not p(X+1) }.",
                """
                s(FUN) :- Ff(X,FUN); 0 = #count { Y: q(Y), not AUX1(X) }.
                AUX1(X) :- p(1*X+1); Ff(X,*).
                """,
                ["s(5)"],
            ),
            "nested functions in the head": (
                "s(g(f(X))) :- 0 = #count{ Y : q(Y), not p(X+1) }.",
                """
                s(FUN2) :- Ff(X,FUN); Fg(FUN,FUN2); 0 = #count { Y: q(Y), not AUX1(X) }.
                AUX1(X) :- p(1*X+1); Ff(X,*).
                """,
                ["s(1)"],
            ),
            "function in the head and negated condition": (
                "s(f(X)) :- 0 = #count{ Y : q(Y), not p(X+Y) }.",
                """
                s(FUN) :- Ff(X,FUN); 0 = #count { Y: q(Y), not AUX1(X,Y) }.
                AUX1(X,Y) :- p(1*__A_0+0); q(Y); Ff(X,*); __A_0=X+Y.
                """,
                ["s(5)"],
            ),
            "argument and value of an assignment": (
                "k(f(X)) := g(f(X)) :- 0 = #count{ Y : q(Y), not p(X+1) }.",
                """
                AUX2(FUN) :- Ff(X,FUN); 0 = #count { Y: q(Y), not AUX1(X) }.
                Fk(FUN,FUN3) :- AUX2(FUN); Fg(FUN,FUN3).
                MDF_k(FUN) :- AUX2(FUN).
                AUX1(X) :- p(1*X+1); Ff(X,*).
                """,
                ["k(5)=1"],
            ),
            "function in a bound and an element": (
                "s :- not #count{ f(X),Y : h(X,Y) = Y } <= f(X), q(X).",
                """
                s :- q(X); not AUX1(X).
                AUX1(X) :- q(X); Ff(X,FUN2); #count { FUN2,Y: Fh(X,Y,Y) } <= FUN2.
                """,
                [""],
            ),
            "bound of a body aggregate": (
                "s(X) :- f(X) > #count{ Y : q(Y), not p(X+Y) }.",
                """
                s(X) :- Ff(X,FUN); FUN > #count { Y: q(Y), not AUX1(X,Y) }.
                AUX1(X,Y) :- p(1*__A_0+0); q(Y); Ff(X,*); __A_0=X+Y.
                """,
                ["s(1)"],
            ),
            "bound of a choice": (
                "{ s(X) : not p(X+3) } g(X).",
                """
                #count { 0,s(X): s(X): not AUX1(X) } <= FUN :- Fg(X,FUN).
                AUX1(X) :- p(1*X+3); Fg(X,*).
                """,
                ["", "s(5)"],
            ),
            "weak constraint": (
                "{ s(2) }. :~ 0 = #count{ Y : q(Y), not p(X+1) }; s(2). [f(X)] :~ not s(2). [6]",
                """
                #count { 0,s(2): s(2) }.
                :~ s(2); Ff(X,FUN); 0 = #count { Y: q(Y), not AUX1(X) }. [FUN]
                AUX1(X) :- p(1*X+1); Ff(X,*).
                :~ not s(2). [6]
                """,
                ["", "s(2)"],
            ),
            "variable assigned by an aggregate": (
                "s(h(X,N)) :- N = #count{ Y : q(Y) }, 0 = #count{ Y : q(Y), not p(X+N) }.",
                """
                s(FUN) :- AUX1(N); Fh(X,N,FUN); 0 = #count { Y: q(Y), not AUX2(N,X) }.
                AUX1(N) :- N = #count { Y: q(Y) }.
                AUX2(N,X) :- p(1*__A_0+0); Fh(X,N,*); AUX1(N); __A_0=X+N.
                """,
                ["s(4)"],
            ),
        }
        for name, (program, rewritten, models) in cases.items():
            with self.subTest(name):
                self.library = Library()  # Restart the numbering of AUX.
                self.assertRewritten(
                    f"{facts} {program}",
                    textwrap.dedent(rewritten_facts).rstrip()
                    + textwrap.dedent(rewritten),
                )
                self.assertCountEqual(
                    self.models(f"{facts} {program} #show s/1. #show k\\1."), models
                )

    def test_variables_bound_by_functions_in_directives(self):
        """Functions in the terms of directives bind the variables of auxiliary rules."""
        cases = {
            "#show s(f(X)) : 0 = #count{ Y : q(Y), not p(X+1) }.": "#show s(FUN): Ff(X,FUN);",
            "#show f(X) : 0 = #count{ Y : q(Y), not p(X+1) }.": "#show FUN: Ff(X,FUN);",
            "#external s(f(X)) : 0 = #count{ Y : q(Y), not p(X+1) }.": "#external s(FUN): Ff(X,FUN);",
            "#edge (f(X),5) : 0 = #count{ Y : q(Y), not p(X+1) }.": "#edge (FUN,5): Ff(X,FUN);",
        }
        for directive, rewritten in cases.items():
            with self.subTest(directive):
                self.library = Library()  # Restart the numbering of AUX.
                program = self.control(f"f(1) := 5. {directive}")
                self.assertIn(
                    rewritten + " 0 = #count { Y: q(Y), not AUX1(X) }.",
                    program.get_rewritten_program() or "",
                )
                self.assertIn(
                    "AUX1(X) :- p(1*X+1); Ff(X,*).",
                    program.get_rewritten_program() or "",
                )

    def test_rewriting(self):
        """The literal is replaced by an auxiliary atom over its variables."""
        self.assertRewritten(
            "f(1) := 2. n := #count{ X : q(X,Y), not p(f(X),_), not r(X) }.",
            """
            Ff(1,2).
            MDF_f(1).
            Fn(W) :- W = #count { X: q(X,*), not AUX1(X), not r(X) }.
            MDF_n.
            AUX1(X) :- p(FUN,*); Ff(X,FUN).
            """,
        )

    def test_without_functions(self):
        """Literals without functions that may be undefined are not lifted."""
        self.assertRewritten(
            "s(N) :- N = #count{ X : q(X), not p(X), not p(-1-2), not X = 1 }.",
            "s(N) :- N = #count { X: q(X), not p(-3), not p(X), X!=1 }.",
        )
        self.assertRewritten(
            "s(N) :- N = #count{ X : q(X), not not p(X+1) }.",
            "s(N) :- N = #count { X: q(X), not not p(1*X+1) }.",
        )

    def test_arithmetic(self):
        """Negated literals hold for undefined arithmetic terms in all conditions."""
        facts = "q(1..3). q(a). f(1) := 1. f(2) := b. p(1). p(2)."
        literals = {
            "not p(X+1)": {"2", "3", "a"},
            "not p(-X)": {"1", "2", "3", "a"},
            "not p(|X|)": {"3", "a"},
            "not p(2/(X-1))": {"1", "a"},
            "not X+1 = 2": {"2", "3", "a"},
            "not X+1 != 2": {"1", "a"},
            "not p(f(X)+1)": {"2", "3", "a"},
            "not p(f(1)+X)": {"2", "3", "a"},
            "not p(f(X+1))": {"1", "2", "3", "a"},
            "not f(X) = X+0": {"2", "3", "a"},
        }
        for position, rule in POSITIONS.items():
            if position in ("choice", "head aggregate"):
                rule = rule.replace("3", "4")
            for literal, expected in literals.items():
                with self.subTest(position=position, literal=literal):
                    program = f"{facts} {rule.replace('LIT', literal)} #show s/1."
                    models = self.models(program)
                    self.assertTrue(models)
                    values = set(re.findall(r"s\((\w+)\)", " ".join(models)))
                    self.assertEqual(values, expected)

    def test_conditional_literals(self):
        """Undefined functions and arithmetic in main literals are ignored as in clingo."""
        for literal, facts, fails in (
            ("p(f(X))", "f(1) := 2.", "f(1) := 5."),
            ("f(X) != 5", "f(1) := 2.", "f(1) := 5."),
            ("f(X) = 2", "f(1) := 2.", "f(1) := 5."),
            ("2 = f(X)", "f(1) := 2.", "f(1) := 5."),
            ("not not f(X) = 2", "f(1) := 2.", "f(1) := 5."),
            ("p(X+1)", "q(a).", "q(4)."),
            ("not not p(X+1)", "q(a).", "q(4)."),
            ("X+1 != 5", "q(a).", "q(4)."),
            ("p(6/(X+1))", "q(-1).", "q(0)."),
            ("p(|X|+1)", "q(a).", "q(4)."),
            ("p(X+(1;2))", "q(a).", "q(3)."),
            ("p(X..4)", "q(a). q(5).", "q(0)."),
            ("p((X;2)+n)", "q(a).", "q(4)."),
            ("p(f(X)+1)", "f(1) := 2. f(2) := a.", "f(1) := 5."),
            ("p(f(X)..3)", "f(1) := 2. f(2) := a.", "f(1) := 0."),
            ("f(X+1) = 2", "f(2) := 2. q(a).", "f(2) := 5."),
        ):
            for program, expected in ((facts, "ok"), (fails, "")):
                with self.subTest(literal=literal, facts=program):
                    models = self.models(
                        "#const n=1. q(1..2). p(1..4). f(0) := 0. "
                        f"{program} ok :- {literal} : q(X). #show ok/0."
                    )
                    self.assertEqual(models, [expected])

    def test_conditional_literals_defined(self):
        """The test whether a function is defined fails if it is undefined."""
        for literal in ("f(X) = _", "_ = f(X)", "not not f(X) = _"):
            for facts, expected in (
                ("f(1) := 2.", ""),
                ("f(1) := 2. f(2) := a.", "ok"),
            ):
                with self.subTest(literal=literal, facts=facts):
                    models = self.models(
                        f"q(1..2). {facts} ok :- {literal} : q(X). #show ok/0."
                    )
                    self.assertEqual(models, [expected])

    def test_conditional_literals_rewriting(self):
        """Arithmetic in a main literal is left to clingo."""
        self.assertRewritten(
            "a(Y) :- r(Y), p(X+Y) : q(X).",
            "a(Y) :- r(Y); p(1*__A_0+0): q(X), __A_0=X+Y.",
        )

    def test_theory_atoms(self):
        """Theory atoms are left unchanged."""
        statements = parse_string(self.library, "a :- &t(1) { }.")
        context = RewriteContext(self.library, "F")
        rewritten = lift_negated_conditions(context, statements[1].original)
        self.assertEqual(list(map(str, rewritten)), ["a :- &t(1)."])

    def test_partial_operations(self):
        """Operations that may be undefined for numbers are lifted."""
        self.assertEqual(
            self.models("s(N) :- N = #count{ 1 : not p(1/0) }. p(1). #show s/1."),
            ["s(1)"],
        )

    def test_arithmetic_in_optimization(self):
        """Undefined arithmetic is handled alike in all optimization statements."""
        for statement in (
            ":~ q(X), not p(X+1). [1,X]",
            "#minimize{ 1,X : q(X), not p(X+1) }.",
        ):
            with self.subTest(statement=statement):
                control = self.control(f"q(1..2). q(a). p(2). {statement}")
                control.ground()
                self.assertEqual(
                    [tuple(m.clingo_model.cost) for m in control.solve()], [(2,)]
                )

    def test_arithmetic_in_set_aggregates(self):
        """Comparisons count by variables, and atoms with undefined terms are skipped."""
        for element, expected in (("not X+1 = 2", 2), ("not p(X+1)", 1)):
            with self.subTest(element=element):
                self.assertEqual(
                    self.models(
                        "q(1..2). q(a). p(2). "
                        f"s(N) :- N = {{ {element} : q(X) }}. #show s/1."
                    ),
                    [f"s({expected})"],
                )

    def test_arithmetic_in_disjunctions(self):
        """Negated literals over arithmetic terms are lifted in disjunctive heads."""
        self.assertRewritten(
            "a ; not p(X+1) :- q(X).",
            """
            a :- q(X); not not AUX1(X).
            AUX1(X) :- p(1*X+1); q(X).
            """,
        )
        self.assertRewritten(
            "s(X) : q(X), not p(X+1); a.",
            """
            s(X): q(X), not AUX2(X); a.
            AUX2(X) :- p(1*X+1); q(X).
            """,
        )

    def test_comparisons_with_conditional_heads(self):
        """A literal that becomes an auxiliary atom gets the literals that bind it."""
        self.assertRewritten(
            "f(1) := 1. r(X) : q(X). a(Y) :- q(Y), not f(X) < Y.",
            """
            Ff(1,1).
            MDF_f(1).
            r(X): q(X).
            a(Y) :- q(Y); not AUX1(Y).
            AUX1(Y) :- Ff(*,FUN); q(Y); FUN<Y.
            """,
        )

    def test_unbound_variables(self):
        """Variables that the literal does not bind are bound by its context."""
        self.assertRewritten(
            "f(1) := 2. s(Y) :- r(Y), not t(Y), 1 <= #count{ X : q(X), not f(X) < Y }.",
            """
            Ff(1,2).
            MDF_f(1).
            s(Y) :- r(Y); not t(Y); 1 <= #count { X: q(X), not AUX1(X,Y) }.
            AUX1(X,Y) :- q(X); r(Y); Ff(X,FUN); FUN<Y.
            """,
        )

    def test_assigned_variables(self):
        """Variables assigned by other aggregates are bound by a separate rule.

        The variable X is local to both aggregates.
        """
        rule = """
            s(K,M) :- K = #count{ X : r(X) }, r(Y), Y > 1,
                      M = #count{ X : q(X), not f(X) < K }.
            """
        self.assertRewritten(
            "f(1) := 1." + rule,
            """
            Ff(1,1).
            MDF_f(1).
            s(K,M) :- AUX1(K); r(Y); Y>1; M = #count { X: q(X), not AUX2(K,X) }.
            AUX1(K) :- K = #count { X: r(X) }.
            AUX2(K,X) :- q(X); AUX1(K); Ff(X,FUN); FUN<K.
            """,
        )
        self.assertEqual(
            self.models(f"{FACTS} r(1..2). {rule} #show s/2."),
            ["s(2,2)"],
        )

    def test_unrelated_literals(self):
        """Auxiliary rules only contain literals that restrict their variables."""
        cases = {
            "join over other variables": (
                "a(X) :- t(X), e(U,V), e(V,U), 0 < U, b, not p(X..X+1).",
                """
                a(X) :- t(X); e(U,V); e(V,U); b; 0<U; not AUX1(X).
                AUX1(X) :- t(X); p(Y): Y=X..X+1; __A_1=X..X+1; __A_0=(1*__A_1+0,).
                """,
            ),
            "atoms over the same variable": (
                "a(X) :- t(X), e(X,U), U < 5, X < 9, e(U,V), not p(X..X+1).",
                """
                a(X) :- t(X); e(X,U); e(U,*); U<5; X<9; not AUX1(X).
                AUX1(X) :- t(X); e(X,U); p(Y): Y=X..X+1, Y<=9; U<5; X<9; __A_1=X..X+1; __A_0=(1*__A_1+0,); __A_1<=9.
                """,
            ),
            "bound by equations": (
                "a(X) :- X = U*2, U = V*2, t(V), t(W), not p(X..X+1).",
                """
                a(4*V+0) :- t(V); t(*); not AUX1(4*V+0).
                AUX1(4*V+0) :- t(V); p(Y): Y=4*V..4*V+1; __A_1=4*V..4*V+1; __A_0=(1*__A_1+0,).
                """,
            ),
            "aggregate over a bound variable": (
                "a(X) :- t(X), X = #count{ Y : q(Y) }, not p(X..X+1).",
                """
                a(X) :- t(X); X = #count { Y: q(Y) }; not AUX1(X).
                AUX1(X) :- t(X); p(Y): Y=X..X+1; __A_1=X..X+1; __A_0=(1*__A_1+0,).
                """,
            ),
        }
        for name, (program, rewritten) in cases.items():
            with self.subTest(name):
                self.library = Library()  # Restart the numbering of AUX.
                self.assertRewritten(program, rewritten)

    def test_joined_literals(self):
        """Literals that would be copied are joined once if this pays off."""
        interval = "p(Y): Y={0}; __A_{2}={0}; __A_{1}=(1*__A_{2}+0,)."
        renamed = interval.replace("Y", "Y2")
        cases = {
            "shared variable that is left out": (
                "a(X,Z) :- e(X,Y), g(Y,Z), not p(X..Z), not p(Z..X).",
                f"""
                a(X,Z) :- AUX1(X,Z); not AUX2(X,Z); not AUX3(X,Z).
                AUX1(X,Z) :- e(X,Y); g(Y,Z).
                AUX2(X,Z) :- AUX1(X,Z); {interval.format("X..Z", 0, 1)}
                AUX3(X,Z) :- AUX1(X,Z); {interval.format("Z..X", 2, 3)}
                """,
            ),
            "two literals over needed variables": (
                "a(X,Y,Z) :- e(X,Y), g(Y,Z), not p(X..Z).",
                f"""
                a(X,Y,Z) :- e(X,Y); g(Y,Z); not AUX1(X,Z).
                AUX1(X,Z) :- e(X,Y); g(Y,Z); {renamed.format("X..Z", 0, 1)}
                """,
            ),
            "three literals over needed variables": (
                "a(X,Y,Z) :- e(X,Y), g(Y,Z), e(Z,X), not p(X..Z).",
                f"""
                a(X,Y,Z) :- AUX1(X,Y,Z); not AUX2(X,Z).
                AUX1(X,Y,Z) :- e(X,Y); g(Y,Z); e(Z,X).
                AUX2(X,Z) :- AUX1(X,*,Z); {renamed.format("X..Z", 0, 1)}
                """,
            ),
            "fewer literals after more": (
                "a(X,Z) :- e(X,Y), g(Y,Z), h(Z,V), not p(X..Z), not p(X..Y).",
                f"""
                a(X,Z) :- AUX1(X,Y,Z); not AUX2(X,Z); not AUX3(X,Y).
                AUX1(X,Y,Z) :- e(X,Y); g(Y,Z); h(Z,*).
                AUX2(X,Z) :- AUX1(X,*,Z); {renamed.format("X..Z", 0, 1)}
                AUX3(X,Y) :- AUX1(X,Y,*); {renamed.format("X..Y", 2, 3)}
                """,
            ),
            "more literals after fewer": (
                "a(X) :- e(X,Y), g(X,Y), h(X,Z), c(Z), not p(X..1), not p(X..Z).",
                f"""
                a(X) :- AUX3(X,Z); not AUX2(X); not AUX4(X,Z).
                AUX1(X,Z) :- e(X,Y); g(X,Y); h(X,Z).
                AUX2(X) :- AUX1(X,*); p(Y): Y=X..1; __A_1=X..1; X<=1; __A_0=(1*__A_1+0,).
                AUX3(X,Z) :- e(X,Y); g(X,Y); h(X,Z); c(Z).
                AUX4(X,Z) :- AUX3(X,Z); {interval.format("X..Z", 2, 3)}
                """,
            ),
            "partly the same literals": (
                "a(X,Z) :- e(X,Y), g(Y,Z), h(Z,W), c(W), not p(X..Z), not p(Z..W).",
                f"""
                a(X,Z) :- AUX1(X,Z); h(Z,W); c(W); not AUX2(X,Z); not AUX3(W,Z).
                AUX1(X,Z) :- e(X,Y); g(Y,Z).
                AUX2(X,Z) :- h(Z,*); AUX1(X,Z); {interval.format("X..Z", 0, 1)}
                AUX3(W,Z) :- g(*,Z); h(Z,W); c(W); {renamed.format("Z..W", 2, 3)}
                """,
            ),
            "overlapping literals": (
                "a :- d(X), s(X), h(X,W), c(W), t(W), not p(X..1), not p(W..1).",
                """
                a :- AUX1(W,X); c(W); t(W); not AUX2(X); not AUX3(W).
                AUX1(W,X) :- d(X); s(X); h(X,W).
                AUX2(X) :- AUX1(*,X); p(Y): Y=X..1; __A_1=X..1; X<=1; __A_0=(1*__A_1+0,).
                AUX3(W) :- h(*,W); c(W); t(W); p(Y): Y=W..1; __A_3=W..1; W<=1; __A_2=(1*__A_3+0,).
                """,
            ),
            "independent variables": (
                "a(X,Y,Z) :- d(X), e(X,Y), g(X,Z), h(Y,Z), not p(X..1).",
                """
                a(X,Y,Z) :- d(X); e(X,Y); g(X,Z); h(Y,Z); not AUX1(X).
                AUX1(X) :- d(X); e(X,*); g(X,*); p(Y2): Y2=X..1; __A_1=X..1; X<=1; __A_0=(1*__A_1+0,).
                """,
            ),
            "aggregate and condition": (
                "a :- e(X,Y), g(Y,Z), 1 = #count{ A : q(A,Z), not p(A..X+Z) }.",
                f"""
                a :- AUX1(X,Z); 1 = #count {{ A: q(A,Z), not AUX2(A,X,Z) }}.
                AUX1(X,Z) :- e(X,Y); g(Y,Z).
                AUX2(A,X,Z) :- q(A,Z); AUX1(X,Z); {interval.format("A..X+Z", 0, 1)}
                """,
            ),
        }
        for name, (program, rewritten) in cases.items():
            with self.subTest(name):
                self.library = Library()  # Restart the numbering of AUX.
                self.assertRewritten(program, rewritten)

    def test_arithmetic_in_binding_literals(self):
        """Literals bind the variables of their arithmetic terms only as in clingo."""
        facts = "t(1..9). c(1..3). b(1..3). u(3,4). p(3). f(1) := 2. f(2) := 3. "
        cases = {
            "t(X+1)": [0, 1, 2, 4, 5, 6, 7, 8],
            "t(-X), X < -7": [-9, -8],
            "t(7-2*X)": [1, 2, -1, 0],
            "t(X*Y), c(X), b(Y)": [1, 2],
            "t(X+Y), c(X), b(Y)": [1, 2],
            "t(X), t(X*Y), b(Y), X < 6": [1, 2, 4, 5],
            "t(X), t(Y..X), b(Y), X < 6": [1, 2, 4, 5],
            "t(X), t(f(Y)+X), b(Y), X < 6": [1, 2, 4, 5],
            "t(|X|), c(X)": [1, 2],
            "t(~X+9), c(X)": [1, 2],
            "t(0*X+1), c(X)": [1, 2],
            "t(X-X+1), c(X)": [1, 2],
            "t(X+a), c(X)": [],
            "u(Y,X+V), V = 2": [2],
            "u(Y,Z+V), V = 2, X = Z-1": [1],
            "X = Y*Z, b(Y), c(Z), X < 6": [1, 2, 4],
            "X = 1..Y, b(Y)": [1, 2],
        }
        for body, expected in cases.items():
            with self.subTest(body):
                program = f"{facts} a(X) :- {body}, not p(X..3). #show a/1."
                atoms = [f"a({value})" for value in expected]
                self.assertEqual(
                    [sorted(model.split()) for model in self.models(program)],
                    [sorted(atoms)],
                )

    def test_assigned_by_lifted_aggregate(self):
        """The assigning aggregate may have negated conditions over functions too."""
        self.assertEqual(
            self.models(f"""
                {FACTS}
                s(K,M) :- K = #count{{ X : q(X), not p(f(X)) }},
                          M = #count{{ X : q(X), not f(X) < K }}.
                #show s/2.
                """),
            ["s(2,2)"],
        )

    def test_recursion(self):
        """Lifting does not make an assignment support itself or lose its support."""
        self.assertEqual(
            self.models("q(1). f := 1 :- 1 <= #count{ X : q(X), not p(f) }."),
            ["q(1)\nf=1"],
        )
        self.assertEqual(
            self.models("q(1). f := 1 :- 1 <= #count{ X : q(X), not f != 1 }."),
            ["q(1)\nf=1"],
        )
        self.assertEqual(
            self.models("q(1). p(1) :- 1 <= #count{ X : q(X), not p(f) }. f := 1."),
            [],
        )

    def test_double_negation(self):
        """Doubly negated literals over functions neither need nor give support."""
        cases = {
            "s(X) :- q(X), not not p(f(X)). f(1) := 1. { f(2) := 1..2 }.": [
                "p(1) q(1) q(2) s(1)\nf(1)=1",
                "p(1) q(1) q(2) s(1) s(2)\nf(1)=1 f(2)=1",
                "p(1) q(1) q(2) s(1)\nf(1)=1 f(2)=2",
            ],
            "f := 1 :- not not p(f).": ["p(1) q(1) q(2)", "p(1) q(1) q(2)\nf=1"],
            "f := 1 :- not not f != 2.": ["p(1) q(1) q(2)", "p(1) q(1) q(2)\nf=1"],
            "f := 1. not not p(f).": ["p(1) q(1) q(2)\nf=1"],
            "f := 2. not not p(f).": [],
            "{ f := 1 }. not not p(f).": ["p(1) q(1) q(2)\nf=1"],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertCountEqual(
                    self.models(f"q(1..2). p(1). {program}"), expected
                )

    def test_auxiliary_atoms_are_hidden(self):
        """Models do not contain the auxiliary atoms, whatever the prefix."""
        program = "q(1). p(1). f := 1. n := #count{ X : q(X), not p(f) }."
        for prefix in ("F", "A"):
            with self.subTest(prefix):
                control = self.control(program, prefix)
                control.ground()
                self.assertEqual(
                    [str(model) for model in control.solve()],
                    ["p(1) q(1)\nf=1 n=0"],
                )

    def test_several_programs(self):
        """Programs parsed into the same control have different auxiliary atoms."""
        control = self.control("q(1). f := 1. p(1). a :- q(X) : not p(f), q(X).")
        control.parse_string("f := 1. { b }. n := #count{ X : q(X), not r(f) }.")
        control.ground()
        self.assertCountEqual(
            [str(model) for model in control.solve()],
            ["a p(1) q(1)\nf=1 n=1", "a b p(1) q(1)\nf=1 n=1"],
        )

    def test_program_parameters(self):
        """Grounding a program part repeatedly does not redefine auxiliary atoms."""
        control = self.control("""
            q(1..2).
            #program step(t).
            f(t) := t.
            n(t) := #count{ X : q(X), not X < f(t) }.
            """)
        control.ground([("base", ())])
        for step in (1, 2):
            control.ground([("step", [Number(self.library.library, step)])])
        self.assertEqual(
            [str(model) for model in control.solve()],
            ["q(1) q(2)\nf(1)=1 f(2)=2 n(1)=2 n(2)=1"],
        )

    def test_head_aggregate_literals(self):
        """Head aggregates with explicit tuples range over negated literals."""
        for literal, values in LITERALS.items():
            rule = f"N = #count{{ X : {literal} : q(X) }} :- n(N). 1 {{ n(0..3) }} 1."
            with self.subTest(rule):
                self.assertEqual(
                    self.models(f"{FACTS} {rule} #show n/1."), [f"n({len(values)})"]
                )

    def test_set_aggregates(self):
        """Set aggregates and choices behave like the aggregates they abbreviate.

        Atoms are counted by their values, skipping undefined functions, and
        comparisons are counted by their variables.
        """
        # f(4) is undefined.
        facts = "q(1..4). f(1..2) := 5. f(3) := 1. { p(5) }. g := 5."
        cases = {
            "p(f(X))": ("0,p(f(X))", (0, 1)),
            "not p(f(X))": ("1,p(f(X))", (2, 1)),
            "not not p(f(X))": ("2,p(f(X))", (0, 1)),
            "f(X) != 9": ("3,X", (3, 3)),
            "f(X) = g": ("3,X", (2, 2)),
            "f(X) = _": ("3,X", (3, 3)),
            "not f(X) = g": ("3,X", (2, 2)),
            "not f(X) != 5": ("3,X", (3, 3)),
            "not f(X) = _": ("3,X", (1, 1)),
            "not not f(X) > 3": ("3,X", (2, 2)),
        }
        for literal, (terms, counts) in cases.items():
            # Atoms without negation are chosen and not just counted in a head.
            rules = [
                f"n(N) :- N = {{ {literal} : q(X) }}.",
                f"n(N) :- N = #count{{ {terms} : {literal}, q(X) }}.",
            ]
            if literal != "p(f(X))":
                rules.append(f"N {{ {literal} : q(X) }} N :- n(N). 1 {{ n(0..4) }} 1.")
            for rule in rules:
                with self.subTest(rule):
                    self.assertCountEqual(
                        self.models(f"{facts} {rule} #show n/1. #show p/1."),
                        [f"n({counts[0]})", f"n({counts[1]}) p(5)"],
                    )

    def test_counted_comparisons(self):
        """Comparisons are counted by their variables, also if some are equal."""
        facts = "q(1..4). f(1..2) := 1."
        cases = {
            "f(1) = 1; f(1) = 1": 2,
            "f(X) = 1": 2,
            "f(X) = 1; f(1) = 1": 3,
            "f(X\\2) = 1 : q(X)": 2,
            "f(X+1) = 1 : q(X)": 1,
            "f(1..2) = 1": 1,
            "f(X) = Y : q(X), q(Y)": 2,
        }
        for elements, number in cases.items():
            with self.subTest(elements):
                program = f"{facts} n(N) :- N = {{ {elements} }}. #show n/1."
                self.assertEqual(self.models(program), [f"n({number})"])

    def test_counted_comparison_rewriting(self):
        """A single equation in a set aggregate needs no auxiliary atom."""
        self.assertRewritten(
            "f(1) := 1. n :- { f(X) = Y : q(X,Y) } > 1.",
            """
            Ff(1,1).
            MDF_f(1).
            n :- #count { 3,X,Y: q(X,Y), Ff(X,Y) } > 1.
            """,
        )

    def test_comparisons_in_heads(self):
        """Comparisons in choices and head aggregates do not assign values."""
        cases = {
            "f := 1 :- a. { f = 2; f = 3 }.": [""],
            "f := 1 :- a. { f = 2 } = 1.": [],
            "{ f := 1 }. { f = 1; f = 2 } = 1.": ["f=1"],
            "f := 1 :- a. #count{ 1 : f = 2 } >= 1.": [],
            "f(1) := 1 :- a. g := 1. 1 = #count{ 1 : f(1) = g }.": [],
            "f := 1. 1 = #count{ 1 : f = 1 }.": ["f=1"],
            "f(1..2) := 1. { f(X) = 1 : X = 1..3 } = 2.": ["f(1)=1 f(2)=1"],
            "f(1..2) := 1. { f(X) = 1 } = 2.": ["f(1)=1 f(2)=1"],
            "f(1..2) := 1. { f(X) = 1 } = 1.": [],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertEqual(self.models(f"{program} #defined a/0."), expected)

    def test_comparison_as_head(self):
        """A comparison as the whole head only applies to defined functions."""
        # The values 0, 1 and 2 of f for which the head holds.
        cases = {
            "f = 1": {1},
            "f != 1": {0, 2},
            "f < 1": {0},
            "f+1 = 2": {1},
            "not f = 1": {0, 2},
            "not not f = 1": {1},
            "not not f != 1": {0, 2},
            "not not f < 1": {0},
            "not not f+1 = 2": {1},
            "not not f = g": {2},
        }
        for head, values in cases.items():
            if "g" in head:
                head += ". g := 2. #show f\\0"
            with self.subTest(head):
                self.assertCountEqual(
                    self.models(f"{{ f := 0..2 }} 1. {head}."),
                    ["", *(f"f={value}" for value in values)],
                )
        self.assertEqual(self.models("{ f := 0..2 } 1. :- not f = 1."), ["f=1"])
        self.assertEqual(self.models("{ f(1) := 2 }. not not f(_) = 1."), [""])
        # The function in the head binds the variable of the body.
        for sign in ("", "not not "):
            rule = f"{sign}f(X) = 1 :- not p(1..X)."
            self.assertEqual(self.models(f"f(1) := 1. {rule}"), ["f(1)=1"])
            self.assertEqual(self.models(f"f(1) := 2. {rule}"), [])

    def test_negated_atoms_as_head(self):
        """A negated atom in a head has the same meaning as its negation in the body."""
        facts = "{ p(1..2) }. q(1;a). { f := 1 }. f(1) := 1."
        # Each atom with the number of answer sets for two negations and for one.
        cases = {
            "p(f)": (2, 6),
            "p(X+1) :- q(X)": (0, 4),
            "p(X+1) :- q(X), X = 1": (4, 4),
            "p(1..2)": (2, 2),
            "p(1;2)": (2, 2),
            "p(1..0)": (0, 8),
            "p(f(X)) :- q(X)": (0, 4),
            "p(f(X))": (4, 4),
            "-p(1)": (0, 8),
            'p(f"{X:x}") :- q(X)': (0, 8),
        }
        for rule, numbers in cases.items():
            atom, _, body = rule.partition(" :- ")
            for sign, opposite, number in zip(
                ("not not", "not"), ("not", "not not"), numbers
            ):
                with self.subTest(f"{sign} {rule}"):
                    models = self.models(f"{facts} {sign} {rule}.")
                    self.assertEqual(len(models), number)
                    constraint = f":- {opposite} {atom}{', ' if body else ''}{body}."
                    self.assertCountEqual(self.models(f"{facts} {constraint}"), models)
        # The variable is local, as in ``:- not p(X).``
        self.assertEqual(len(self.models("{ p(1..2) }. not not p(X).")), 3)
        with self.assertRaises(RuntimeError):
            self.models("{ p(1..2) }. not p(X).")

    def test_double_negation_in_constraints(self):
        """Functions in doubly negated atoms bind variables if nothing is derived."""
        self.assertRewritten(
            "f(1) := 2. :- not not p(f(X)). :~ not not p(f(X)). [1,X]",
            """
            Ff(1,2).
            MDF_f(1).
            :- Ff(*,FUN); not not p(FUN).
            :~ Ff(X,FUN); not not p(FUN). [1,X]
            """,
        )
        constraint = ":- not not p(f(X), Y+1), q(Y), not r(X+1)."
        self.assertEqual(
            self.models("{ f(1) := 2 }. p(2,2). q(1;a). r(2). " + constraint),
            ["p(2,2) q(1) q(a) r(2)", "p(2,2) q(1) q(a) r(2)\nf(1)=2"],
        )
        self.assertEqual(
            self.models("{ f(1) := 2 }. p(2,2). q(1;a). r(3). " + constraint),
            ["p(2,2) q(1) q(a) r(3)"],
        )
        # In a rule, the function would only be assigned if it is defined already.
        self.assertCountEqual(
            self.models("p(1). f := 1 :- not not p(f)."), ["p(1)", "p(1)\nf=1"]
        )
        for rule in ("a", "f(X) := 1", "a(X)", "{ a }"):
            with self.subTest(rule), self.assertRaises(RuntimeError):
                self.models(f"f(1) := 1. {rule} :- not not p(f(X)).")

    def test_negated_intervals_in_heads(self):
        """In a head, a negated literal with a condition holds for one of its values."""
        facts = "q(1). p(1). #show a/0."
        for literal, holds in {
            "not p(1..2)": True,
            "not p(1;2)": True,
            "not p(1..1)": False,
            "not p(1..0)": True,
        }.items():
            with self.subTest(literal):
                self.assertEqual(
                    self.models(f"{facts} a ; {literal} : q(1)."),
                    ["" if holds else "a"],
                )
                self.assertEqual(
                    self.models(f"{facts} 1 = #count{{ 1 : {literal} : q(1) }}."),
                    [""] if holds else [],
                )
        # Without a condition, there is one rule for each value.
        self.assertEqual(self.models(f"{facts} a ; not p(1..2)."), ["a"])

    def test_local_variables(self):
        """Variables that only occur in a negated literal are local to it."""
        facts = (
            "q(1..2). r(1,2,1). r(2,1,1). r(2,2,2). f(1) := 1. #show a/0. #show a/1."
        )
        cases = {
            "a(X) :- q(X), not r(X,Y,1).": "",
            "a(X) :- q(X), not r(X,Y,1..2).": "a(1)",
            "a(X) :- q(X), not r(X,Y,(1;2)).": "a(1)",
            "a(X) :- q(X), not r(X,Y,1..1).": "",
            "a(X) :- q(X), not r(X,Y,1..0).": "a(1) a(2)",
            "a :- not r(X,Y,1..2).": "",
            "a :- not r(X,Y,1..2), not r(X,1,1).": "",
            "a :- not r(X,Y,2..3), not r(X,3,1).": "a",
            "a :- not f(X) = 1..1.": "",
            "a :- not f(X) = 1..2.": "a",
            "a :- not f(X) = (1;2).": "a",
        }
        for rule, expected in cases.items():
            with self.subTest(rule):
                self.assertEqual(self.models(f"{facts} {rule}"), [expected])
        for rule in (
            "a(X) :- not r(X,1,1..2).",
            "a :- not q(X..3).",
            "a :- not q(X+Y).",
            "a :- not X < 1..2.",
        ):
            with self.subTest(rule), self.assertRaises(RuntimeError):
                self.models(f"{facts} {rule}")

    def test_head_definedness(self):
        """A definedness test in a head requires the function to be defined."""
        for head in ("not not f(X) = _", "f(X) = _", "_ = f(X)"):
            with self.subTest(head):
                rule = f"{head} :- q(X)."
                self.assertEqual(
                    self.models(f"q(1..2). f(1..2) := 5. {rule}"),
                    ["q(1) q(2)\nf(1)=5 f(2)=5"],
                )
                self.assertEqual(self.models(f"q(1..2). f(1) := 5. {rule}"), [])
        self.assertEqual(
            self.models("{ g := 1 }. f(1) := 1. f(g) = _."), ["f(1)=1 g=1"]
        )
        self.assertEqual(self.models("{ f := 1 }. not f = _."), [""])
        with self.assertRaises(RuntimeError):
            self.models("f(1) := 1. f(X) = _.")
