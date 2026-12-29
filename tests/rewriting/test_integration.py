"""
Integration tests for the rewriting pipeline (``funasp.ast._rewritings``) over
the ``clingo_funasp`` parser, mirroring the old pipeline tests in
``tests/syntax_tree/rewriting/test_integration.py``.
"""

from contextlib import redirect_stderr
import io
import sys
import textwrap
import unittest

from clingo_funasp import ast

from funasp.ast import RewriteContext, parse_string, rewrite_statements
from funasp.ast._rewritings.types import SymbolSignature
from funasp.core import Library
from funasp.util.ast import RewritingException
from tests.restore_anonymous_term_variables import restore_anonymous_term_variables


class TestRewriteStatements(unittest.TestCase):
    def setUp(self):
        """Set up test fixtures for each test."""
        self.elib = Library(logger=lambda t, m: print(m, file=sys.stderr))
        self.maxDiff = None  # Show full diff on assertion failure

    def assertTransformEqual(
        self,
        program: str,
        expected_program: str | None,
        *,
        intensional_functions: set[str] | None = None,
        prefix: str = "F",
    ):
        """Assert transform equal."""
        if intensional_functions is None:
            intensional_functions = set()

        intensional_functions = {
            SymbolSignature(name, int(arity))
            for name, arity in (s.split("/") for s in intensional_functions)
        }

        context = RewriteContext(
            self.elib, prefix, intensional_functions=intensional_functions
        )

        program = textwrap.dedent(program).strip()
        expected_program = (
            textwrap.dedent(expected_program).strip()
            if expected_program is not None
            else None
        )

        statement_asts = parse_string(self.elib, program)
        transformed = [
            restore_anonymous_term_variables(context, statement)
            for wrapper in rewrite_statements(context, statement_asts)
            for statement in wrapper.rewritten
        ]

        transformed_str = "\n".join(
            str(statement).strip()
            for statement in transformed
            if not isinstance(
                statement,
                ast.statements.StatementProgram | ast.statements.StatementComment,
            )
        )
        self.assertEqual(transformed_str, expected_program)

    def test_aggregate_assignment_pool(self):
        """An aggregate assignment to a pool assigns each function term."""
        self.assertTransformEqual(
            "f(a;X,b) := #sum{ Y : d(X,Y) } :- e(X).",
            """
            AUX1(W) :- e(X); W = #sum { Y: d(X,Y) }.
            Ff(a,W) :- AUX1(W).
            MDF_f(a) :- AUX1(W).
            AUX2(W,X) :- e(X); W = #sum { Y: d(X,Y) }.
            Ff(X,b,W) :- AUX2(W,X).
            MDF_f(X,b) :- AUX2(W,X).
            :- MDF_f(X0); 1 < #count { V: Ff(X0,V) }.
            :- MDF_f(X0,X1); 1 < #count { V: Ff(X0,X1,V) }.
            """,
        )

    def test_aggregate_assignment_nested_pool(self):
        """Pools nested in the arguments of an aggregate assignment are expanded."""
        cases = {
            "f((1;3)*2) := #sum{ Y : d(Y) }.": """
                Ff(2,W) :- W = #sum { Y: d(Y) }.
                MDF_f(2) :- W = #sum { Y: d(Y) }.
                Ff(6,W) :- W = #sum { Y: d(Y) }.
                MDF_f(6) :- W = #sum { Y: d(Y) }.
                :- MDF_f(X0); 1 < #count { V: Ff(X0,V) }.
                """,
            "f((1;3)*2;7) := #sum{ Y : d(Y) }.": """
                Ff(2,W) :- W = #sum { Y: d(Y) }.
                MDF_f_2(2) :- W = #sum { Y: d(Y) }.
                Ff(6,W) :- W = #sum { Y: d(Y) }.
                MDF_f_2(6) :- W = #sum { Y: d(Y) }.
                Ff(7,W) :- W = #sum { Y: d(Y) }.
                MDF_f_2(7) :- W = #sum { Y: d(Y) }.
                :- MDF_f_2(X0); 1 < #count { V: Ff(X0,V) }.
                """,
            "f(g((1;3)),(4;5)) := #sum{ Y : d(Y) }.": """
                Ff(g(1),4,W) :- W = #sum { Y: d(Y) }.
                MDF_f(g(1),4) :- W = #sum { Y: d(Y) }.
                Ff(g(1),5,W) :- W = #sum { Y: d(Y) }.
                MDF_f(g(1),5) :- W = #sum { Y: d(Y) }.
                Ff(g(3),4,W) :- W = #sum { Y: d(Y) }.
                MDF_f(g(3),4) :- W = #sum { Y: d(Y) }.
                Ff(g(3),5,W) :- W = #sum { Y: d(Y) }.
                MDF_f(g(3),5) :- W = #sum { Y: d(Y) }.
                :- MDF_f(X0,X1); 1 < #count { V: Ff(X0,X1,V) }.
                """,
            "f((1;3)*X) := #sum{ Y : d(X,Y) } :- e(X).": """
                AUX1(W,X) :- e(X); W = #sum { Y: d(X,Y) }.
                Ff(1*X+0,W) :- AUX1(W,X).
                MDF_f_3(1*X+0) :- AUX1(W,X).
                AUX2(W,X) :- e(X); W = #sum { Y: d(X,Y) }.
                Ff(3*X+0,W) :- AUX2(W,X).
                MDF_f_3(3*X+0) :- AUX2(W,X).
                :- MDF_f_3(X0); 1 < #count { V: Ff(X0,V) }.
                """,
        }
        for program, expected in cases.items():
            with self.subTest(program):
                self.assertTransformEqual(program, expected)

    def test_to_asp(self):
        """Test to asp."""
        self.assertTransformEqual(
            "f(1) := Y :- g(Y).",
            """
            Ff(1,Y) :- g(Y).
            MDF_f(1) :- g(Y).
            :- MDF_f(X0); 1 < #count { V: Ff(X0,V) }.
            """,
        )

    def test_total_integration(self):
        """Test total integration."""
        self.assertTransformEqual(
            "1 { sk(X, Y)  : skis(Y) } 1 :- sks(X).",
            "1 <= #count { 0,sk(X,Y): sk(X,Y): skis(Y) } <= 1 :- sks(X).",
        )

    def test_king(self):
        """Test king."""
        self.assertTransformEqual(
            """
            country(france).
            country(usa).
            person(felipe).

            {king(C,X) : person(X)}:- country(C).


            :- king(C1,X); king(C2,X); C1!=C2.
            """,
            """
            country(france).
            country(usa).
            person(felipe).
            #count { 0,king(C,X): king(C,X): person(X) } :- country(C).
            :- king(C1,X); king(C2,X); C1!=C2.
            """,
        )

    def test_fact(self):
        """Test fact."""
        self.assertTransformEqual(
            """
            c := 1.
            p(c).
            """,
            """
            Fc(1).
            MDF_c.
            p(FUN) :- Fc(FUN).
            :- MDF_c; 1 < #count { V: Fc(V) }.
            """,
        )

    def test_pool(self):
        """Test pool."""
        self.assertTransformEqual(
            """
            f(1) := 2.
            p(f(a;b,c;d,e,f)).
            """,
            """
            Ff(1,2).
            MDF_f(1).
            p(FUN) :- Ff(a,FUN).
            p(f(b,c)).
            p(f(d,e,f)).
            :- MDF_f(X0); 1 < #count { V: Ff(X0,V) }.
            """,
        )

    def test_facts(self):
        """Facts are kept, unless their arguments are functions or constants."""
        self.assertTransformEqual(
            'f := 1. e(1,2). e("f"). e. e(f). e(g). not not e(1).',
            """
            Ff(1).
            MDF_f.
            e(1,2).
            e("f").
            e.
            e(FUN) :- Ff(FUN).
            e(g).
            :- not e(1).
            :- MDF_f; 1 < #count { V: Ff(V) }.
            """,
        )

    def test_assignment_rule(self):
        """Test assignment rule."""
        self.assertTransformEqual(
            """
            c := 1.
            a := b :- p(c).
            p(c).
            """,
            """
            Fc(1).
            MDF_c.
            Fa(b) :- p(FUN); Fc(FUN).
            MDF_a :- p(FUN); Fc(FUN).
            p(FUN) :- Fc(FUN).
            :- MDF_a; 1 < #count { V: Fa(V) }.
            :- MDF_c; 1 < #count { V: Fc(V) }.
            """,
        )

    def test_head_aggregate_assignment2(self):
        """Test head aggregate assignment2."""
        self.assertTransformEqual(
            "{king(spain) := felipe}.",
            """
            #count { 0,Fking(spain,felipe): Fking(spain,felipe) }.
            MDF_king(spain).
            :- MDF_king(X0); 1 < #count { V: Fking(X0,V) }.
            """,
        )

    def test_no_change(self):
        """Test no change."""
        self.assertTransformEqual(
            "f(X) :- g(X).",
            "f(X) :- g(X).",
        )

    def test_some_assignment(self):
        """Test #some assignment."""
        self.assertTransformEqual(
            "color(X) := #some{r;g;b} :- country(X).",
            """
            #count { 0,Fcolor(X,r): Fcolor(X,r); 0,Fcolor(X,g): Fcolor(X,g); 0,Fcolor(X,b): Fcolor(X,b) } = 1 :- country(X).
            MDF_color(X) :- country(X).
            :- MDF_color(X0); 1 < #count { V: Fcolor(X0,V) }.
            """,
        )
        self.assertTransformEqual(
            "a := #some{X : p(X)} :- b.",
            """
            AUX1 :- #count { X: p(X) } >= 1; b.
            #count { 0,Fa(X): Fa(X): p(X) } = 1 :- AUX1.
            MDF_a :- AUX1.
            :- MDF_a; 1 < #count { V: Fa(V) }.
            """,
        )
        self.assertTransformEqual(
            "a := #some{X,Y : p(X,Y)}.",
            """
            #count { 0,Fa((X,Y)): Fa((X,Y)): p(X,Y) } = 1 :- #count { X,Y: p(X,Y) } >= 1.
            MDF_a_2 :- #count { X,Y: p(X,Y) } >= 1.
            :- MDF_a_2; 1 < #count { V: Fa(V) }.
            """,
        )

    def test_some_assignment_with_pool(self):
        """Test #some assignment with a pooled left guard."""
        self.assertTransformEqual(
            "f(a;b) := #some{r;g}.",
            """
            #count { 0,Ff(a,r): Ff(a,r); 0,Ff(a,g): Ff(a,g) } = 1.
            MDF_f(a).
            #count { 0,Ff(b,r): Ff(b,r); 0,Ff(b,g): Ff(b,g) } = 1.
            MDF_f(b).
            :- MDF_f(X0); 1 < #count { V: Ff(X0,V) }.
            """,
        )

    def test_some_assignment_with_partial_arguments(self):
        """Test that the body of a #some assignment requires its arguments to be defined."""
        self.assertTransformEqual(
            "f(X+1) := #some{1;2} :- d(X).",
            """
            AUX1(1*X+1) :- d(X).
            #count { 0,Ff(ARG,1): Ff(ARG,1); 0,Ff(ARG,2): Ff(ARG,2) } = 1 :- AUX1(ARG).
            MDF_f(ARG) :- AUX1(ARG).
            :- MDF_f(X0); 1 < #count { V: Ff(X0,V) }.
            """,
        )

    def test_aggregate_assignment(self):
        """Test aggregate assignment."""
        self.assertTransformEqual(
            "f(X) := #sum{Y: p(Y,Z)} :- b(X,Z).",
            """
            AUX1(W,X) :- b(X,Z); W = #sum { Y: p(Y,Z) }.
            Ff(X,W) :- AUX1(W,X).
            MDF_f(X) :- AUX1(W,X).
            :- MDF_f(X0); 1 < #count { V: Ff(X0,V) }.
            """,
        )

    def test_choice_count(self):
        """Test choice count."""
        self.assertTransformEqual(
            """
            f(X) := Y :- p(X,Y).
            #count { Y: p(X): f(X) = Y} :- q(X); r.
            """,
            """
            Ff(X,Y) :- p(X,Y).
            MDF_f(X) :- p(X,Y).
            #count { Y: p(X): Ff(X,Y) } :- q(X); r.
            :- MDF_f(X0); 1 < #count { V: Ff(X0,V) }.
            """,
        )

    def test_choice_count_assignment(self):
        """Test choice count with an embedded assignment."""
        self.assertTransformEqual(
            """
            f(X) := Y :- p(X,Y).
            #count { Y: g(X) := Y: f(X) = Y} :- q(X); r.
            """,
            """
            Ff(X,Y) :- p(X,Y).
            MDF_f(X) :- p(X,Y).
            AUX1(X) :- q(X); r.
            #count { Y: Fg(X,Y): Ff(X,Y) } :- AUX1(X).
            MDF_g(X) :- AUX1(X).
            :- MDF_f(X0); 1 < #count { V: Ff(X0,V) }.
            :- MDF_g(X0); 1 < #count { V: Fg(X0,V) }.
            """,
        )

    def test_to_asp_head_aggregate_assignment(self):
        """Test to asp head aggregate assignment."""
        self.assertTransformEqual(
            "#count { 0,ass(king(f(C)),X): king(g(C)) := h(X): person(e(X)); ass(king(f(C)),X): f(X): person(e(X)) } :- country(C).",
            """
            #count { 0,ass(FUN,X): Fking(g(C),h(X)): person(e(X)), Fking(f(C),FUN); ass(FUN2,X): f(X): person(e(X)), Fking(f(C),FUN2) } :- country(C).
            MDF_king(g(C)) :- country(C).
            :- MDF_king(X0); 1 < #count { V: Fking(X0,V) }.
            """,
        )

        self.assertTransformEqual(
            "{king(C) := X: person(X)}:- country(C).",
            """
            #count { 0,Fking(C,X): Fking(C,X): person(X) } :- country(C).
            MDF_king_2(C) :- country(C).
            :- MDF_king_2(X0); 1 < #count { V: Fking(X0,V) }.
            """,
        )

        self.assertTransformEqual(
            """
            a := 1.
            {f(a) := 1}.
            """,
            """
            Fa(1).
            MDF_a.
            #count { 0,Ff(FUN,1): Ff(FUN,1): Fa(FUN) }.
            MDF_f(FUN) :- Fa(FUN).
            :- MDF_a; 1 < #count { V: Fa(V) }.
            :- MDF_f(X0); 1 < #count { V: Ff(X0,V) }.
            """,
        )

        self.assertTransformEqual(
            """
            a := 1.
            {f(a) := 1} = a.
            """,
            """
            Fa(1).
            MDF_a_2.
            #count { 0,Ff(FUN,1): Ff(FUN,1): Fa(FUN) } = FUN2 :- Fa(FUN2).
            MDF_f_2(FUN) :- Fa(FUN).
            :- MDF_a_2; 1 < #count { V: Fa(V) }.
            :- MDF_f_2(X0); 1 < #count { V: Ff(X0,V) }.
            """,
        )

    def test_fibo(self):
        """Test fibo."""
        self.assertTransformEqual(
            "fibo(X) := Y :- number(X); X>1; fibo(X-1) + fibo(X-2)=Y.",
            """
            Ffibo(X,Y) :- number(X); Ffibo(1*X+(-1),FUN); Ffibo(1*X+(-2),FUN2); X>1; Y=FUN+FUN2.
            MDF_fibo(X) :- number(X); Ffibo(1*X+(-1),FUN); Ffibo(1*X+(-2),FUN2); X>1; Y=FUN+FUN2.
            :- MDF_fibo(X0); 1 < #count { V: Ffibo(X0,V) }.
            """,
        )

    def test_company(self):
        """Test company."""
        self.assertTransformEqual(
            "controller(C3) := C1 :- company(C1), company(C3), #sum{controlsStk(C1,C2,C3), C2} > 50.",
            """
            AUX1(C1,C3) :- company(C1); company(C3); #sum { FUN,C2: FcontrolsStk(C1,C2,C3,FUN) } > 50.
            Fcontroller(C3,C1) :- AUX1(C1,C3).
            MDF_controller(C3) :- AUX1(C1,C3).
            :- MDF_controller(X0); 1 < #count { V: Fcontroller(X0,V) }.
            :- FcontrolsStk(X0,X1,X2,_); 1 < #count { V: FcontrolsStk(X0,X1,X2,V) }.
            """,
            intensional_functions={"controlsStk/3"},
        )

    def test_show(self):
        """Test show statements with functional conditions."""
        self.assertTransformEqual(
            """
            #show f(X) : f = X.
            #show g(X,Y) : g(X) = Y.
            """,
            """
            #show f(X): Ff(X).
            #show g(X,Y): Fg(X,Y).
            :- Ff(_); 1 < #count { V: Ff(V) }.
            :- Fg(X0,_); 1 < #count { V: Fg(X0,V) }.
            """,
            intensional_functions={"f/0", "g/1"},
        )

    def test_pools_in_directives(self):
        """Pools with intensional functions in directives are expanded."""
        self.assertTransformEqual(
            """
            #project q(f;2).
            #external e(f;2). [(f;true)]
            #heuristic a(f;3) : b(f;2). [1,true]
            #edge ((f;2),3;4,5).
            #external k.
            """,
            """
            #project q(FUN): Ff(FUN).
            #project q(2).
            #external e(FUN): Ff(FUN); Ff(FUN2). [FUN2]
            #external e(FUN): Ff(FUN). [true]
            #external e(2): Ff(FUN). [FUN]
            #external e(2). [true]
            #heuristic a(FUN): b(FUN2); Ff(FUN); Ff(FUN2). [1,true]
            #heuristic a(FUN): b(2); Ff(FUN). [1,true]
            #heuristic a(3): b(FUN); Ff(FUN). [1,true]
            #heuristic a(3): b(2). [1,true]
            #edge (FUN,3): Ff(FUN).
            #edge (2,3).
            #edge (4,5).
            #external k.
            :- Ff(_); 1 < #count { V: Ff(V) }.
            """,
            intensional_functions={"f/0"},
        )

    def test_show_negation(self):
        """Test show statements with negated functional conditions."""
        self.assertTransformEqual(
            """
            #show f(X) : dom(X), not f = X.
            #show g(X,Y) : dom(X,Y), not g(X) = Y.
            """,
            """
            #show f(X): dom(X); #false: Ff(X).
            #show g(X,Y): dom(X,Y); #false: Fg(X,Y).
            :- Ff(_); 1 < #count { V: Ff(V) }.
            :- Fg(X0,_); 1 < #count { V: Fg(X0,V) }.
            """,
            intensional_functions={"f/0", "g/1"},
        )

    def test_show_function(self):
        """Test #show for function signatures."""
        self.assertTransformEqual(
            """
            #show color\\1.
            color(X) := #some{r;g} :- c(X).
            """,
            """
            #show Fcolor/2.
            #count { 0,Fcolor(X,r): Fcolor(X,r); 0,Fcolor(X,g): Fcolor(X,g) } = 1 :- c(X).
            MDF_color(X) :- c(X).
            :- MDF_color(X0); 1 < #count { V: Fcolor(X0,V) }.
            """,
        )

    def test_conditional_literal(self):
        """Test conditional literals with functional conditions."""
        self.assertTransformEqual(
            """
            :- p(X); q(X) : f = X.
            :- p(X); q(X) : not f = X.
            :- p(X,Y); q(X) : g(X) = Y.
            :- p(X,Y); q(X) : not g(X) = Y.
            """,
            """
            :- p(X); q(X): Ff(X).
            :- p(X); q(X): not Ff(X).
            :- p(X,Y); q(X): Fg(X,Y).
            :- p(X,Y); q(X): not Fg(X,Y).
            :- Ff(_); 1 < #count { V: Ff(V) }.
            :- Fg(X0,_); 1 < #count { V: Fg(X0,V) }.
            """,
            intensional_functions={"f/0", "g/1"},
        )

    def test_aggregates2(self):
        """Test body aggregates with functional conditions."""
        self.assertTransformEqual(
            """
            :- #sum{X : f = X; Y : f = Y} > 0.
            :- #sum{X : f = X; Y : p(Z), f(Z) = Y} > 0.
            """,
            """
            :- #sum { X: Ff(X); Y: Ff(Y) } > 0.
            :- #sum { X: Ff(X); Y: p(Z), Ff(Z,Y) } > 0.
            :- Ff(_); 1 < #count { V: Ff(V) }.
            :- Ff(X0,_); 1 < #count { V: Ff(X0,V) }.
            """,
            intensional_functions={"f/0", "f/1"},
        )

    def test_aggregates3(self):
        """Test body aggregates with negated functional conditions."""
        self.assertTransformEqual(
            """
            :- #sum{X : f = X; Y : p(Y), not f = Y} > 0.
            :- #sum{X : f = X; Y : p(Z,Y), not f(Z) = Y} > 0.
            """,
            """
            :- #sum { X: Ff(X); Y: p(Y), not Ff(Y) } > 0.
            :- #sum { X: Ff(X); Y: p(Z,Y), not Ff(Z,Y) } > 0.
            :- Ff(_); 1 < #count { V: Ff(V) }.
            :- Ff(X0,_); 1 < #count { V: Ff(X0,V) }.
            """,
            intensional_functions={"f/0", "f/1"},
        )

    def test_aggregates4(self):
        """Test body aggregates with anonymous functional conditions."""
        self.assertTransformEqual(
            """
            :- #sum{X : f = X; Y : p(Y), not f(Y) = _} > 0.
            """,
            """
            :- #sum { X: Ff(X); Y: p(Y), not Ff(Y,*) } > 0.
            :- Ff(_); 1 < #count { V: Ff(V) }.
            :- Ff(X0,_); 1 < #count { V: Ff(X0,V) }.
            """,
            intensional_functions={"f/0", "f/1"},
        )

    def test_aggregates5(self):
        """Test body aggregates with anonymous functional conditions."""
        self.assertTransformEqual(
            """
            :- #sum{X : f = X; Y : Y=1, not f = _} > 0.
            """,
            """
            :- #sum { X: Ff(X); 1: not Ff(*) } > 0.
            :- Ff(_); 1 < #count { V: Ff(V) }.
            """,
            intensional_functions={"f/0"},
        )

    def test_optimize(self):
        """Test optimize statements and weak constraints."""
        self.assertTransformEqual(
            "#minimize{ X : f = X }.",
            """
            :~ Ff(X). [X]
            :- Ff(_); 1 < #count { V: Ff(V) }.
            """,
            intensional_functions={"f/0"},
        )
        self.assertTransformEqual(
            ":~ p(X); f = X. [X@1]",
            """
            :~ p(X); Ff(X). [X@1]
            :- Ff(_); 1 < #count { V: Ff(V) }.
            """,
            intensional_functions={"f/0"},
        )

    def test_family_full(self):
        """Test family full."""
        self.assertTransformEqual(
            """
            father(cain):=adam.
            father(abel):=adam.
            mother(cain):=eve.
            mother(abel):=eve.

            % person(father(X)).
            % person(mother(X)).
            person(Y) :- father(_)=Y.
            person(Y) :- mother(_)=Y.
            person(X) :- father(X)=_.
            person(X) :- mother(X)=_.
            % male(father(X)).
            % female(mother(X)).
            male(Y) :- father(_)=Y.
            female(Y) :- mother(_)=Y.

            orphan(X) :- person(X), not father(X)=_, not mother(X)=_.

            n_orphan := #count{X : orphan(X)}.
            """,
            """
            Ffather(cain,adam).
            MDF_father(cain).
            Ffather(abel,adam).
            MDF_father(abel).
            Fmother(cain,eve).
            MDF_mother(cain).
            Fmother(abel,eve).
            MDF_mother(abel).
            person(Y) :- Ffather(_,Y).
            person(Y) :- Fmother(_,Y).
            person(X) :- Ffather(X,_).
            person(X) :- Fmother(X,_).
            male(Y) :- Ffather(_,Y).
            female(Y) :- Fmother(_,Y).
            orphan(X) :- person(X); #false: Ffather(X,*); #false: Fmother(X,*).
            Fn_orphan(W) :- W = #count { X: orphan(X) }.
            MDF_n_orphan :- W = #count { X: orphan(X) }.
            :- MDF_father(X0); 1 < #count { V: Ffather(X0,V) }.
            :- MDF_mother(X0); 1 < #count { V: Fmother(X0,V) }.
            :- MDF_n_orphan; 1 < #count { V: Fn_orphan(V) }.
            """,
        )

    def test_prefix(self):
        """Test the configured prefix is applied across all assignment shapes."""
        self.assertTransformEqual(
            """
            a := 1 :- b.
            f(X) := #sum{Y: p(Y)} :- q(X).
            { c := 1 }.
            p(a).
            #show a\\0.
            """,
            """
            Ga(1) :- b.
            MDG_a :- b.
            AUX1(W,X) :- q(X); W = #sum { Y: p(Y) }.
            Gf(X,W) :- AUX1(W,X).
            MDG_f(X) :- AUX1(W,X).
            #count { 0,Gc(1): Gc(1) }.
            MDG_c.
            p(FUN) :- Ga(FUN).
            #show Ga/1.
            :- MDG_a; 1 < #count { V: Ga(V) }.
            :- MDG_c; 1 < #count { V: Gc(V) }.
            :- MDG_f(X0); 1 < #count { V: Gf(X0,V) }.
            """,
            prefix="G",
        )

    def test_prefix_some(self):
        """Test the configured prefix with #some assignments and plain statements."""
        self.assertTransformEqual(
            """
            color(X) := #some{r;g;b} :- country(X).
            :- neighbor(C,D), color(C)=color(D).
            country(a).
            :- q.
            #show color/1.
            #count { X: king(C) := X: person(X) } :- country(C).
            1 <= #count{ X: p(X): q(X) } <= 2.
            """,
            """
            #count { 0,Gcolor(X,r): Gcolor(X,r); 0,Gcolor(X,g): Gcolor(X,g); 0,Gcolor(X,b): Gcolor(X,b) } = 1 :- country(X).
            MDG_color(X) :- country(X).
            :- neighbor(C,D); Gcolor(C,FUN); Gcolor(D,FUN).
            country(a).
            :- q.
            #show color/1.
            #count { X: Gking(C,X): person(X) } :- country(C).
            MDG_king(C) :- country(C).
            1 <= #count { X: p(X): q(X) } <= 2.
            :- MDG_color(X0); 1 < #count { V: Gcolor(X0,V) }.
            :- MDG_king(X0); 1 < #count { V: Gking(X0,V) }.
            """,
            prefix="G",
        )

    def test_disjunction(self):
        """Test disjunctive heads pass through unchanged."""
        self.assertTransformEqual(
            "a | b :- c.",
            "a; b :- c.",
        )

    def test_non_intensional_equality(self):
        """Test equalities over non-intensional functions are left untouched.

        The ground comparison is constant-folded away by clingo's rewriting,
        which drops the trivially unsatisfiable rule.
        """
        self.assertTransformEqual(
            """
            f := 1.
            p :- q(g(1;2)); g(1) = 2.
            """,
            """
            Ff(1).
            MDF_f.
            :- MDF_f; 1 < #count { V: Ff(V) }.
            """,
        )

    def test_conditional_literal_main(self):
        """Test an intensional function in the main literal of a conditional literal.

        The equation belongs to the condition, and the function must be defined.
        """
        self.assertTransformEqual(
            """
            a := 1.
            :- p(X); q(a) : r(X).
            """,
            """
            Fa(1).
            MDF_a.
            :- p(X); q(FUN): r(X), Fa(FUN); Fa(*): r(X).
            :- MDF_a; 1 < #count { V: Fa(V) }.
            """,
        )

    def test_conditional_literal_main_nested(self):
        """Test that each nested function in the main literal must be defined."""
        self.assertTransformEqual(
            "r :- p(f(g(X))) : q(X).",
            """
            r :- p(FUN2): q(X), Fg(X,FUN), Ff(FUN,FUN2); Fg(X,*): q(X); Ff(FUN,*): q(X), Fg(X,FUN).
            :- Ff(X0,_); 1 < #count { V: Ff(X0,V) }.
            :- Fg(X0,_); 1 < #count { V: Fg(X0,V) }.
            """,
            intensional_functions={"f/1", "g/1"},
        )

    def test_conditional_literal_main_equality(self):
        """Test equalities in the main literal of a conditional literal."""
        self.assertTransformEqual(
            """
            r :- f(X) = 1 : q(X).
            r :- f(X) = _ : q(X).
            r :- f(X) = g(X) : q(X).
            """,
            """
            r :- Ff(X,1): q(X).
            r :- Ff(X,*): q(X).
            r :- Ff(X,FUN): q(X), Fg(X,FUN); Fg(X,*): q(X).
            :- Ff(X0,_); 1 < #count { V: Ff(X0,V) }.
            :- Fg(X0,_); 1 < #count { V: Fg(X0,V) }.
            """,
            intensional_functions={"f/1", "g/1"},
        )

    def test_conditional_literal_main_pool(self):
        """Test that only functions in the entries of a pool must be defined."""
        self.assertTransformEqual(
            "r :- p(f(1;2,3)) : q(X).",
            """
            r :- p(FUN): q(X), Gf(1,FUN); p(f(2,3)): q(X); Gf(1,*): q(X).
            :- Gf(X0,_); 1 < #count { V: Gf(X0,V) }.
            """,
            intensional_functions={"f/1"},
            prefix="G",
        )

    def test_conditional_literal_main_negated(self):
        """Test that functions in negated main literals need not be defined."""
        self.assertTransformEqual(
            "r :- not p(f(X)) : q(X).",
            """
            r :- #false: q(X), Ff(X,FUN), not not p(FUN).
            :- Ff(X0,_); 1 < #count { V: Ff(X0,V) }.
            """,
            intensional_functions={"f/1"},
        )

    def test_set_aggregate_guards(self):
        """Test intensional functions in the guards of body set aggregates."""
        self.assertTransformEqual(
            "r :- f(a) { p(X) } f(b).",
            """
            r :- Ff(a,FUN); Ff(b,FUN2); FUN <= #count { 0,p(X): p(X) } <= FUN2.
            :- Ff(X0,_); 1 < #count { V: Ff(X0,V) }.
            """,
            intensional_functions={"f/1"},
        )

    def test_weak_constraint_local_variables(self):
        """Test conditional literals and aggregates in weak constraints."""
        self.assertTransformEqual(
            """
            :~ p(f(X)) : q(X). [1]
            :~ f(a) { p(X) }. [1]
            :~ 1 <= #sum { X: p(f(X)) }. [1]
            """,
            """
            :~ p(FUN): q(X), Ff(X,FUN); Ff(X,*): q(X). [1]
            :~ Ff(a,FUN); FUN <= #count { 0,p(X): p(X) }. [1]
            :~ 1 <= #sum { X: p(FUN), Ff(X,FUN) }. [1]
            :- Ff(X0,_); 1 < #count { V: Ff(X0,V) }.
            """,
            intensional_functions={"f/1"},
        )

    def test_disjunction_without_functions_in_head(self):
        """Test that disjunctive heads allow functions in the rule body."""
        self.assertTransformEqual(
            "p(X) : d(X) | q(g(1)) :- r(f(a)).",
            """
            p(X): d(X); q(g(1)) :- r(FUN); Ff(a,FUN).
            :- Ff(X0,_); 1 < #count { V: Ff(X0,V) }.
            """,
            intensional_functions={"f/1"},
        )

    def test_intensional_in_disjunction(self):
        """Test that intensional functions in disjunctive heads are rejected."""
        cases = {
            "p(f(a)) | q.": ["1:1-8", "f(a)"],
            "q | f(a) = 1.": ["1:5-9", "f(a)"],
            "not p(f(a)) | q.": ["1:5-12", "f(a)"],
            "not not p(f(a)) | q.": ["1:9-16", "f(a)"],
            "p(f(X)) : d(X) | q.": ["1:3-7", "f(X)"],
            "p(X) : d(X), d(f(X)) | q.": ["1:16-20", "f(X)"],
            "p(X) : d(X), f(X) = 1 | q.": ["1:14-18", "f(X)"],
            "p(f(X)) : d(X).": ["1:3-7", "f(X)"],
        }
        for program, (location, function) in cases.items():
            with self.subTest(program):
                with self.assertRaises(RewritingException) as cm:
                    self.assertTransformEqual(
                        program, "", intensional_functions={"f/1"}
                    )
                self.assertEqual(
                    [str(error) for error in cm.exception.errors],
                    [
                        f"<string>:{location}: error: intensional functions are not "
                        "allowed in disjunctions or conditional literals in rule "
                        f"heads: '{function}'"
                    ],
                )

    def test_head_aggregate_element_unnesting(self):
        """Test intensional functions inside head aggregate elements."""
        self.assertTransformEqual(
            """
            a := 1.
            #count{ X: king(a) := X: p(X,a) }.
            """,
            """
            Fa(1).
            MDF_a.
            #count { X: Fking(FUN2,X): p(X,FUN), Fa(FUN), Fa(FUN2) }.
            MDF_king(FUN) :- Fa(FUN).
            :- MDF_a; 1 < #count { V: Fa(V) }.
            :- MDF_king(X0); 1 < #count { V: Fking(X0,V) }.
            """,
        )

    def test_choice_condition_unnesting(self):
        """Test intensional functions inside choice assignment conditions."""
        self.assertTransformEqual(
            """
            a := 1.
            { c := 1 : p(a) }.
            """,
            """
            Fa(1).
            MDF_a.
            #count { 0,Fc(1): Fc(1): p(FUN), Fa(FUN) }.
            MDF_c.
            :- MDF_a; 1 < #count { V: Fa(V) }.
            :- MDF_c; 1 < #count { V: Fc(V) }.
            """,
        )

    def test_optimize_unnesting(self):
        """Test intensional functions inside optimize elements and weak constraints."""
        self.assertTransformEqual(
            """
            a := 1.
            #minimize{ f(a),X : p(X,a) }.
            """,
            """
            Fa(1).
            MDF_a.
            :~ p(X,FUN2); Fa(FUN); Fa(FUN2). [f(FUN),X]
            :- MDF_a; 1 < #count { V: Fa(V) }.
            """,
        )
        self.assertTransformEqual(
            """
            a := 1.
            :~ q(a). [a@1]
            """,
            """
            Fa(1).
            MDF_a_2.
            :~ q(FUN2); Fa(FUN); Fa(FUN2). [FUN@1]
            :- MDF_a_2; 1 < #count { V: Fa(V) }.
            """,
        )

    def test_ground_nested_function(self):
        """Test ground nested intensional functions (symbolic terms)."""
        self.assertTransformEqual(
            """
            f(1) := 2.
            p(g(f(1))).
            """,
            """
            Ff(1,2).
            MDF_f(1).
            p(g(FUN)) :- Ff(1,FUN).
            :- MDF_f(X0); 1 < #count { V: Ff(X0,V) }.
            """,
        )
        self.assertTransformEqual(
            """
            f(1) := 2.
            p(g(h(f(1)))).
            """,
            """
            Ff(1,2).
            MDF_f_2(1).
            p(g(h(FUN))) :- Ff(1,FUN).
            :- MDF_f_2(X0); 1 < #count { V: Ff(X0,V) }.
            """,
        )

    def test_flipped_equality(self):
        """Test an equality with the intensional function on the right side."""
        self.assertTransformEqual(
            """
            f := 1.
            p(X) :- q(X); X = f.
            """,
            """
            Ff(1).
            MDF_f.
            p(X) :- q(X); Ff(X).
            :- MDF_f; 1 < #count { V: Ff(V) }.
            """,
        )

    def test_comparison_guard(self):
        """Test an intensional function in a non-equality comparison guard."""
        self.assertTransformEqual(
            """
            f := 1.
            p(X) :- q(X); X < f.
            """,
            """
            Ff(1).
            MDF_f.
            p(X) :- q(X); Ff(FUN); X<FUN.
            :- MDF_f; 1 < #count { V: Ff(V) }.
            """,
        )

    def test_prefix_disjunction(self):
        """Test that non-assignment heads pass through the renaming pass."""
        self.assertTransformEqual(
            "a | b :- c.",
            "a; b :- c.",
            prefix="G",
        )

    def test_intensional_in_negated_condition(self):
        """Test that negated condition literals are lifted into auxiliary rules."""
        self.assertTransformEqual(
            """
            f := 1.
            :- q : not p(f).
            """,
            """
            Ff(1).
            MDF_f.
            :- q: not AUX1.
            AUX1 :- p(FUN); Ff(FUN).
            :- MDF_f; 1 < #count { V: Ff(V) }.
            """,
        )

    def test_unsafe(self):
        """Test unsafe."""
        out = io.StringIO()
        with redirect_stderr(out):
            with self.assertRaisesRegex(
                RuntimeError,
                r"\('rewriting failed', \[\(StatementRule\(.*\), RuntimeError\('rewriting failed'\)\)\]\)",
            ):
                self.assertTransformEqual(
                    """
                    p(X) :- q(Y).
                    """,
                    "",
                )
            captured_output = out.getvalue().strip()
            self.assertEqual(
                captured_output,
                textwrap.dedent("""\
                <string>:1:1-14: error: unsafe variables in:
                  p(X) :- q(Y).
                note: the following variables are unsafe:
                  X"""),
            )

    def test_unsafe_fun(self):
        """Test unsafe assignment."""
        out = io.StringIO()
        with redirect_stderr(out):
            with self.assertRaisesRegex(
                RuntimeError,
                r"\('rewriting failed', \[\(StatementRule\(.*\), RuntimeError\('rewriting failed'\)\)\]\)",
            ):
                self.assertTransformEqual(
                    """
                    f := X :- q(Y).
                    """,
                    "",
                )
            captured_output = out.getvalue().strip()
            self.assertEqual(
                captured_output,
                textwrap.dedent("""\
                <string>:1:1-16: error: unsafe variables in:
                  f := X :- q(Y).
                note: the following variables are unsafe:
                  X"""),
            )

    def test_undefined_operation_fun(self):
        """Test undefined operation in an assignment."""
        out = io.StringIO()
        with redirect_stderr(out):
            self.assertTransformEqual(
                """
                f := a + 1.
                """,
                """
                MDF_f.
                :- MDF_f; 1 < #count { V: Ff(V) }.
                """,
            )
            captured_output = out.getvalue().strip()
            self.assertEqual(
                captured_output,
                textwrap.dedent("""\
                <string>:1:6-11: info: operation undefined in:
                  f := a+1.
                note: the following operations are undefined:
                  a+1"""),
            )

    def test_hamiltonian(self):
        """Test body aggregates with anonymous functional conditions."""
        self.assertTransformEqual(
            """
            next(X) := #some{Y: edge(X,Y)} :- vertex(X).
            start := #min{X: vertex(X)}.
            visited(next(start)).
            visited(next(X)) :- visited(X).
            :- vertex(X), not visited(X).
            """,
            """
            AUX1(X) :- vertex(X); #count { Y: edge(X,Y) } >= 1.
            #count { 0,Fnext(X,Y): Fnext(X,Y): edge(X,Y) } = 1 :- AUX1(X).
            MDF_next(X) :- AUX1(X).
            Fstart(W) :- W = #min { X: vertex(X) }.
            MDF_start :- W = #min { X: vertex(X) }.
            visited(FUN2) :- Fstart(FUN); Fnext(FUN,FUN2).
            visited(FUN) :- visited(X); Fnext(X,FUN).
            :- vertex(X); #false: visited(X).
            :- MDF_next(X0); 1 < #count { V: Fnext(X0,V) }.
            :- MDF_start; 1 < #count { V: Fstart(V) }.
            """,
            intensional_functions={"start/0", "next/1"},
        )
