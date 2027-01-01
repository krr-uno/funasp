"""Tests for constraints over integer variables with clingcon."""

import importlib.util
import subprocess
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

from clingo_funasp.control import Control as ClingoControl
from clingo_funasp.symbol import Number

from funasp.app import main
from funasp.control import Control
from funasp.core import Library
from funasp.theory import create_clingcon
from funasp.util.ast import RewritingException

ROOT = Path(__file__).parent.parent
EXAMPLES_PATH = ROOT / "examples" / "constraints"

#: The number of models of each example without optimization, or ``None``, and a part
#: of its last model, which is optimal otherwise.
EXAMPLES = {
    "flowshop.lp": (None, "end=16"),
    "flowshop_disjoint.lp": (None, "end=16"),
    "knapsack.lp": (None, "total=13"),
    "n_queens.lp": (92, "row(8)="),
    "purchase.lp": (None, "buy(large)=0 buy(medium)=2 buy(small)=1"),
    "scheduling.lp": (None, "end=6"),
    "send_more_money.lp": (1, "d=7 e=5 m=1 n=6 o=0 r=8 s=9 y=2"),
}

HAS_CLINGCON = importlib.util.find_spec("clingcon") is not None

#: Funasp programs with equivalent clingcon programs, in which the predicate
#: ``fun_f`` represents the function ``f``. Atoms ``aux`` are left out.
EQUIVALENT = {
    "no functions": (
        "p(1..2). {q(1)}. &dom{0..3}=x. &sum{ x : p(_); 1 : q(X), p(X;2) } = y.",
        "p(1..2). {q(1)}. &dom{0..3}=x. &sum{ x : p(_); 1 : q(X), p(X;2) } = y.",
    ),
    "negated intervals": (
        """{p(1..2); r(2)}. q(1..2). &dom{0..2}=x.
        &sum{ x : not p(X..2), not r(1..X), q(X) } = y.
        a :- not &sum{ x : not p(1..2) } <= 1.""",
        """{p(1..2); r(2)}. q(1..2). &dom{0..2}=x.
        &sum{ x : not p(X..2), not r(1..X), q(X) } = y.
        a :- not &sum{ x : not p(1..2) } <= 1.""",
    ),
    "nested negated intervals": (
        "{p(1..3)}. &dom{0..2}=x. &sum{ x : not p((1..2)..3) } = y.",
        "{p(1..3)}. &dom{0..2}=x. &sum{ x : not p((1..2)..3) } = y.",
    ),
    # The literal holds once if there is no value.
    "negated intervals without values": (
        "{p(3)}. q(a). q(0). &dom{0..2}=x. &sum{ x : not p(1..X), q(X); x : not p((3..4)..3) } = y.",
        "{p(3)}. q(a). q(0). &dom{0..2}=x. &sum{ x : q(X); x : not p(3); x } = y.",
    ),
    "negated intervals and anonymous variables": (
        "{p(1,1..2)}. &dom{0..2}=x. &sum{ x : not p(_,1..2) } = y.",
        "{p(1,1..2)}. &dom{0..2}=x. &sum{ x : not p(1,1..2) } = y.",
    ),
    "intervals in arguments of functions": (
        """f(1..2):=1. {p(1)}. &dom{0..2}=x.
        &sum{ x : not p(f(1..3)) } = y. &sum{ x : not not p(f(1..3)) } = z.""",
        """fun_f(1..2,1). {p(1)}. &dom{0..2}=x.
        &sum{ x : not p(1), X=1..2; x } = y. &sum{ x : p(1), X=1..2 } = z.""",
    ),
    "guard": (
        "&int{f\\0}. {f:=1..2}. &dom{0..3}=x. &sum{x} <= f.",
        "{fun_f(1..2)}1. &dom{0..3}=x. &sum{x} <= F :- fun_f(F).",
    ),
    "element without condition": (
        "&int{f\\0}. {f:=1..2}. &dom{0..3}=x. a :- &sum{x;f} <= 3.",
        "{fun_f(1..2)}1. &dom{0..3}=x. a :- &sum{x;F} <= 3, fun_f(F).",
    ),
    "negated guard": (
        "&int{f\\0}. {f:=1..2}. &dom{0..3}=x. a(X) :- X=0..1, not &sum{x} <= f+X.",
        """{fun_f(1..2)}1. &dom{0..3}=x. a(X) :- X=0..1, not aux(X).
        aux(X) :- X=0..1, &sum{x} <= F+X, fun_f(F).""",
    ),
    "doubly negated element": (
        "&int{f\\0}. {f:=1..2}. &dom{0..3}=x. a :- not not &sum{x;f} <= 3.",
        "{fun_f(1..2)}1. &dom{0..3}=x. a :- &sum{x;F} <= 3, fun_f(F).",
    ),
    "element with condition": (
        "&int{f\\1}. t(1..2). {f(X):=1..2 : t(X)}. &dom{0..2}=x. &sum{ f(X)*x : t(X) } = y.",
        """t(1..2). {fun_f(X,1..2)}1 :- t(X). &dom{0..2}=x.
        &sum{ F*x : t(X), fun_f(X,F) } = y.""",
    ),
    "negated condition": (
        """t(1..3). {f(X):=1..2 : t(X), X<3}. g(1):=1. g(2):=3. &dom{0..2}=x.
        &sum{ x : t(X), not f(g(X)) = 2 } = y.""",
        """t(1..3). {fun_f(X,1..2)}1 :- t(X), X<3. fun_g(1,1). fun_g(2,3).
        &dom{0..2}=x. aux(X) :- fun_g(X,G), fun_f(G,2).
        &sum{ x : t(X), not aux(X) } = y.""",
    ),
    "negated condition bound by a function in the head": (
        "&int{f\\1}. f(1):=3. q(1). a. &dom{0..4}=x. &sum{x} >= f(X) :- a : not t(X+Y), q(Y). t(0).",
        "fun_f(1,3). q(1). a. &dom{0..4}=x. &sum{x} >= 3. t(0).",
    ),
    "pool in a condition": (
        "t(1..2). f(1):=2. &dom{0..2}=x. &sum{ x : t(X;f(X)), X=1..2 } = y.",
        """t(1..2). fun_f(1,2). &dom{0..2}=x.
        &sum{ x : t(X), X=1..2; x : t(F), fun_f(X,F), X=1..2 } = y.""",
    ),
    "names of variables": (
        """best:=a. {other:=(a;b)}=1. &dom{0..1}=load(a). &dom{0..1}=load(b).
        &sum{load(other)} > load(best).""",
        """fun_best(a). {fun_other((a;b))}=1. &dom{0..1}=load(a). &dom{0..1}=load(b).
        &sum{load(B)} > load(A) :- fun_other(B), fun_best(A).""",
    ),
    "nested functions and arithmetic": (
        """&int{d\\1}. t(1..2). d(1):=2. d(3):=1. n(1):=3. n(2):=1. &dom{0..3}=x(T) :- t(T).
        &sum{x(T)} >= d(n(T)+1-1)+T-1 :- t(T).""",
        """t(1..2). fun_d(1,2). fun_d(3,1). fun_n(1,3). fun_n(2,1).
        &dom{0..3}=x(T) :- t(T). &sum{x(T)} >= D+T-1 :- t(T), fun_n(T,N), fun_d(N,D).""",
    ),
    "constraints without conditions on the solution": (
        """&int{d\\1}. t(1..2). {d(T):=1..2}=1 :- t(T). &dom{0..d(T)}=x(T) :- t(T).
        a(T) :- t(T), &nsum{d(T)*x(T)} >= 3. &disjoint{x(1)@1;x(2)@d(1)}.""",
        """t(1..2). {fun_d(T,1..2)}=1 :- t(T). &dom{0..D}=x(T) :- fun_d(T,D).
        a(T) :- fun_d(T,D), &nsum{D*x(T)} >= 3.
        &disjoint{x(1)@1;x(2)@D} :- fun_d(1,D).""",
    ),
    "values of integer functions": (
        r"""&int{f\1}. p(1,2). p(2,a). f(X):=Y :- p(X,Y). &dom{0..3}=x.
        &sum{x} >= f(X) :- p(X,_).""",
        "p(1,2). p(2,a). fun_f(1,2). &dom{0..3}=x. &sum{x} >= 2.",
    ),
    "declared function without a rule": (
        r"&int{f\0}. &dom{0..1}=x. &sum{x} >= f. a :- not &sum{f} >= 0.",
        "&dom{0..1}=x. a.",
    ),
    "negated constraints with intervals in functions": (
        r"""&int{f\1}. f(1):=2. f(2):=3. q(1..3). &dom{2..4}=x.
        a :- not &sum{x} <= f(1..2). b :- not &sum{x} <= f(1..0).
        c(X) :- q(X), not &sum{x} <= f(X..2). d :- not &sum{x; -f(1..2)} <= 0.
        e :- not not &sum{x} <= f(1..2).""",
        """fun_f(1,2). fun_f(2,3). q(1..3). &dom{2..4}=x.
        a :- not &sum{x} <= 2. b. c(1) :- not &sum{x} <= 2. c(2) :- not &sum{x} <= 3.
        c(3). d :- not &sum{x} <= 2. e :- &sum{x} <= 3.""",
    ),
    "negated constraint with an undefined value": (
        r"&int{f\1}. f(1):=5. &dom{1..2}=x. a :- not &sum{x} <= f(1..2).",
        "fun_f(1,5). &dom{1..2}=x. a.",
    ),
    "negated constraint with nested intervals": (
        r"""&int{f\1}. f(1):=2. f(2):=2. f(3):=3. &dom{2..3}=x.
        a :- not &sum{x} <= f(f(1..2)..3). b :- not &sum{x} <= f((2..3)..3).""",
        """fun_f(1..2,2). fun_f(3,3). &dom{2..3}=x.
        a :- not &sum{x} <= 2. b :- not &sum{x} <= 2.""",
    ),
    "negated constraint with an interval in a name": (
        r"f(1..2):=1. f(3):=2. &dom{1..2}=x(1). &dom{1..2}=x(2). a :- not &sum{x(f(2..3))} <= 1.",
        """fun_f(1..2,1). fun_f(3,2). &dom{1..2}=x(1). &dom{1..2}=x(2).
        a :- not &sum{x(1)} <= 1. a :- not &sum{x(2)} <= 1.""",
    ),
    "function in show": (
        "f:=x. &dom{0..1}=x. &dom{1}=y. &show{f}.",
        "fun_f(x). &dom{0..1}=x. &dom{1}=y. &show{x}.",
    ),
    "show": (
        "x:=1. &dom{0..1}=x(1). &dom{2}=y. &show{x/1}.",
        "fun_x(1). &dom{0..1}=x(1). &dom{2}=y. &show{x/1}.",
    ),
    "undefined arithmetic in a name": (
        "a:=c. b:=1. &dom{0..1}=x(2). &sum{x(a+1)} >= 5. &sum{x(b+1)} >= x(2).",
        "fun_a(c). fun_b(1). &dom{0..1}=x(2).",
    ),
    "undefined arithmetic in a body": (
        "p(1;c). &dom{0..1}=x(2). q(X) :- p(X), &sum{x(X+1)} >= 0.",
        "p(1;c). &dom{0..1}=x(2). q(1).",
    ),
    "undefined arithmetic in a negated constraint": (
        "p(1;c). &dom{0..1}=x(2). q(X) :- p(X), not &sum{x(X+1)} >= 1.",
        "p(1;c). &dom{0..1}=x(2). q(c). q(1) :- &sum{x(2)} <= 0.",
    ),
    "undefined arithmetic in an element with condition": (
        "p(1;c). &dom{0..1}=x(2). &dom{0..2}=y. &sum{x(X+1) : p(X)} = y.",
        "p(1;c). &dom{0..1}=x(2). &dom{0..2}=y. &sum{x(2)} = y.",
    ),
    "nested arithmetic in names": (
        "f(1):=2. p(1). &dom{0..1}=x(4,g(3),1). &sum{x((f(X)+0)*2,g(f(X)+X),2-1)} >= 1 :- p(X).",
        "fun_f(1,2). p(1). &dom{1}=x(4,g(3),1).",
    ),
    "function and arithmetic binding other variables": (
        """p(1;c). q(1). &dom{0..1}=x(2). g(Y):=1 :- q(Y).
        s(g(X)) :- p(X), q(Y), not &sum{x(g(Y)+X)} >= 1.""",
        """p(1;c). q(1). &dom{0..1}=x(2). fun_g(1,1).
        s(1) :- &sum{x(2)} <= 0.""",
    ),
    "names that are not functions": (
        '&dom{1..2}=(a,1). &dom{0..1}="s". &dom{3}=y. &sum{(a,1)} > "s".',
        '&dom{1..2}=(a,1). &dom{0..1}="s". &dom{3}=y. &sum{(a,1)} > "s".',
    ),
}


def funasp_models(program: str) -> list[list[str]]:
    """Return the sorted models of a funasp program."""
    control = Control(Library(), ["0"])
    control.parse_string(program)
    control.ground()
    return sorted(
        sorted(
            [
                *map(str, model.predicate_symbols(shown=True)),
                *map(str, model.function_symbols(shown=True)),
            ]
        )
        for model in control.solve()
    )


def clingcon_models(program: str) -> list[list[str]]:
    """Return the sorted models of a clingcon program."""

    def convert(symbol) -> str:
        """Convert an atom ``fun_f(t,v)`` or ``__csp(x,v)`` to ``f(t)=v``."""
        *arguments, value = map(str, symbol.arguments or [""])
        if symbol.name == "__csp":
            return f"{arguments[0].strip('"')}={value}"
        if symbol.name.startswith("fun_"):
            term = f"({','.join(arguments)})" if arguments else ""
            return f"{symbol.name.removeprefix('fun_')}{term}={value}"
        return str(symbol)

    library = Library()
    theory = create_clingcon(library)
    control = ClingoControl(library.library, ["0"])
    theory.register(control)
    theory.rewrite_string(library.library, control, program)
    control.ground()
    theory.prepare(control)
    with control.start_solve(yield_=True, on_model=theory.on_model) as handle:
        return sorted(
            sorted(
                convert(symbol)
                for symbol in model.symbols(shown=True)
                if symbol.name != "aux"
            )
            for model in handle
        )


@unittest.skipUnless(HAS_CLINGCON, "clingcon is not installed")
class TestClingcon(unittest.TestCase):
    """Tests that solve programs with clingcon."""

    def test_equivalent_programs(self):
        """Functions in constraints have the same meaning as predicates."""
        for name, (program, expected) in EQUIVALENT.items():
            with self.subTest(name):
                models = funasp_models(program)
                self.assertTrue(models)
                self.assertEqual(models, clingcon_models(expected))

    def test_examples(self):
        """The examples have the expected solutions."""
        files = {path.name for path in EXAMPLES_PATH.glob("*.lp")}
        self.assertEqual(files, set(EXAMPLES))
        for name, (number, expected) in EXAMPLES.items():
            with self.subTest(name):
                control = Control(Library(), ["0"])
                control.parse_files([str(EXAMPLES_PATH / name)])
                control.ground()
                models = [str(model) for model in control.solve()]
                self.assertIn(expected, models[-1])
                if number is not None:
                    self.assertEqual(len(models), number)

    def test_optimization(self):
        """The last model is optimal, and the cost is not among the symbols."""
        for translate in ("0", "10000"):
            with self.subTest(translate=translate):
                control = Control(Library(), ["0"])
                control.parse_string(
                    "&int{c\\1}. c(1):=3. c(2):=1. &dom{0..2}=n(X) :- X=1..2. "
                    "&sum{n(1);n(2)} >= 3. &minimize{c(X)*n(X) : X=1..2}."
                )
                control.clingo_control.config.clingcon.translate_opt.value = translate
                control.ground()
                *_, last = map(str, control.solve())
                self.assertEqual(last, "c(1)=3 c(2)=1 n(1)=1 n(2)=2")

    def test_program_parts(self):
        """Constraints can be added and solved in several steps."""
        control = Control(Library(), ["0"])
        control.parse_string("&int{f\\0, g\\1}. f:=1. #program step(t). g(t):=t.")
        control.parse_string("&dom{0..3}=x. #program step(t). &sum{x} >= g(t)+f.")
        number = lambda n: Number(control.library.library, n)
        control.ground()
        self.assertEqual(len(list(control.solve())), 4)
        for step, expected in ((1, 2), (2, 1)):
            control.ground([("step", [number(step)])])
            self.assertEqual(len(list(control.solve())), expected)

    def test_integer_functions_in_parts(self):
        """Declarations are kept for later calls."""
        control = Control(Library(), ["0"])
        control.parse_string(r"&int { f\0 }.")
        control.parse_string("{f:=(1;a)}=1. &dom{0..2}=x.")
        control.parse_string("&sum{x} >= f.")
        control.ground()
        self.assertEqual(sorted(map(str, control.solve())), ["f=1 x=1", "f=1 x=2"])

    def test_statistics(self):
        """The statistics of clingcon are passed to the callback."""
        control = Control(Library(), ["0", "--stats"])
        control.parse_string("&dom{0..3}=x.")
        control.ground()
        keys: list[str] = []
        list(control.solve(on_stats=lambda _, accu: keys.extend(accu)))
        self.assertIn("Clingcon", keys)

    def test_statistics_without_callback(self):
        """The statistics of clingcon are also added to those of the control."""
        control = Control(Library(), ["0", "--stats"])
        control.parse_string("&dom{0..3}=x.")
        control.ground()
        self.assertEqual(len(list(control.solve())), 4)
        self.assertIn("Clingcon", control.clingo_control.stats["user_accu"])

    def test_variable_names(self):
        """Variables can also be tuples and strings or have a sign."""
        self.assertEqual(
            funasp_models('&dom{1}=(a,1). &dom{2}="s". &dom{3}= -x. &dom{4}=y(1).'),
            [["(a,1)=1", "-x=3", "s=2", "y(1)=4"]],
        )

    def test_errors(self):
        """Errors have the location of the constraint."""
        cases = {
            "a.\n&sum{x,1}=1.": "2:1-13: error: Invalid Syntax: theory elements",
            "a.\n&sum(1;2){x}=1.": "2:1-15: error: the name of a constraint cannot have a pool",
            "f(1):=1. &int{f\\1}.\n&sum{f({a})}=1.": "2:6-12: error: invalid arguments",
            "f:=1.\n&sum{x} <= 2*f.": "2:14-15: error: function 'f\\0' must be an integer",
            "g(1):=1.\na :- not &sum{(g(1)+1)*x} = 1.": "2:16-20: error: function 'g\\1'",
            "v:=x.\n&dom{1..2} = v.": "2:14-15: error: function 'v\\0' cannot occur on "
            "the right of '&dom'",
            "&int{v\\1}. v(1):=1.\n&dom{1..2} = v(1).": "2:14-18: error: function 'v\\1' "
            "cannot occur on the right of '&dom'",
            "l:=1.\n&dom{l..2} = x.": "2:6-7: error: function 'l\\0' must be an integer",
        }
        for program, expected in cases.items():
            with self.subTest(program):
                with self.assertRaises(RewritingException) as context:
                    funasp_models(program)
                self.assertIn(expected, str(context.exception))

    def test_arithmetic_with_intervals_in_functions(self):
        """Undefined arithmetic in names is ignored also if a function has an interval."""
        facts = "f(1):=a. f(2):=1. f(3):=2. &dom{0..1}=x(2). &dom{1}=x(3). "
        values = "f(1)=a f(2)=1 f(3)=2"
        cases = {
            "&sum{ x(f(1..2)+1) } >= 1.": [f"{values} x(2)=1 x(3)=1"],
            "b :- not &sum{ x(f(2..3)+1) } >= 1.": [
                f"b {values} x(2)=0 x(3)=1",
                f"{values} x(2)=1 x(3)=1",
            ],
            "b :- not &sum{ x(f(1..3)+1) } >= 1.": [
                f"b {values} x(2)=0 x(3)=1",
                f"b {values} x(2)=1 x(3)=1",
            ],
        }
        for program, expected in cases.items():
            with self.subTest(program):
                control = Control(Library(), ["0"])
                control.parse_string(facts + program)
                control.ground()
                models = [" ".join(str(m).split()) for m in control.solve()]
                self.assertCountEqual(models, expected)
        with self.assertRaises(RuntimeError):
            funasp_models("f:=1. &sum{ x(f+(1..2)) } >= 1.")

    def test_failed_calls(self):
        """A call that fails does not make a control use clingcon."""
        control = Control(Library(), ["0", "--stats"])
        with self.assertRaises(RewritingException):
            control.parse_string("f := 1. p(f) ; q. &sum{x} <= 3.")
        control.parse_string("#theory t { a {}; &sum/0 : a, any }. &sum{x}.")
        control.ground()
        keys: list[str] = []
        models = control.solve(on_stats=lambda _, accu: keys.extend(accu))
        self.assertEqual(list(map(str, models)), [""])
        self.assertNotIn("Clingcon", keys)

    def test_own_atoms(self):
        """Programs may define some theory atoms of clingcon themselves."""
        control = Control(Library(), ["0"])
        control.parse_string("""
            #theory t { x { + : 0, binary, left }; &sum/0 : x, {<=}, x, any }.
            f := a. &dom { 0..1 } = y.
            &sum { f } <= 1.
            &dom { 0..1 } = z :- &sum { f } <= 1.
            """)
        control.parse_string("&sum { g } <= 1. g := b. &diff { y-z } <= 0.")
        lines = control.get_rewritten_program().splitlines()
        self.assertIn("&sum { FUN } <= 1 :- Ff(FUN).", lines)
        self.assertIn("&sum { FUN } <= 1 :- Fg(FUN).", lines)
        self.assertTrue(any("&__diff_h" in line for line in lines))
        control.ground()
        models = [str(model) for model in control.solve()]
        # The atom ``&sum`` is always true, and ``y <= z``.
        self.assertEqual(len(models), 3)

    def test_interval(self):
        """Intervals in names are rejected as in clingcon."""
        with self.assertRaisesRegex(RuntimeError, "rewriting failed"):
            funasp_models("&sum{x(1..2)}=1.")

    def test_app(self):
        """The application prints variables and passes options to clingcon."""
        result = subprocess.run(
            [
                sys.executable,
                "funasp",
                EXAMPLES_PATH / "scheduling.lp",
                "--quiet=1",
                "--translate-opt=0",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(result.stderr, "")
        self.assertRegex(
            result.stdout,
            r"late\(\w\).*\nAssignment:\nmachine\(a\)=\d.* end=6 start\(a\)=\d.*\nCost: 6\n",
        )


class TestWithoutClingcon(unittest.TestCase):
    """Tests that do not need clingcon."""

    def test_not_installed(self):
        """Constraints are reported, and other programs work."""
        with patch("funasp.theory.import_module", side_effect=ImportError):
            self.assertEqual(funasp_models("f:=1."), [["f=1"]])
            with self.assertRaises(RewritingException) as context:
                funasp_models("a.\n&sum{x}=1.")
            self.assertIn(
                "2:1-10: error: '&sum' is a constraint of clingcon",
                str(context.exception),
            )
            self.assertIn("not installed", str(context.exception))
            # Clingcon for clingo 6 does not define this atom.
            with self.assertRaises(RuntimeError) as context:
                funasp_models("&heuristic{x}=1.")
            self.assertNotIn("clingcon", str(context.exception))
            code = main(["--outf=3", str(ROOT / "examples" / "family.lp")])
            self.assertEqual(code, 10)

    def test_own_theory(self):
        """Programs can define theory atoms, also with the names of clingcon."""
        library = Library()
        control = Control(library)
        control.parse_string("""
            #theory t {
                x { + : 0, binary, left };
                &sum/0 : x, {<=}, x, any;
                &dir/0 : x, directive
            }.
            """)
        control.parse_string("""
            f:=1. {g:=1..2}.
            &sum { f+x } <= f.
            &dir { g }.
            #defined t/0.
            """)
        control.ground()
        atoms = sorted(map(str, control.clingo_control.base.theory))
        self.assertEqual(len(atoms), 2)
        self.assertRegex(atoms[0], r"&dir *\{ *1: .*; *2: .*\}")
        self.assertRegex(atoms[1], r"&sum *\{ *\(?1 ?\+ ?x\)? *\} <= 1")
