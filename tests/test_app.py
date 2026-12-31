import json, subprocess, importlib.util
from os import PathLike
from pathlib import Path
import unittest

try:
    SOURCE_CODE_PRESENT = True
except ImportError:
    SOURCE_CODE_PRESENT = False

from tests.examples import EXAMPLES

TEST_EXAMPLES_PATH = Path(__file__).parent / "examples"

APP_NAME = "funasp"


class TestControl(unittest.TestCase):

    def execute_app(
        self, files: PathLike, extra_args: list[str] | None = None
    ) -> tuple[str, str, int]:
        """Execute app."""
        args = [str(file) for file in files] + ["0"]
        if extra_args:
            args = extra_args + args
        if importlib.util.find_spec("coverage") is not None:
            command = [
                "coverage",
                "run",
                "-a",
                "--data-file=.coverage.my",
                APP_NAME,
                *args,
            ]
        else:
            command = [APP_NAME, *args]
        result = subprocess.run(command, capture_output=True, text=True)
        return result.stdout, result.stderr, result.returncode

    def assert_models(
        self,
        files: PathLike,
        expected_models,
        *,
        allow_errors: bool = False,
        extra_args: list[str] | None = None,
    ):
        """Assert models."""
        models = []
        line_number = 0
        output, error, _ = self.execute_app(files, extra_args)
        if not allow_errors:
            self.assertEqual(error.strip(), "")
        result = None
        for line in output.strip().splitlines():
            line = line.strip()
            if line.startswith("Answer"):
                line_number = 1
                continue
            if line in {"SATISFIABLE", "UNSATISFIABLE"}:
                result = line
                line_number = 0
                continue
            if line_number == 1:
                line_number += 1
                models.append(line)
            elif line_number == 2 and line == "Assignment:":
                line_number += 1
            elif line_number == 3:
                line_number += 1
                # Clingo sorts numbers by value and not by their digits.
                line = " ".join(sorted(line.split()))
                models[-1] = f"{models[-1]}\n{line}".strip()
            elif line_number > 1:  # pragma: no cover
                self.fail(f"unexpected line: {line}")
        self.assertIsNotNone(result, "Expected SATISFIABLE or UNSATISFIABLE in output")
        self.assertEqual(result, "SATISFIABLE" if expected_models else "UNSATISFIABLE")
        # print(models)
        self.assertCountEqual(models, expected_models)

    def test_app(self):
        """Test app."""
        examples = EXAMPLES
        # examples += [
        #     Example([TEST_EXAMPLES_PATH / "ex02_fun_fact.lp"], ["f=1"]),
        # ]
        for i, example in enumerate(examples):
            file_names = [f.name for f in example.files]
            with self.subTest(f"{i}: {file_names}"):
                self.assert_models(example.files, example.models)

    # def test_syntactic_error(self):
    #     output, err = self.execute_app([TEST_EXAMPLES_PATH / "ex01_syntactic_error.lp"])
    #     self.assertEqual(output.strip(), "")
    #     self.assertEqual(
    #         list(map(lambda x: x.strip(), err.splitlines()[0].strip().split(":")[1:])),
    #         [
    #             "1",
    #             "1-7",
    #             "error",
    #             "syntax error, unexpected comparison a>5 in the head. Assignments are of the form 'FUNCTION = TERM'.",
    #         ],
    #     )
    #     self.assertEqual(
    #         err.splitlines()[1].strip(), "*** ERROR: (fasp): parsing failed"
    #     )

    # def test_prefix_option(self):
    #     example_file = TEST_EXAMPLES_PATH / "ex02_fun_fact.lp"

    #     # Run with default prefix (F)
    #     output_default, _ = self.execute_app([example_file])

    #     # Run with custom prefix
    #     args = [str(example_file), "--prefix=G", "0"]
    #     output_io = io.StringIO()
    #     err_io = io.StringIO()
    #     with contextlib.redirect_stdout(output_io):
    #         with contextlib.redirect_stderr(err_io):
    #             main(args)
    #     output_custom = output_io.getvalue()

    #     # Ensure outputs are equal even when prefix changes
    #     self.assertEqual(output_default, output_custom)

    def test_app_syntax_error(self):
        """Test app syntax error."""
        example_file = TEST_EXAMPLES_PATH / "syntax_error.lp"

        out, err, code = self.execute_app([example_file])
        self.assertEqual(
            err.count("error: expected one of ',' ';' '.' but got <eof>"), 1
        )
        self.assertEqual(err.count("error:"), 1)
        self.assertIn("*** ERROR: (fasp): parsing failed", err)
        self.assertEqual(code, 65)

    def test_app_unsafe(self):
        """Test app unsafe."""
        example_file = TEST_EXAMPLES_PATH / "unsafe.lp"

        # NOTE: No Error raised? app.py line:67-68
        out, err, code = self.execute_app([example_file])
        self.assertIn("UNKNOWN", out)
        self.assertIn("*** ERROR: (fasp): rewriting failed", err)
        self.assertEqual(code, 65)

    def test_app_undefined_function(self):
        """Test app undefined function."""
        example_file = TEST_EXAMPLES_PATH / "undefined_function.lp"

        # NOTE: No Error raised? app.py line:67-68
        out, err, _ = self.execute_app([example_file])
        self.assertIn("undefined intensional function a\\0", err)
        self.assert_models(
            [example_file],
            [""],
            allow_errors=True,
        )

    def test_constants(self):
        """Constants are evaluated and can be overridden with ``-c``."""
        files = [TEST_EXAMPLES_PATH / "constants.lp"]
        self.assert_models(files, [f"q(1) q(2) q(3)\nf={i}" for i in (1, 2, 3)])
        self.assert_models(
            files,
            [f"q(1) q(2)\nf={i}" for i in (1, 2)],
            extra_args=["-c", "n=2"],
        )

    def test_prefix_and_print_rewrite(self):
        """Test prefix and print rewrite."""
        example_file = TEST_EXAMPLES_PATH / "ex02_fun_fact.lp"

        # Rewrite with default prefix (F)
        rewrite_default, _, _ = self.execute_app([example_file], ["--mode=rewrite"])

        # Rewrite with custom prefix (G)
        rewrite_custom, _, _ = self.execute_app(
            [example_file], ["--mode=", "rewrite", "--prefix-fun=G"]
        )

        # Both rewrites should be non-empty
        self.assertTrue(rewrite_default.strip())
        self.assertTrue(rewrite_custom.strip())

        # Default should contain F-prefixed predicates
        self.assertIn("F", rewrite_default)

        # Custom should contain G-prefixed predicates
        self.assertIn("G", rewrite_custom)

        # Rewrites must differ
        self.assertNotEqual(rewrite_default, rewrite_custom)

    def test_print_assignments(self):
        """Assignments are printed with clingo's template for assignments."""
        files = [TEST_EXAMPLES_PATH / "assignments.lp"]
        cases = {
            "default": ([], 'p\nAssignment:\nc=1 f(2)=3 f(10)=(a,"b c")\n'),
            "prefix": (
                ["--prefix-fun=G"],
                'p\nAssignment:\nc=1 f(2)=3 f(10)=(a,"b c")\n',
            ),
            "template": (
                ["--out-assign=Values:,__csp/2:%0 := %1"],
                'p\nValues:\nc := 1 f(2) := 3 f(10) := (a,"b c")\n',
            ),
        }
        for name, (options, expected) in cases.items():
            with self.subTest(name):
                output, error, _ = self.execute_app(files, options)
                self.assertEqual(error, "")
                self.assertIn(expected, output)
        output, _, _ = self.execute_app(files, ["--outf=2"])
        self.assertEqual(
            json.loads(output)["Call"][0]["Witnesses"][0]["Value"],
            ["p", '__csp("c",1)', "__csp(f(2),3)", '__csp(f(10),(a,"b c"))'],
        )
