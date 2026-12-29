"""
Comparison with a reference translation on random programs.

Set the environment variable ``FUNASP_RANDOM_PROGRAMS`` to check more programs than by
default, and ``FUNASP_RANDOM_SEED`` to start with another seed.
"""

import os
import unittest
from itertools import islice

from clingo_funasp.control import Control as ClingoControl

from funasp.control import Control
from funasp.core import Library
from tests.random_programs import FUNCTIONS, random_program

#: Programs with more answer sets are skipped.
MAX_MODELS = 500


def _expected(program: str) -> list[str]:
    """Return the answer sets of a plain program, with functions as assignments."""
    library = Library()
    control = ClingoControl(library.library, ["0"], logger=library.clingo_logger)
    control.parse_string(program)
    control.ground()
    result: list[str] = []
    prefixed = {f"value_{name}": name for name in FUNCTIONS}
    with control.start_solve(yield_=True) as handle:
        for model in islice(handle, MAX_MODELS + 1):
            atoms: list[str] = []
            for symbol in model.symbols(atoms=True):
                if symbol.name in prefixed:
                    *arguments, value = map(str, symbol.arguments)
                    text = f"({','.join(arguments)})" if arguments else ""
                    atoms.append(f"{prefixed[symbol.name]}{text}={value}")
                elif not symbol.name.startswith("aux"):
                    atoms.append(str(symbol))
            result.append(" ".join(sorted(atoms)))
    return sorted(result)


def _actual(program: str) -> list[str]:
    """Return the answer sets that funasp computes."""
    control = Control(Library(), ["0"])
    control.parse_string(program)
    control.ground()
    return sorted(
        " ".join(
            sorted(
                [
                    *map(str, model.predicate_symbols(atoms=True)),
                    *map(str, model.function_symbols(atoms=True)),
                ]
            )
        )
        for model in control.solve()
    )


class TestRandomPrograms(unittest.TestCase):

    def test_answer_sets(self):
        """Random programs have the same answer sets as their translations."""
        first = int(os.environ.get("FUNASP_RANDOM_SEED", 0))
        number = int(os.environ.get("FUNASP_RANDOM_PROGRAMS", 500))
        for seed in range(first, first + number):
            program, translation = random_program(seed)
            expected = _expected(translation)
            if len(expected) > MAX_MODELS:
                continue
            with self.subTest(seed=seed, program=program):
                self.assertEqual(_actual(program), expected)
