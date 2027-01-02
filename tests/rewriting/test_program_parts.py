import unittest

from funasp.ast import RewriteContext, parse_string
from funasp.ast._rewritings.program_parts import ProgramParts
from funasp.ast._rewritings.types import SymbolSignature
from funasp.core import Library


class TestProgramParts(unittest.TestCase):
    """Test the description of the parts of a program."""

    def setUp(self):
        library = Library()
        self.context = RewriteContext(library)
        statements = parse_string(
            library,
            "f := 1. #program p(a). f := 2. g := a. #program q. #program p(b). g := b.",
        )
        # The parser starts a program with a directive for the part base.
        f, g = SymbolSignature("f", 0), SymbolSignature("g", 0)
        assigned = [(), {f}, (), {f}, {g}, (), (), {g}]
        self.assertEqual(len(statements), len(assigned))
        self.program = ProgramParts(self.context, zip(statements, assigned))
        self.functions = f, g

    def test_sections(self):
        """Each directive starts a section, and its parameters are set for it."""
        seen = [
            (section.part.name, self.context.program_parameters)
            for section in self.program.enter_sections(self.context)
            if section.statements
        ]
        expected = [("base", ()), ("p", ("a",)), ("q", ()), ("p", ("b",))]
        self.assertEqual(seen, expected)
        self.assertEqual(self.context.program_parameters, ())

    def test_parts(self):
        """Sections with the same name and number of parameters form one part."""
        f, g = self.functions
        self.assertEqual(list(self.program.parts), [("base", 0), ("p", 1), ("q", 0)])
        part = self.program.parts["p", 1]
        self.assertEqual(part.parameters, ("a",))
        self.assertEqual(part.predicates, {f: "MDF_f_p", g: "MDF_g_p"})
        self.assertIs(self.program.only_part(g), part)
        self.assertIsNone(self.program.only_part(f))


if __name__ == "__main__":
    unittest.main()
