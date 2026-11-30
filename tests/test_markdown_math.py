import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from check_markdown_math import validate_markdown_math


class GitHubMarkdownMathTests(unittest.TestCase):
    def test_plain_inline_math(self):
        self.assertEqual(validate_markdown_math("$x^2+y^2=z^2$"), [])

    def test_protected_inline_math(self):
        tick = chr(96)
        text = "$" + tick + r"\sum_{i=1}^{n} a_i" + tick + "$"
        self.assertEqual(validate_markdown_math(text), [])

    def test_display_math_block(self):
        text = "$$\n\\sum_{i=1}^{n}i\n$$"
        self.assertEqual(validate_markdown_math(text), [])

    def test_math_fence(self):
        fence = chr(96) * 3
        text = fence + "math\n\\sum_{i=1}^{n}i\n" + fence
        self.assertEqual(validate_markdown_math(text), [])

    def test_unmatched_inline_delimiter_is_rejected(self):
        errors = validate_markdown_math("$x^2")
        self.assertTrue(any("unmatched inline $" in error for error in errors))

    def test_unclosed_display_block_is_rejected(self):
        errors = validate_markdown_math("$$\nx^2")
        self.assertTrue(any("unclosed $$ display block" in error for error in errors))

    def test_malformed_exp_spacing_is_rejected(self):
        errors = validate_markdown_math(r"$\exp!\left(x\right)$")
        self.assertTrue(any("malformed \\exp!" in error for error in errors))

    def test_inline_code_is_not_treated_as_math(self):
        tick = chr(96)
        text = tick + "$not_math$" + tick + " and $x+y$"
        self.assertEqual(validate_markdown_math(text), [])

    def test_dangling_protected_math_is_rejected(self):
        errors = validate_markdown_math("$" + chr(96) + "a_i$")
        self.assertTrue(any("malformed protected inline math" in error for error in errors))

    def test_type_ii_notes_accept_protected_math(self):
        tick = chr(96)
        text = (
            "- [0069 title] - $" + tick + r"\mathcal E_q(B;A)" + tick + "$\n"
            "- [0070 title] - $\\mathcal V(q;A)$\n"
            "- [0071 title] - $" + tick + r"\vartheta=-n(k-h)" + tick + "$\n"
            "- [0072 title] - summary\n"
        )
        self.assertEqual(validate_markdown_math(text), [])

    def test_type_ii_notes_reject_unprotected_math(self):
        tick = chr(96)
        text = (
            "- [0069 title] - $\\mathcal E_q(B;A)$\n"
            "- [0070 title] - $\\mathcal V(q;A)$\n"
            "- [0071 title] - $" + tick + r"\vartheta=-n(k-h)" + tick + "$\n"
            "- [0072 title] - summary\n"
        )
        errors = validate_markdown_math(text)
        self.assertTrue(any("note 0069 has unprotected" in error for error in errors))


if __name__ == "__main__":
    unittest.main()
