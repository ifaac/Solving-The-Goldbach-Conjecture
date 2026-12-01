import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from check_markdown_math import validate_markdown_math


class GitHubMarkdownMathTests(unittest.TestCase):
    def test_protected_inline_math(self):
        tick = chr(96)
        text = "$" + tick + r"\sum_{i=1}^{n} a_i" + tick + "$"
        self.assertEqual(validate_markdown_math(text), [])

    def test_unprotected_inline_math_is_rejected(self):
        errors = validate_markdown_math("$\\sum_{i=1}^{n} a_i$")
        self.assertTrue(any("unprotected inline math" in error for error in errors))

    def test_display_math_block(self):
        text = "$$\n\\sum_{i=1}^{n}i\n$$"
        self.assertEqual(validate_markdown_math(text), [])

    def test_multiple_display_blocks(self):
        text = "$$\nx=1\n$$\n\n$$\ny=2\n$$"
        self.assertEqual(validate_markdown_math(text), [])

    def test_tex_brace_delimiters_are_accepted(self):
        text = "$$\n\\left\\{x\\right\\}\n$$"
        self.assertEqual(validate_markdown_math(text), [])

    def test_raw_less_than_sign_is_rejected(self):
        text = "$$\nx < y\n$$"
        errors = validate_markdown_math(text)
        self.assertTrue(any("less-than relation inside Markdown math" in error for error in errors))

    def test_tex_braces_and_less_than_command_are_accepted(self):
        text = "$$\n\\left\\{x \\lt y\\right\\}\n$$"
        self.assertEqual(validate_markdown_math(text), [])

    def test_math_fence_is_accepted_and_validated(self):
        fence = chr(96) * 3
        text = (
            fence + "math\n"
            + "\\mathcal D_n(X_n)=\\left\\{(p,q)\\in\\mathcal D_n:"
            + "\\sqrt{n}\\lt p\\lt q\\le X_n\\right\\}\n"
            + fence
        )
        self.assertEqual(validate_markdown_math(text), [])

    def test_invalid_relation_inside_math_fence_is_rejected(self):
        fence = chr(96) * 3
        text = fence + "math\nx < y\n" + fence
        errors = validate_markdown_math(text)
        self.assertTrue(any("less-than relation inside Markdown math" in error for error in errors))

    def test_unmatched_inline_delimiter_is_rejected(self):
        errors = validate_markdown_math("$x^2")
        self.assertTrue(any("unmatched inline dollar delimiter" in error for error in errors))

    def test_unclosed_display_block_is_rejected(self):
        errors = validate_markdown_math("$$\nx^2")
        self.assertTrue(any("unclosed display-math block" in error for error in errors))

    def test_malformed_exp_spacing_is_rejected(self):
        tick = chr(96)
        text = "$" + tick + r"\exp!\left(x\right)" + tick + "$"
        errors = validate_markdown_math(text)
        self.assertTrue(any("malformed \\exp!" in error for error in errors))

    def test_unprotected_asymptotic_notation_is_rejected(self):
        errors = validate_markdown_math("The remainder is o(n).")
        self.assertTrue(any("unprotected mathematical notation" in error for error in errors))

    def test_unprotected_powers_and_subscripts_are_rejected(self):
        errors = validate_markdown_math("The bound is n^2 and A_b.")
        self.assertTrue(any("unprotected mathematical notation" in error for error in errors))

    def test_unprotected_tex_commands_and_greek_are_rejected(self):
        errors = validate_markdown_math(r"The term is \sum_n \eta_n.")
        self.assertTrue(any("unprotected mathematical notation" in error for error in errors))

    def test_protected_math_not_flagged_by_unprotected_scan(self):
        tick = chr(96)
        text = "The remainder is $" + tick + r"o(n)" + tick + "$."
        self.assertEqual(validate_markdown_math(text), [])

    def test_inline_code_is_not_treated_as_math(self):
        tick = chr(96)
        text = tick + "$not_math$" + tick + " and " + "$" + tick + "x+y" + tick + "$"
        self.assertEqual(validate_markdown_math(text), [])

    def test_dangling_protected_math_is_rejected(self):
        tick = chr(96)
        errors = validate_markdown_math("$" + tick + "a_i$")
        self.assertTrue(any("malformed protected inline math" in error for error in errors))

    def test_backslash_display_delimiters_are_rejected(self):
        errors = validate_markdown_math(r"\[x+y\]")
        self.assertTrue(any("backslash-bracket delimiters" in error for error in errors))

    def test_math_in_heading_is_rejected(self):
        errors = validate_markdown_math("# $x+y$")
        self.assertTrue(any("headings must be plain prose" in error for error in errors))

    def test_readme_domain_uses_verified_html_math_presentation(self):
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        rendered_domain = (
            '<p align="center"><strong>𝒟<sub>n</sub>(X<sub>n</sub>) = '
            '{ (<i>p</i>, <i>q</i>) ∈ 𝒟<sub>n</sub> : √<i>n</i> &lt; '
            '<i>p</i> &lt; <i>q</i> ≤ <i>X</i><sub>n</sub> }</strong></p>'
        )
        self.assertIn(rendered_domain, readme)

    def test_readme_editing_policy_is_present(self):
        policy = (ROOT / "AGENTS.md").read_text(encoding="utf-8")
        self.assertIn("Mandatory gate before editing", policy)
        self.assertIn(".github/README_MATH_RULES.yml", policy)
        self.assertIn("python scripts/check_markdown_math.py README.md", policy)
        self.assertIn("inspect the rendered repository home page", policy)

    def test_versioned_readme_math_rules_cover_required_checks(self):
        rules = (ROOT / ".github" / "README_MATH_RULES.yml").read_text(encoding="utf-8")
        self.assertIn("inline_math: protected_dollar_backtick", rules)
        self.assertIn("reject_math_in_headings: true", rules)
        self.assertIn("reject_raw_less_than_inside_tex: true", rules)
        self.assertIn("prefer_semantic_html_unicode_for_unambiguous_front_page_math: true", rules)
        self.assertIn("python scripts/check_markdown_math.py README.md", rules)

    def test_repository_readme_obeys_global_rule(self):
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertEqual(validate_markdown_math(readme), [])


if __name__ == "__main__":
    unittest.main()
