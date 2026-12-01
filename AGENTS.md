# Repository instructions for AI editors

## Mandatory gate before editing `README.md`

Read this file and `.github/README_MATH_RULES.yml` before every change to the root `README.md`. The YAML file is the versioned formatting contract; these instructions explain how to apply it. These rules apply to every README edit, including edits described as small, cosmetic, or formatting-only.

### Rendering rules

1. **Write for the rendered GitHub repository home page, not merely for the raw Markdown source.** A mathematically correct TeX string that appears broken or as source text on the home page is not acceptable.
2. Keep Markdown headings as plain prose. Never put TeX, dollar delimiters, or a displayed equation in a heading. Put the equation in the body below the heading.
3. For inline TeX, use the repository's protected form: a dollar sign, a backtick, the TeX expression, a backtick, and a dollar sign. Do not use bare single-dollar inline math.
4. For ordinary display TeX, put each `$$` delimiter on its own line and put the complete expression between them. Never attach a delimiter to a heading or prose line.
5. Inside TeX math, do not type a raw less-than sign. Use `\\lt`. Keep TeX braces balanced; use proper commands such as `\\left\\{` and `\\right\\}` only when the expression is actually being rendered as TeX.
6. **For a front-page formula whose visible rendering must be unambiguous, prefer semantic HTML plus Unicode mathematical symbols**, as used for the `\\mathcal D_n(X_n)` domain in the current README. Use `<sub>` / `<sup>` for indices and powers, and HTML entities such as `&lt;` and `&gt;` for comparison signs. Do not put raw TeX inside that HTML presentation.
7. Never paste escaped or truncated chat output into the README. Check the complete expression, opening and closing delimiters, braces, subscripts, superscripts, and relation symbols.

### Required verification for every README edit

Run these commands from the repository root:

```sh
python scripts/check_markdown_math.py README.md
python -m unittest discover -s tests -p "test_*.py" -v
python scripts/check_markdown_math.py --all-markdown
```

All commands must pass before the edit is considered ready. The GitHub Actions workflow `Check GitHub Markdown mathematics` must also pass on the commit. It contains a dedicated README check as well as a repository-wide Markdown check.

Finally, inspect the rendered repository home page at:

`https://github.com/ifaac/Solving-The-Goldbach-Conjecture`

Do not claim the rendered page was visually verified unless it was actually inspected. A passing source checker and CI run verify the enforced markup rules; they do not, by themselves, prove what a user's browser displays.

### Scope and honesty

- Make only the requested README change; do not rewrite research claims while fixing formatting.
- Do not silently weaken, skip, or delete a failing check to make CI green.
- If the rendered result cannot be inspected, say so plainly and do not call the visual-rendering issue fixed.
- Preserve the repository's existing mathematical notation conventions unless this file is deliberately revised and its tests are updated in the same change.
