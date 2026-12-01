#!/usr/bin/env python3
"""Enforce one consistent, GitHub-safe mathematics style in Markdown files."""

from __future__ import annotations

import re
import sys
from pathlib import Path

TICK = chr(96)
PROTECTED_INLINE = re.compile(
    r"(?<!\\)\$" + re.escape(TICK) + r"([^" + re.escape(TICK) + r"\n]+)"
    + re.escape(TICK) + r"\$"
)
INLINE_CODE = re.compile(
    r"(?<!\\)" + re.escape(TICK) + r"+[^" + re.escape(TICK) + r"\n]*?"
    + re.escape(TICK) + r"+"
)


def is_escaped(text: str, position: int) -> bool:
    count = 0
    position -= 1
    while position >= 0 and text[position] == "\\":
        count += 1
        position -= 1
    return count % 2 == 1


def check_expression(
    expression: str,
    where: str,
    errors: list[str],
    *,
    protect_markdown: bool = True,
) -> None:
    if not expression.strip():
        errors.append(f"{where}: empty mathematical expression")
    if protect_markdown and "<" in expression:
        errors.append(
            f"{where}: use \\lt for a less-than relation inside Markdown math"
        )
    if re.search(r"\\exp!(?=\\left|\\[({])", expression):
        errors.append(f"{where}: malformed \\exp!; write \\exp\\!")


def remove_code_fences(text: str, errors: list[str]) -> str:
    """Preserve GitHub math fences as display blocks and ignore ordinary code."""
    output: list[str] = []
    fence_char = ""
    fence_width = 0
    fence_is_math = False

    for line_number, line in enumerate(text.splitlines(), 1):
        opener = re.match(
            r"^\s*(" + re.escape(TICK) + r"{3,}|~{3,})(.*)$",
            line,
        )
        if not fence_char and opener:
            marker, info = opener.group(1), opener.group(2).strip()
            fence_char, fence_width = marker[0], len(marker)
            fence_is_math = info == "math"
            output.append("$$" if fence_is_math else "")
            continue

        if fence_char:
            closer = re.match(
                r"^\s*" + re.escape(fence_char) + r"{" + str(fence_width) + r",}\s*$",
                line,
            )
            if closer:
                if fence_is_math:
                    output.append("$$")
                fence_char, fence_width = "", 0
                fence_is_math = False
            elif fence_is_math:
                output.append(line)
            continue

        output.append(line)

    if fence_char:
        errors.append("unclosed Markdown code fence")
    return "\n".join(output)


def check_unprotected_math(line: str, line_number: int, errors: list[str]) -> None:
    """Reject common mathematical notation left as ordinary prose."""
    visible = PROTECTED_INLINE.sub(
        lambda match: " " * (match.end() - match.start()), line
    )
    visible = INLINE_CODE.sub("", visible)
    # Ignore Markdown link destinations (they contain snake_case file paths),
    # while still checking the visible link label for mathematical notation.
    visible = re.sub(
        r"\]\([^)]*\)",
        lambda match: " " * (match.end() - match.start()),
        visible,
    )

    patterns = (
        # Asymptotic notation and norm/error expressions.
        r"(?<![A-Za-z0-9])(?:O|o|Theta|Omega)\s*(?:_\{[^}]+\}|_[A-Za-z0-9]+)?\s*\(",
        # Powers and subscripts such as n^2, 10^14, and A_b.
        r"(?<![A-Za-z0-9])(?:10|[A-Za-z])\s*\^\s*(?:\{[^}]+\}|[0-9]+)",
        r"(?<![A-Za-z0-9])(?:[A-Za-z])_\{?[A-Za-z0-9,]+(?:\})?",
        # Short algebraic expressions commonly used in this repository.
        r"(?<![A-Za-z0-9])(?:[A-Z])\s*[+/=]\s*(?:[A-Z]|[0-9])",
        r"(?<![A-Za-z0-9])(?:n|N|X|p|q|k)\s*/\s*(?:[A-Za-z0-9(])",
        r"(?<![A-Za-z0-9])[A-Z]'\s*/\s*[A-Z](?![A-Za-z0-9])",
        # Greek symbols and raw TeX commands must be inside math delimiters.
        r"[\u0370-\u03FF]",
        r"\\(?:frac|sum|int|sqrt|log|exp|cdot|leq|geq|ll|mathfrak|mathcal|"
        r"operatorname|mathrm|overline|widehat|varphi|vartheta|pi|mu|chi|rho|eta|"
        r"theta|epsilon|Lambda|Delta|sin|cos|bar|mathbf|infty|partial)(?![A-Za-z])",
    )

    if any(re.search(pattern, visible) for pattern in patterns):
        errors.append(
            f"line {line_number}: unprotected mathematical notation; use "
            "the repository's protected inline form or a $$ display block"
        )


def check_inline_math(line: str, line_number: int, errors: list[str]) -> None:
    remainder = line
    protected = list(PROTECTED_INLINE.finditer(line))

    for match in reversed(protected):
        check_expression(
            match.group(1),
            f"protected inline math on line {line_number}",
            errors,
            protect_markdown=False,
        )
        remainder = (
            remainder[:match.start()]
            + (" " * (match.end() - match.start()))
            + remainder[match.end():]
        )

    if remainder.count("$" + TICK) != remainder.count(TICK + "$"):
        errors.append(
            f"line {line_number}: malformed protected inline math; expected "
            "a dollar sign, backtick, expression, backtick, dollar sign"
        )

    remainder = INLINE_CODE.sub("", remainder)

    position = 0
    while position < len(remainder):
        if remainder[position] != "$" or is_escaped(remainder, position):
            position += 1
            continue

        if position + 1 < len(remainder) and remainder[position + 1] == "$":
            errors.append(
                f"line {line_number}: display math delimiters must be on separate lines"
            )
            position += 2
            continue

        closing = position + 1
        while closing < len(remainder):
            if remainder[closing] == "$" and not is_escaped(remainder, closing):
                break
            closing += 1

        if closing == len(remainder):
            errors.append(f"line {line_number}: unmatched inline dollar delimiter")
            break

        check_expression(
            remainder[position + 1:closing],
            f"inline math on line {line_number}",
            errors,
        )
        errors.append(
            f"line {line_number}: unprotected inline math; use the repository-wide "
            "protected inline form"
        )
        position = closing + 1


def check_math(text: str, errors: list[str]) -> None:
    in_display = False
    display_start = 0
    display_body: list[str] = []

    for line_number, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()

        heading = re.match(r"^\s{0,3}#{1,6}\s+(.+)$", line)
        if heading:
            heading_text = heading.group(1)
            if "$" in heading_text or re.search(r"\\[A-Za-z]+", heading_text):
                errors.append(
                    f"line {line_number}: Markdown headings must be plain prose; "
                    "put mathematical notation in the body below the heading"
                )

        if stripped == "$$":
            if in_display:
                check_expression(
                    "\n".join(display_body),
                    f"display math opened at line {display_start}",
                    errors,
                )
                in_display = False
                display_body = []
            else:
                in_display = True
                display_start = line_number
                display_body = []
            continue

        if in_display:
            display_body.append(line)
            continue

        # Backslash-bracket examples inside inline code are documentation, not delimiters.
        visible_line = INLINE_CODE.sub("", line)
        if r"\[" in visible_line or r"\]" in visible_line:
            errors.append(
                f"line {line_number}: use GitHub display delimiters on separate lines, "
                "not backslash-bracket delimiters"
            )

        check_inline_math(line, line_number, errors)
        check_unprotected_math(line, line_number, errors)

    if in_display:
        errors.append(f"unclosed display-math block opened at line {display_start}")


def validate_markdown_math(text: str) -> list[str]:
    errors: list[str] = []
    source = remove_code_fences(text, errors)
    check_math(source, errors)
    return errors


def markdown_files(root: Path) -> list[Path]:
    return sorted(path for path in root.rglob("*.md") if ".git" not in path.parts)


def main() -> int:
    arguments = sys.argv[1:]
    if arguments == ["--all-markdown"] or not arguments:
        paths = markdown_files(Path("."))
    else:
        paths = [Path(argument) for argument in arguments]

    if not paths:
        print("No Markdown files found.")
        return 0

    failures = 0
    for path in paths:
        if not path.is_file():
            print(f"ERROR: {path} not found")
            failures += 1
            continue

        errors = validate_markdown_math(path.read_text(encoding="utf-8"))
        if errors:
            failures += 1
            print(f"Markdown mathematics check FAILED: {path}")
            for error in errors:
                print(" - " + error)
        else:
            print(f"Markdown mathematics check passed: {path}")

    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
