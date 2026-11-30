#!/usr/bin/env python3
"""Lint GitHub Markdown math delimiters in README.md."""

from __future__ import annotations
import re
import sys
from pathlib import Path

TICK = chr(96)
PROTECTED = re.compile(r"(?<!\\)\$" + re.escape(TICK) + r"([^" + re.escape(TICK) + r"\n]+)" + re.escape(TICK) + r"\$")
INLINE_CODE = re.compile(r"(?<!\\)" + re.escape(TICK) + r"+[^" + re.escape(TICK) + r"\n]*?" + re.escape(TICK) + r"+")


def is_escaped(text: str, pos: int) -> bool:
    n = 0
    pos -= 1
    while pos >= 0 and text[pos] == "\\":
        n += 1
        pos -= 1
    return n % 2 == 1


def check_expression(expr: str, where: str, errors: list[str]) -> None:
    if not expr.strip():
        errors.append(f"{where}: empty mathematical expression")
    if re.search(r"\\exp!(?=\\left|\\[({])", expr):
        errors.append(f"{where}: malformed \\exp!; write \\exp\\!")


def remove_code_fences(text: str, errors: list[str]) -> str:
    out = []
    fence = None
    math_mode = False
    math_lines = []
    for no, line in enumerate(text.splitlines(), 1):
        opener = re.match(r"^\s*(" + re.escape(TICK) + r"{3,}|~{3,})(.*)$", line)
        if fence is None and opener:
            marker, info = opener.group(1), opener.group(2).strip()
            fence = (marker[0], len(marker))
            math_mode = (info == "math")
            math_lines = []
            if not math_mode:
                out.append("")
            continue
        if fence is not None:
            char, width = fence
            close = re.match(r"^\s*" + re.escape(char) + r"{" + str(width) + r",}\s*$", line)
            if close:
                if math_mode:
                    check_expression("\n".join(math_lines), f"math fence ending line {no}", errors)
                    out.append("")
                fence = None
                math_mode = False
                math_lines = []
            elif math_mode:
                math_lines.append(line)
            continue
        out.append(line)
    if fence is not None:
        errors.append("unclosed Markdown code fence")
    return "\n".join(out)


def check_dollars(text: str, errors: list[str]) -> None:
    display = False
    display_start = 0
    display_lines = []
    for no, line in enumerate(text.splitlines(), 1):
        if line.strip() == "$$":
            if display:
                check_expression("\n".join(display_lines), f"display math from line {display_start}", errors)
                display = False
                display_lines = []
            else:
                display = True
                display_start = no
                display_lines = []
            continue
        if display:
            display_lines.append(line)
            continue
        if "$$" in line:
            m = re.search(r"(?<!\\)\$\$(.+?)\$\$(?!\$)", line)
            if not m or len(re.findall(r"(?<!\\)\$\$", line)) != 2:
                errors.append(f"line {no}: unmatched $$ display delimiter")
            else:
                if line[:m.start()].strip() or line[m.end():].strip():
                    errors.append(f"line {no}: text outside a single-line display equation")
                check_expression(m.group(1), f"display math line {no}", errors)
            continue

        rest = line
        protected = list(PROTECTED.finditer(line))
        for m in reversed(protected):
            check_expression(m.group(1), f"protected inline math line {no}", errors)
            rest = rest[:m.start()] + (" " * (m.end()-m.start())) + rest[m.end():]
        if rest.count("$" + TICK) != rest.count(TICK + "$"):
            errors.append(f"line {no}: malformed protected inline math")
        rest = INLINE_CODE.sub("", rest)

        i = 0
        while i < len(rest):
            if rest[i] != "$" or is_escaped(rest, i):
                i += 1
                continue
            j = i + 1
            while j < len(rest) and (rest[j] != "$" or is_escaped(rest, j)):
                j += 1
            if j == len(rest):
                errors.append(f"line {no}: unmatched inline $ delimiter")
                break
            check_expression(rest[i+1:j], f"inline math line {no}", errors)
            i = j + 1
    if display:
        errors.append(f"unclosed $$ display block from line {display_start}")


def check_type_ii_entries(text: str, errors: list[str]) -> None:
    lines = text.splitlines()
    for note, following in (("0069", "0070"), ("0071", "0072")):
        start = next((i for i, line in enumerate(lines) if line.startswith(f"- [{note} ")), None)
        end = next((i for i, line in enumerate(lines) if start is not None and i > start and line.startswith(f"- [{following} ")), None)
        if start is None or end is None:
            if f"- [{note} " in text:
                errors.append(f"cannot find end of note {note}")
            continue
        entry_lines = lines[start:end]
        entry = "\n".join(entry_lines)
        if len(entry_lines) != 1:
            errors.append(f"note {note} must remain a single bullet line")
        if "$$" in entry or r"\[" in entry or r"\]" in entry or TICK * 3 in entry:
            errors.append(f"note {note} must use inline math, not display blocks")
        if not list(PROTECTED.finditer(entry)):
            errors.append(f"note {note} has no protected inline math")
        if "$" in PROTECTED.sub("", entry):
            errors.append(f"note {note} has unprotected or unmatched dollar delimiters")


def validate_markdown_math(text: str) -> list[str]:
    errors: list[str] = []
    source = remove_code_fences(text, errors)
    if r"\[" in source or r"\]" in source:
        errors.append(r"use GitHub math delimiters ($...$, protected inline, $$...$$, or math fence)")
    check_dollars(source, errors)
    check_type_ii_entries(source, errors)
    return errors


def main() -> int:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("README.md")
    if not path.is_file():
        print(f"ERROR: {path} not found", file=sys.stderr)
        return 2
    errors = validate_markdown_math(path.read_text(encoding="utf-8"))
    if errors:
        print("Markdown math check FAILED:")
        for error in errors:
            print(" - " + error)
        return 1
    print(f"Markdown math check passed: {path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
