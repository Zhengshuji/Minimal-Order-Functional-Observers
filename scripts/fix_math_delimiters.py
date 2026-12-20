#!/usr/bin/env python3
"""Convert legacy LaTeX math delimiters in Markdown to Markdown math.

Inline:  \\( ... \\)  ->  $ ... $
Display: \\[ ... \\]  ->  $$ ... $$

Fenced code blocks and inline code spans are left untouched.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

FENCE_START = ("```", "~~~")
INLINE_CODE_RE = re.compile(r"(`+)(.+?)\1", re.S)


def split_fenced(text: str) -> list[tuple[bool, str]]:
    """Return (is_code, chunk) pairs, preserving line endings."""
    lines = text.splitlines(keepends=True)
    chunks: list[tuple[bool, str]] = []
    buf: list[str] = []
    fence: str | None = None

    def flush(is_code: bool) -> None:
        nonlocal buf
        if buf:
            chunks.append((is_code, "".join(buf)))
            buf = []

    for line in lines:
        stripped = line.lstrip()
        if fence is not None:
            buf.append(line)
            if stripped.startswith(fence):
                flush(True)
                fence = None
            continue
        if stripped.startswith(FENCE_START):
            flush(False)
            fence = stripped[:3]
            buf.append(line)
        else:
            buf.append(line)
    flush(fence is not None)
    return chunks


def replace_math(text: str) -> str:
    """Replace outside fenced code; inline code is masked temporarily."""
    out: list[str] = []
    for is_code, chunk in split_fenced(text):
        if is_code:
            out.append(chunk)
            continue
        codes: list[str] = []

        def mask(match: re.Match[str]) -> str:
            token = f"@@CODE{len(codes)}@@"
            codes.append(match.group(0))
            return token

        masked = INLINE_CODE_RE.sub(mask, chunk)
        masked = re.sub(
            r"(?<!\\)\\\[(.*?)(?<!\\)\\\]",
            lambda m: "$$" + m.group(1) + "$$",
            masked,
            flags=re.S,
        )
        masked = re.sub(
            r"(?<!\\)\\\((.*?)(?<!\\)\\\)",
            lambda m: "$" + m.group(1) + "$",
            masked,
            flags=re.S,
        )
        for i, code in enumerate(codes):
            masked = masked.replace(f"@@CODE{i}@@", code)
        out.append(masked)
    return "".join(out)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("root", nargs="?", default="docs", help="directory to scan")
    parser.add_argument("--check", action="store_true", help="report without writing")
    args = parser.parse_args()

    root = Path(args.root)
    files = sorted(root.rglob("*.md"))
    changed = 0
    for path in files:
        before = path.read_text(encoding="utf-8")
        after = replace_math(before)
        if before != after:
            changed += 1
            print(path)
            if not args.check:
                path.write_text(after, encoding="utf-8")
    print(f"{'would change' if args.check else 'changed'} {changed} file(s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
