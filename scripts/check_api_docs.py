#!/usr/bin/env python3
"""Guard the coverage of the generated Lean API documentation.

docgen-action builds ``T:docs`` for every target T in ``lakefile.toml``'s
``defaultTargets``.  ``Q1.lean`` is the public root module, so it must be the
default docs target for the complete public API to be searchable on GitHub
Pages.  This check also verifies that every maintained, non-audit Q1 module is
reachable from that root; otherwise a declaration in an unreachable module
would still redirect to the doc-gen4 404 page.
"""
from __future__ import annotations

import pathlib
import re
import sys
import tomllib


ROOT = pathlib.Path(__file__).resolve().parents[1]
IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.]+)", re.MULTILINE)


def module_path(module: str) -> pathlib.Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def root_closure() -> set[str]:
    """Return maintained Q1 modules reachable from Q1.lean through imports."""
    seen: set[str] = set()

    def visit(module: str) -> None:
        if module in seen:
            return
        path = module_path(module)
        if not path.is_file():
            return
        seen.add(module)
        text = path.read_text(encoding="utf-8")
        for imported in IMPORT_RE.findall(text):
            if imported.startswith("Q1"):
                visit(imported)

    visit("Q1")
    return seen


def main() -> int:
    with (ROOT / "lakefile.toml").open("rb") as handle:
        lakefile = tomllib.load(handle)
    default_targets = lakefile.get("defaultTargets", [])
    if "Q1" not in default_targets:
        print(
            "API docs target missing: add \"Q1\" to defaultTargets in "
            "lakefile.toml (docgen-action builds <default target>:docs)."
        )
        return 1

    seen = root_closure()
    public_modules = sorted(
        ".".join(path.relative_to(ROOT / "Q1").with_suffix("").parts)
        for path in (ROOT / "Q1").rglob("*.lean")
        if "archieve" not in path.parts and "Audit" not in path.parts
    )
    # prepend the Q1 namespace to the relative module path
    public_modules = sorted("Q1." + name for name in public_modules)
    missing = [name for name in public_modules if name not in seen]
    if missing:
        print(
            "Public modules unreachable from Q1.lean "
            "(their declarations will be absent from API docs):"
        )
        for name in missing:
            print(f"  {name}")
        return 1

    print(
        f"API docs coverage OK: defaultTargets={default_targets}, "
        f"{len(seen)} Q1 modules reachable from Q1.lean."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
