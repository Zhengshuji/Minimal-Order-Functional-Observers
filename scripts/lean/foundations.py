"""Build or verify the statement/proof crosswalk and Lean type checks for theory groups."""
from __future__ import annotations

import argparse
import architect
from dataclasses import dataclass
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
# Lean 工程与 Git 仓库同根：lakefile.toml 与 Q1/ 均在仓库根目录。
LEAN = ROOT

GROUP_CONFIGS = {
    "foundations": {
        "title": "Section 01",
        "architect": True,
        "topics": (("01.01.01", "3.7", "可观测扩充", "observable-extension.md"),),
        "blueprint": "blueprint-my/Foundations.md",
        "spec": "Q1.Foundations.Statements",
        "impl": "Q1.Foundations.Main",
        "audit": "Q1/Audit/Foundations.lean",
        "guide": "generated/foundations.md",
    },
    "section02": {
        "title": "Section 02",
        "architect": True,
        "blueprint": "blueprint-my/Section02.md",
        "spec": "Q1.Equivalence.Statements",
        "impl": "Q1.Equivalence.Main",
        "audit": "Q1/Audit/Section02.lean",
        "guide": "generated/section02.md",
        "nodes": (
            "Q1.LinearAlgebra.Compression.",
            "Q1.LinearAlgebra.RowPair.",
            "Q1.Observer.Compression.",
            "Q1.Observer.Subspace.",
            "Q1.Observer.MinimalOrder.",
            "Q1.Complexity.Rational.",
        ),
    },
}

# Compatibility paths for callers that still import the Foundations locations.
BP = ROOT / GROUP_CONFIGS["foundations"]["blueprint"]
AUDIT = LEAN / GROUP_CONFIGS["foundations"]["audit"]
GUIDE = ROOT / GROUP_CONFIGS["foundations"]["guide"]


@dataclass(frozen=True)
class Group:
    name: str
    title: str
    blueprint: Path
    spec: str
    impl: str
    audit: Path
    guide: Path
    architect: bool = False
    topics: tuple = ()
    nodes: tuple = ()


def group(name):
    config = GROUP_CONFIGS[name]
    return Group(
        name=name,
        title=config["title"],
        blueprint=ROOT / config["blueprint"],
        spec=config["spec"],
        impl=config["impl"],
        audit=LEAN / config["audit"],
        guide=ROOT / config["guide"],
        architect=config.get("architect", False),
        topics=config.get("topics", ()),
        nodes=tuple(config.get("nodes", ())),
    )


def check_edge(source, target):
    """Check domain dependencies, irrespective of chapter numbering."""
    if source.startswith(("Q1.LinearAlgebra.", "Q1.ControlTheory.", "Q1.Tools.")):
        if target.startswith(("Q1.Observer.", "Q1.Algorithm.", "Q1.Foundations.")):
            sys.exit(f"reverse domain dependency: {source} -> {target}")
    if source.startswith(("Q1.LinearAlgebra.", "Q1.Tools.LinearAlgebra.")):
        if target.startswith("Q1.ControlTheory."):
            sys.exit(f"reverse mathematical dependency: {source} -> {target}")
    if not source.startswith("Q1.Audit.") and target.startswith("Q1.Audit."):
        sys.exit(f"implementation imports audit: {source} -> {target}")


def closure(entry):
    todo = [entry]
    result = {}
    while todo:
        mod = todo.pop()
        if mod in result:
            continue
        if mod.startswith(("Q1.Section", "Q1.archieve")):
            sys.exit(f"chapter dependency: {mod}")
        path = LEAN.joinpath(*mod.split(".")).with_suffix(".lean")
        src = path.read_text(encoding="utf8")
        result[mod] = (path, src)
        for dep in re.findall(r"^\s*(?:public )?import (Q1\.[\w.]+)", src, re.M):
            check_edge(mod, dep)
            todo.append(dep)
    return result


def save(path, text, check):
    if check:
        if not path.exists() or path.read_text(encoding="utf8") != text:
            sys.exit(f"out of date: {path}")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf8")


def link(p, src, pos, label):
    line = src.count("\n", 0, pos) + 1
    return f"[{label}](../{p.relative_to(ROOT).as_posix()}#L{line})"


def check_specs(specs):
    """New specifications may only import foundation libraries and other interfaces."""
    for mod, (_, src) in specs.items():
        if mod.startswith("Q1.Tools."):
            continue
        if not mod.endswith((".Definitions", ".Statements", ".UniformStatements", ".Interfaces")):
            sys.exit(f"implementation in statement closure: {mod}")
        if re.search(r"^ *(?:@\[[^\n]+?\] +)?(?:private )?(?:theorem|lemma|axiom|example)\b", src, re.M):
            sys.exit(f"proof or assumption in specification module: {mod}")


def binding_lines(blueprint):
    """Keep mathematical prose separate from Lean bindings when a sidecar exists."""
    index = blueprint.with_suffix(".index.md")
    return (index if index.is_file() else blueprint).read_text(encoding="utf8").splitlines()


def node_ids(blueprint):
    ids = []
    if blueprint.exists():
        for row in binding_lines(blueprint):
            if row.startswith("- @"):
                ids.append(row.split()[1][1:])
    return ids


def foreign_nodes(current):
    """Nodes registered by other groups, with the group that owns them."""
    result = {}
    for name in GROUP_CONFIGS:
        if name == current:
            continue
        other = group(name)
        if not other.blueprint.exists():
            continue
        ids = (architect.tags(architect.owned(closure(other.impl), other.nodes))
               if other.architect else node_ids(other.blueprint))
        for node in ids:
            if node in result:
                sys.exit(f"duplicate node across groups: {node}")
            result[node] = other
    return result


def dep_link(dep, current, foreign):
    if dep in foreign:
        other = foreign[dep]
        rel = Path(os.path.relpath(other.guide, current.guide.parent)).as_posix()
        return f"[{dep}]({rel}#{dep})"
    return f"[{dep}](#{dep})"


def generate(g, *, check=False, specs_only=False):
    specs = closure(g.spec)
    if g.architect:
        architect.check_boundary(specs)
    check_specs(specs)
    impl = {} if specs_only else closure(g.impl)
    if g.architect:
        architect.check_boundary(impl)
    found = {}
    # Only the older groups need a separate scan for unannotated proofs.
    legacy_impl = {} if g.architect else impl
    for mod, (p, src) in legacy_impl.items():
        if mod.startswith("Q1.Tools."):
            continue
        for m in re.finditer(r"^theorem (\w+)\b", src, re.M):
            ns = re.findall(r"^namespace (\S+)", src[:m.start()], re.M)[-1]
            found[ns + "." + m[1]] = link(p, src, m.start(), "证明")
    table = {}
    for mod, (p, src) in specs.items():
        if mod.startswith("Q1.Tools."):
            continue
        for m in re.finditer(r"^abbrev (\w+)_statement\b", src, re.M):
            ns = re.findall(r"^namespace (\S+)", src[:m.start()], re.M)[-1]
            key = ns + "." + m[1]
            if key in table or (not g.architect and not specs_only and key not in found):
                sys.exit(f"missing or duplicate pair: {key}")
            table[key] = link(p, src, m.start(), "命题")
    if g.architect:
        if specs_only:
            print(f"{g.name}: {len(table)} goals in {len(specs)} specification modules")
            return
        return architect.render(g, impl, table, save, check)
    audit = [f"import {g.spec}", f"import {g.impl}",
             "", "-- Generated by scripts/lean/foundations.py", ""]
    bp_link = Path(os.path.relpath(g.blueprint, g.guide.parent)).as_posix()
    audit_link = Path(os.path.relpath(g.audit, g.guide.parent)).as_posix()
    guide = [f"# {g.title} · 从数学规格到证明", "",
             f"[蓝图]({bp_link}) · [类型与公理检查]({audit_link})",
             "", "下表只记录映射。编译和公理检查由独立构建执行。", ""]
    seen = set()
    nodes = set()
    foreign = foreign_nodes(g.name)
    for row in binding_lines(g.blueprint):
        if row.startswith(("### ", "<a id=")):
            guide += [row, ""]
        elif row.startswith("定义入口 "):
            path = LEAN.joinpath(*row.split()[1].split(".")).with_suffix(".lean")
            if not path.exists():
                sys.exit(f"missing definitions: {path}")
            guide += [f"[定义](../{path.relative_to(ROOT).as_posix()})", ""]
        elif row.startswith("- @"):
            _, node, key, deps, label = row.split(maxsplit=4)
            node = node[1:]
            dep_ids = [] if deps == "-" else deps.split(",")
            if node in nodes or node in foreign:
                sys.exit(f"duplicate node across groups: {node}")
            if set(dep_ids) - nodes - foreign.keys():
                sys.exit(f"missing prerequisite: {node}")
            nodes.add(node)
            if key in seen or key not in table:
                sys.exit(f"bad blueprint key: {key}")
            seen.add(key)
            if specs_only:
                continue
            refs = "" if not dep_ids else " · 依赖 " + "、".join(
                dep_link(dep, g, foreign) for dep in dep_ids)
            guide.append(f'- <a id="{node}"></a>{label} · {table[key]} · {found[key]} · '
                         + chr(96) + key.split(".")[-1] + chr(96) + refs)
            audit.extend([f"example : {key}_statement := @{key}", f"#print axioms {key}", ""])
        elif not row and guide[-1]:
            guide.append("")
    if seen != table.keys():
        sys.exit(f"missing nodes: {table.keys() - seen}")
    if specs_only:
        print(f"{g.name}: {len(seen)} goals in {len(specs)} specification modules. No proofs required.")
        return
    save(g.audit, "\n".join(audit), check)
    save(g.guide, "\n".join(guide).rstrip() + "\n", check)
    print(f"{g.name}: {len(seen)} paired goals, {len(specs)} specification modules, "
          f"{len(impl)} implementation modules")


def check_foundations_docs(g):
    """Check article coverage separately from Lean declaration pairing."""
    bp = g.blueprint.read_text(encoding="utf8")
    nodes = architect.tags(closure(g.impl))
    groups = {}
    for _, proof, (article, para, _), *_ in nodes.values():
        groups.setdefault(article, []).append((para, proof))
    docs = sorted((ROOT / "docs/成果").glob("01_*/*/01.*.md"))
    ids = [p.stem.split("_")[0] for p in docs]
    rows = re.findall(r"^\| \[(01\.\d+\.\d+) ", bp, re.M)
    if not ids or sorted(rows) != ids or sorted(groups) != ids:
        sys.exit("Section 01: article, coverage table and binding groups differ")
    for a, path in zip(ids, docs):
        src = path.read_text(encoding="utf8")
        items = re.findall(r"^### 3\.(\d+)\s+(\w+)", src, re.M)
        defs = [i for i, k in items if k == "Definition"]
        claims = [i for i, k in items if k != "Definition"]
        refs = [para for para, proof in groups[a] if proof]
        defined = {para for para, proof in groups[a] if not proof}
        if {"3." + i for i in defs} - defined:
            sys.exit(f"{a}: missing definition nodes")
        headings = set(re.findall(r"^### (\d+\.\d+)\s", src, re.M))
        missing = {"3." + i for i in claims} - set(refs)
        if missing or (set(refs) | defined) - headings:
            sys.exit(f"{a}: unbound {sorted(missing)}, stale {sorted((set(refs) | defined)-headings)}")
        anchor = "result-" + a.replace(".", "-")
        label = f"{len(refs)} 项" if refs else "仅定义"
        start = f"| [{path.stem.replace('_', ' ', 1)}](../{path.relative_to(ROOT).as_posix()}) | "
        end = (f" | {'、'.join(defs) or '—'} | {'、'.join(claims) or '—'} | "
               f"[{label}](../generated/foundations.md#{anchor}) |")
        if not any(r.startswith(start) and r.endswith(end) for r in bp.splitlines()):
            sys.exit(f"{a}: update Foundations.md coverage row")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="只检查生成文件是否最新")
    parser.add_argument("--specs-only", action="store_true", help="只检查独立规格闭包")
    parser.add_argument("--group", default="all", help="理论组名，或 all")
    args = parser.parse_args(argv)
    names = list(GROUP_CONFIGS) if args.group == "all" else [args.group]
    for name in names:
        if name == "foundations" and args.check and not args.specs_only:
            check_foundations_docs(group(name))
        generate(group(name), check=args.check, specs_only=args.specs_only)


if __name__ == "__main__":
    main()
