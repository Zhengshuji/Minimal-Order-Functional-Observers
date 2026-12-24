"""Compare the section coverage table with article headings and registered Lean groups."""
import re
from pathlib import Path

from foundations import ROOT, binding_lines, generate, group


def check_coverage(base: Path, text: str):
    pages = {p.stem.split("_")[0]: p for p in (base.parent / "docs/成果").glob("02_*/*/02.*.md")}
    rows = [line.strip("|").split(" | ") for line in text.splitlines() if line.startswith("| [02.")]
    tasks = set(re.findall(r"^## ([A-Z]) · ", text, re.M))
    seen = set()
    count = 0
    for row in rows:
        source, defs, claims, responsibility, status = (cell.strip() for cell in row)
        a, link = re.fullmatch(r"\[(02\.\d+\.\d+)\]\((.+)\)", source).groups()
        if a in seen or a not in pages or (base / link).resolve() != pages[a].resolve():
            raise ValueError(f"{a}: duplicate or wrong article link")
        seen.add(a)
        headings = re.findall(r"^### 3\.(\d+) +(\S+)", pages[a].read_text(encoding="utf8"), re.M)
        if not headings or len({i for i, _ in headings}) != len(headings):
            raise ValueError(f"{a}: missing or repeated headings")
        count += len(headings)
        for is_def, actual in [(True, defs), (False, claims)]:
            expected = "、".join(i for i, k in headings if (k == "Definition") == is_def) or "—"
            if expected != actual:
                raise ValueError(f"{a}: expected {expected}, got {actual}")
        letters, topic = responsibility.split(" · ")
        if not set(letters.split("、")) <= tasks or not status or "](" not in topic:
            raise ValueError(f"{a}: missing task, topic or status")
        for target in re.findall(r"\]\(([^)]+)\)", topic + status):
            if not (base / target).is_file():
                raise ValueError(f"{a}: broken link {target}")
        for number, name in re.findall(r"\[(\d+) 项已验\]\(\.\./generated/(\w+)\.md\)", status):
            g = group(name)
            bindings = [line for line in binding_lines(g.blueprint) if line.startswith("- @")]
            if len(bindings) != int(number):
                raise ValueError(f"{a}: wrong binding count")
            refs = set(re.findall(r"3\.(\d+)", "\n".join(line.split()[4] for line in bindings)))
            if not refs <= {i for i, _ in headings}:
                raise ValueError(f"{a}: stale binding reference")
            generate(g, check=True)
    if not pages or seen != set(pages):
        raise ValueError(f"Missing articles: {set(pages) - seen}")
    return len(seen), count, len(tasks)


if __name__ == "__main__":
    base = ROOT / "blueprint-my"
    result = check_coverage(base, (base / "Section02.md").read_text(encoding="utf8"))
    print("Section 02: %d articles, %d headings, %d responsibilities" % result)
