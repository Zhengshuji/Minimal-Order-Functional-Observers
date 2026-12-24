"""Check Chapter 01 Markdown → LeanArchitect → existing leanblueprint HTML.

Run python scripts/lean/check_web.py. No Lake build, web regeneration or writes.
The check covers structure and rendered text, not semantic equivalence.
"""
import argparse
from collections import Counter, defaultdict
from html.parser import HTMLParser
from pathlib import Path
import re
from urllib.parse import unquote

import architect
import foundations as f


def normalize(text):
    # plasTeX changes inline math delimiters and inserts spaces after commands.
    text = text.replace(r"{\lt}", "<").replace(r"{\gt}", ">")
    return re.sub(r"\s+|\$|\\[()]", "", text)


class Page(HTMLParser):
    """Read actual theorem blocks, ignoring dependency modals and graph copies."""

    def __init__(self):
        super().__init__()
        self.blocks = []
        self.proofs = {}
        self.article = None
        self.current = None
        self.depth = 0
        self.capture = None
        self.headings = {}
        self.links = set()

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        classes = attrs.get("class", "").split()
        ident = attrs.get("id", "")
        href = unquote(attrs.get("href", ""))
        if tag == "a":
            self.links.add(href)
        if tag in ("h1", "h2", "h3") and not self.depth:
            self.capture = (tag, "heading", ident, [])
        if tag == "div":
            env = next((c.split("_thmwrapper")[0] for c in classes if c.endswith("_thmwrapper")), None)
            if env or "proof_wrapper" in classes:
                self.current = defaultdict(str, ident=ident, env=env, article=self.article)
                self.depth = 0
                if env:
                    self.blocks.append(self.current)
                else:
                    self.proofs[ident] = self.current
            if self.current is not None:
                self.depth += 1
        if self.current is None:
            return
        if "proof" in classes and "icon" in classes and "#" in href:
            target = href.split("#")[-1]
            if target != self.current["ident"]:
                self.current["proof"] = target
        if "lean_decl" in classes:
            self.current["link"] = href
        for c in classes:
            if c.endswith(("_thmtitle", "_thmlabel", "_thmcontent", "_thmcaption")) or c in ("lean_decl", "proof_content"):
                self.capture = (tag, c.split("_thm")[-1], ident, [])

    def handle_data(self, data):
        if self.capture:
            self.capture[3].append(data)

    def handle_endtag(self, tag):
        if self.capture and self.capture[0] == tag:
            _, key, ident, parts = self.capture
            self.capture = None
            text = " ".join("".join(parts).split())
            if key == "heading":
                match = re.match(r"^((?:[A-Z]|\d+)\.\d+\.\d+)\s", text)
                self.article = ".".join(n.zfill(2) for n in match[1].split(".")) if match else None
                if match and match[1][0].isalpha():
                    self.article = ident
                if self.article:
                    self.headings[self.article] = ident
            elif self.current is not None:
                self.current[key] = text
        if tag == "div" and self.depth:
            self.depth -= 1
            if not self.depth:
                self.current = None


def appendix_locations(nodes, files=None):
    """Read explicit node and module assignments from the appendix source."""
    locations = {}
    if files is None:
        files = [f.ROOT / "blueprint/src/appendix01.tex"]
    for file in files:
        if not file.exists():
            continue
        source = file.read_text(encoding="utf8")
        anchor = None
        for cmd, value in re.findall(r"\\(label|inputleannode|inputleanmodule)\{([^}]+)\}", source):
            if cmd == "label":
                anchor = value
            elif cmd == "inputleannode":
                locations[value] = anchor
            else:
                path = Path(*value.split(".")).with_suffix(".lean")
                for label, node in nodes.items():
                    if Path(node[3]).as_posix().endswith(path.as_posix()):
                        locations[label] = anchor
    return locations


def check(web, nodes, docs, appendix=None):
    errors = []
    locations = appendix_locations(nodes, appendix)
    algorithms = set()
    required, headings = set(), set()
    for path in docs:
        article = path.name.split("_")[0]
        for para, kind in re.findall(r"^### (\d+\.\d+)\s+(\w+)", path.read_text(encoding="utf8"), re.M):
            headings.add((article, para))
            if para.startswith("3."):
                if kind == "Algorithm":
                    algorithms.add((article, para))
                item = (article, para, kind != "Definition")
                if item in required:
                    errors.append(f"{article} §{para} 重复条目")
                required.add(item)
    if not required:
        errors.append("未找到成果文档第 3 节的正式条目")
    if not (web / "index.html").is_file():
        return [*errors, f"缺少 {web / 'index.html'}，请先运行 leanblueprint web"]
    pages = {}
    for path in sorted(web.glob("*.html")):
        if path.name.startswith("dep_graph"):
            continue
        page = Page()
        page.feed(path.read_text(encoding="utf8"))
        page.close()
        pages[path.name] = page

    seen, numbers, covered = Counter(), {}, set()
    for file, page in pages.items():
        # A multi-chapter web contains pages for other chapters as well.
        if not any(block["ident"] in nodes for block in page.blocks):
            continue
        for article, anchor in page.headings.items():
            if file != "index.html" and f"{file}#{anchor}" not in pages["index.html"].links:
                errors.append(f"{article} 首页目录缺少链接 {file}#{anchor}")
        for block in page.blocks:
            label = block["ident"]
            where = f"{file}#{label}"
            seen[label] += 1
            if label not in nodes:
                errors.append(f"{where} 未在 Lean 中登记")
                continue
            name, proof, (article, para, _), _, _, fields = nodes[label]
            if (article, para) not in headings:
                errors.append(f"{where} 原文定位失效 {article} §{para}")
            expected = locations.get(label, article)
            if block["env"] == "algorithm" and expected == article:
                algorithms.discard((article, para))
            if block["article"] != expected:
                errors.append(f"{where} 所属小节 {block['article']}，应为 {expected}")
            if normalize(block["title"]) != normalize(fields["title"]):
                errors.append(f"{where} 标题不符")
            if block["env"] != fields["latexEnv"] or not block["caption"]:
                errors.append(f"{where} 环境不符，应为 {fields['latexEnv']}")
            if block["lean_decl"] != name or not block["link"].endswith("#doc/" + name):
                errors.append(f"{where} Lean 声明或链接不符，应为 {name}")
            if normalize(block["content"]) != normalize(fields["statement"]):
                errors.append(f"{where} 陈述正文不符")
            if proof:
                body = page.proofs.get(block["proof"], {}).get("proof_content", "")
                if normalize(body) != normalize(fields["proof"]):
                    errors.append(f"{where} 证明缺失或内容不符")
            number = block["label"]
            if not number or number in numbers:
                errors.append(f"{where} 编号缺失或重复 {number} {numbers.get(number, '')}")
            numbers[number] = label
            covered.add((article, para, proof))
    for article, para in sorted(algorithms):
        errors.append(f"{article} §{para} 缺少正文 Algorithm 节点")
    graph = web / "dep_graph_document.html"
    ids = set(re.findall(r'id="([^"]+)"', graph.read_text(encoding="utf8"))) if graph.exists() else set()
    for label in sorted(nodes):
        if label not in ids:
            errors.append(f"{label} 在依赖图页面缺失")
        if seen[label] != 1:
            errors.append(f"{label} 网页出现 {seen[label]} 次，预期 1 次")
    for article, para, proof in sorted(required - covered):
        errors.append(f"{article} §{para} 缺少{'命题' if proof else '定义'}节点")
    if not errors:
        print(f"通过：{len(docs)} 篇成果，{len(required)} 个正文条目，"
              f"{len(nodes)} 个网页节点（{sum(v[1] for v in nodes.values())} 个证明）。")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--web", type=Path, default=f.ROOT / "blueprint/web")
    parser.add_argument("--chapter", default="01")
    args = parser.parse_args()
    group = f.group("foundations" if args.chapter == "01" else "section02")
    nodes = architect.tags(architect.owned(f.closure(group.impl), group.nodes))
    docs = sorted((f.ROOT / "docs/成果").glob(f"{args.chapter}_*/*/{args.chapter}.*.md"))
    appendix = sorted((f.ROOT / "blueprint/src").glob(f"appendix{args.chapter}*.tex"))
    errors = check(args.web, nodes, docs, appendix)
    if errors:
        raise SystemExit("\n".join(errors) + f"\n共 {len(errors)} 个问题。")


if __name__ == "__main__":
    main()
