"""Regression tests for the new library boundaries, independent of Lean caches."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import foundations as f
import architect
from graphlib import CycleError


class ArchitectChecks(unittest.TestCase):
    def test_boundary(self):
        for mod, src in [
            ("Q1.Tools.Basic", ""), ("Q1.Section01.Basic", ""),
            ("Q1.Test", "import Q1.Tools.Basic"),
            ("Q1.Test", "theorem unsound : False := by sorry"),
            ("Q1.Test", "axiom assumption : False"),
        ]:
            with self.subTest(mod=mod, src=src), self.assertRaises(SystemExit):
                architect.check_boundary({mod: (None, src)})

    def test_missing_proof_and_duplicate_label(self):
        src = (f.LEAN / "Q1/Foundations/Bridges.lean").read_text(encoding="utf8")
        for broken in (src.replace("(proof :=", "(other :="), src + src):
            with self.assertRaises(SystemExit):
                architect.tags({"Q1.Test": (None, broken)})

    def test_second_section_and_native_graph_failures(self):
        mod = "Q1.Sample.Definitions"
        src = '''namespace Q1.Sample
@[blueprint "sample.base"
  (title := /-- 02.01.01 §3.1 样例 -/)
  (statement := /-- 自然数零。 -/)]
def base : Nat := 0
end Q1.Sample
'''
        with self.assertRaises(SystemExit):
            architect.tags({mod: (None, src + src.replace("sample.base", "sample.Base"))})
        sources = {mod: (Path("Sample.lean"), src)}
        data = {"node": {"latexLabel": "sample.base", "name": "Q1.Sample.base",
                         "title": "02.01.01 §3.1 样例", "hasLean": True, "notReady": False,
                         "statement": {"text": "自然数零。"}, "proof": None,
                         "location": {"module": mod}},
                "statementUses": [], "proofUses": []}

        def check(items):
            architect.check_graph(f.group("foundations"), sources, items, lambda *_: None)

        check([data])
        for bad in ([], [data, data], [dict(data, statementUses=["missing"])]):
            with self.assertRaises(SystemExit):
                check(bad)
        with self.assertRaises(CycleError):
            check([dict(data, statementUses=["sample.base"])])

    def test_current_section(self):
        f.main(["--group", "foundations", "--check"])


class BlueprintBindings(unittest.TestCase):
    def test_index_is_independent_of_prose(self):
        with tempfile.TemporaryDirectory() as tmp:
            doc = Path(tmp) / "Example.md"
            doc.write_text("- @legacy.claim Q1.X - old", encoding="utf8")
            self.assertEqual(f.node_ids(doc), ["legacy.claim"])
            doc.with_suffix(".index.md").write_text("- @shared.claim Q1.Y - new", encoding="utf8")
            self.assertEqual(f.node_ids(doc), ["shared.claim"])
            doc.write_text("Reorganized mathematical argument", encoding="utf8")
            self.assertEqual(f.node_ids(doc), ["shared.claim"])


SAMPLE_CONFIG = {
    "sample": {
        "title": "Sample",
        "blueprint": "blueprint/sample.md",
        "spec": "Q1.Sample.Statements",
        "impl": "Q1.Sample.Main",
        "audit": "Q1/Audit/Sample.lean",
        "guide": "generated/sample.md",
    }
}


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf8")


class Architecture(unittest.TestCase):
    def test_no_reverse_edges(self):
        for source, target in [
            ("Q1.LinearAlgebra.Row", "Q1.ControlTheory.Basic"),
            ("Q1.ControlTheory.Basic", "Q1.Observer.Model.Definitions"),
            ("Q1.Observer.Model.Main", "Q1.Audit.Foundations"),
            ("Q1.LinearAlgebra.Compression.Proofs.Stack", "Q1.Observer.Model.Definitions"),
        ]:
            with self.subTest(source=source), self.assertRaises(SystemExit):
                f.check_edge(source, target)

    def test_spec_rejects_proof(self):
        with self.assertRaises(SystemExit):
            f.check_specs({"Q1.Test.Statements": (None, "theorem hidden : True := trivial")})

    def test_draft_can_exist_without_implementation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "lean"
            write(lean / "Q1/Sample/Statements.lean",
                  "namespace Q1.Sample\nabbrev claim_statement : Prop := True\nend Q1.Sample\n")
            blueprint = root / "blueprint/sample.md"
            write(blueprint, "- @sample.claim Q1.Sample.claim - sample\n")
            with patch.object(f, "ROOT", root), patch.object(f, "LEAN", lean), \
                    patch.object(f, "GROUP_CONFIGS", SAMPLE_CONFIG):
                group = f.group("sample")
                f.generate(group, specs_only=True)
                for bad in [
                    "- @sample.claim Q1.Sample.claim missing sample\n",
                    "- @sample.claim Q1.Sample.missing - sample\n",
                ]:
                    write(blueprint, bad)
                    with self.assertRaises(SystemExit):
                        f.generate(group, specs_only=True)
                write(blueprint, "- @sample.claim Q1.Sample.claim - sample\n")
                write(lean / "Q1/Sample/Statements.lean",
                      "import Q1.Section01_Legacy.Main\n")
                with self.assertRaises(SystemExit):
                    f.generate(group, specs_only=True)

    def test_missing_proof_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "lean"
            write(lean / "Q1/Sample/Statements.lean",
                  "namespace Q1.Sample\nabbrev claim_statement : Prop := True\nend Q1.Sample\n")
            write(lean / "Q1/Sample/Main.lean", "import Q1.Sample.Statements\n")
            write(root / "blueprint/sample.md", "- @sample.claim Q1.Sample.claim - sample\n")
            with patch.object(f, "ROOT", root), patch.object(f, "LEAN", lean), \
                    patch.object(f, "GROUP_CONFIGS", SAMPLE_CONFIG):
                group = f.group("sample")
                with self.assertRaises(SystemExit):
                    f.generate(group)

    def test_cross_group_dependency_and_duplicate_id(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "lean"
            write(lean / "Q1/Sample/Statements.lean",
                  "namespace Q1.Sample\nabbrev claim_statement : Prop := True\nend Q1.Sample\n")
            write(root / "blueprint/alpha.md",
                  "- @alpha.base Q1.Alpha.base - base\n")
            beta = root / "blueprint/beta.md"
            write(beta, "- @beta.use Q1.Sample.claim alpha.base use\n")
            configs = {
                "alpha": {
                    "title": "Alpha", "blueprint": "blueprint/alpha.md",
                    "spec": "Q1.Alpha.Statements", "impl": "Q1.Alpha.Main",
                    "audit": "Q1/Audit/Alpha.lean", "guide": "generated/alpha.md",
                },
                "beta": {
                    "title": "Beta", "blueprint": "blueprint/beta.md",
                    "spec": "Q1.Sample.Statements", "impl": "Q1.Sample.Main",
                    "audit": "Q1/Audit/Beta.lean", "guide": "generated/beta.md",
                },
            }
            with patch.object(f, "ROOT", root), patch.object(f, "LEAN", lean), \
                    patch.object(f, "GROUP_CONFIGS", configs):
                f.generate(f.group("beta"), specs_only=True)
                write(beta, "- @alpha.base Q1.Sample.claim - duplicate\n")
                with self.assertRaises(SystemExit):
                    f.generate(f.group("beta"), specs_only=True)

    def test_separate_imports(self):
        specs = f.closure("Q1.Foundations.Statements")
        f.check_specs(specs)
        self.assertNotIn("Q1.Observer.Model.Main", specs)
        self.assertIn("Q1.ControlTheory.Observability.Statements", specs)
        self.assertNotIn("Q1.ControlTheory.Observability.Invariance", specs)

        compression = f.closure("Q1.Compression.Statements")
        f.check_specs(compression)
        self.assertIn("Q1.LinearAlgebra.Compression.Statements", compression)
        self.assertNotIn("Q1.LinearAlgebra.Compression.Main", compression)
        self.assertNotIn("Q1.LinearAlgebra.Compression.Proofs.Stack", compression)

    def test_generated_crosswalks_are_current(self):
        f.main(["--check"])


if __name__ == "__main__":
    unittest.main()
