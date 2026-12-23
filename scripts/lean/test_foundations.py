"""Regression tests for the new library boundaries, independent of Lean caches."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import foundations as f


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
