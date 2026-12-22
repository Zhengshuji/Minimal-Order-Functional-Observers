"""Regression tests for the new library boundaries, independent of Lean caches."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import foundations as f


class Architecture(unittest.TestCase):
    def test_no_reverse_edges(self):
        for source, target in [
            ("Q1.LinearAlgebra.Row", "Q1.ControlTheory.Basic"),
            ("Q1.ControlTheory.Basic", "Q1.Observer.Model.Definitions"),
            ("Q1.Observer.Model.Main", "Q1.Audit.Foundations"),
        ]:
            with self.subTest(source=source), self.assertRaises(SystemExit):
                f.check_edge(source, target)

    def test_spec_rejects_proof(self):
        with self.assertRaises(SystemExit):
            f.check_specs({"Q1.Test.Statements": (None, "theorem hidden : True := trivial")})

    def test_draft_can_exist_without_implementation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dest = root / "Q1/Foundations/Statements.lean"
            dest.parent.mkdir(parents=True)
            dest.write_text("namespace Q1.Sample\nabbrev claim_statement : Prop := True\n"
                            "end Q1.Sample\n", encoding="utf8")
            bp = root / "draft.md"
            bp.write_text("- @sample.claim Q1.Sample.claim - sample\n", encoding="utf8")
            with patch.object(f, "LEAN", root), patch.object(f, "ROOT", root), \
                    patch.object(f, "BP", bp), patch.object(sys, "argv", ["test", "--specs-only"]):
                f.main()
                bp.write_text("- @sample.claim Q1.Sample.claim missing sample\n", encoding="utf8")
                with self.assertRaises(SystemExit):
                    f.main()
                dest.write_text("import Q1.Section01_Legacy.Main\n", encoding="utf8")
                with self.assertRaises(SystemExit):
                    f.main()

    def test_separate_imports(self):
        specs = f.closure("Q1.Foundations.Statements")
        f.check_specs(specs)
        self.assertNotIn("Q1.Observer.Model.Main", specs)
        self.assertIn("Q1.ControlTheory.Observability.Statements", specs)
        self.assertNotIn("Q1.ControlTheory.Observability.Invariance", specs)


if __name__ == "__main__":
    unittest.main()
