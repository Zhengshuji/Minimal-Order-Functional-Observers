"""Generate project reading pages and optionally compare a local LeanArchitect export."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "lean"))
import architect
import foundations as f


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", default="foundations")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--native", action="store_true",
                        help="read the graph exported by ExportBlueprint.lean")
    args = parser.parse_args()
    g = f.group(args.group)
    if not g.architect:
        parser.error(f"{g.name} has no LeanArchitect entry yet")
    f.main(["--group", g.name] + (["--check"] if args.check else []))
    if args.native:
        path = f.LEAN / ".lake/build/blueprint" / f"{g.impl}.graph.json"
        if not path.exists():
            parser.error(f"first run lake env lean --run scripts/lean/ExportBlueprint.lean {g.impl}")
        foreign = f.foreign_nodes(g.name) if g.nodes else {}
        architect.check_export(g, f.closure(g.impl), path.parent, f.save, args.check, foreign=foreign)


if __name__ == "__main__":
    main()
