"""Typeset both language editions of the selected manuscripts with Tectonic."""
import argparse
import json
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="Basenames from catalogue.json (default: all)")
    requested = parser.parse_args().modules
    available = [r["module"] for r in json.loads((ROOT / "catalogue.json").read_text())]
    for module in requested:
        if module not in available:
            parser.error(f"Unknown module: {module}")
    for module in requested or available:
        for lang in ("zh", "en"):
            manuscript = ROOT / "preprints" / lang / f"{module}.tex"
            out = ROOT / ".build" / "tex" / lang
            out.mkdir(parents=True, exist_ok=True)
            subprocess.run(["tectonic", "--keep-logs", "-Z", "search-path=preprints",
                            "--outdir", str(out), str(manuscript)], cwd=ROOT, check=True)
            shutil.copyfile(out / f"{module}.pdf", manuscript.with_suffix(".pdf"))


if __name__ == "__main__":
    main()
