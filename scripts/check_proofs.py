"""Build the chosen modules and inspect the transitive axioms of each listed theorem."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from prepare import main as prepare_registry

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(module, declarations):
    lines = [f"import Proofs.{module}", *(f"#print axioms {name}" for name in declarations)]
    with TemporaryDirectory(dir=LEAN / ".lake") as directory:
        source = Path(directory) / "Audit.lean"
        source.write_text("\n".join(lines) + "\n")
        result = subprocess.check_output(["lake", "env", "lean", str(source)], cwd=LEAN, text=True)
    for name in declarations:
        if f"'{name}' does not depend on any axioms" in result:
            continue
        match = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", result)
        if not match:
            raise RuntimeError(f"Missing axiom report for {module}: {name}\n{result}")
        unexpected = {item.strip() for item in match[1].split(",")} - ALLOWED
        if unexpected:
            raise RuntimeError(f"{module}: {name} uses {sorted(unexpected)}")
    print(f"{module}: checked {len(declarations)} declaration(s).", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="Basenames from catalogue.json (default: all)")
    requested = parser.parse_args().modules
    catalogue = json.loads((ROOT / "catalogue.json").read_text())
    proofs = {entry["module"]: entry["theorems"] for entry in catalogue}
    for module in requested:
        if module not in proofs:
            parser.error(f"Unknown module: {module}")
    modules = requested or list(proofs)
    prepare_registry()
    targets = [f"+Proofs.{module}:olean" for module in modules]
    subprocess.run(["lake", "build", *targets], cwd=LEAN, check=True)
    for module in modules:
        audit(module, proofs[module])


if __name__ == "__main__":
    main()
