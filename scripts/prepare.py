"""Install the exact Left to Solve statements and earlier reductions used by the proofs."""
import base64
import hashlib
import json
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def install(revision, source, checksum):
    directory, name = source.split("/")
    category, prefix = {"statements": ("OMAStatements", "S_"),
                        "reductions": ("OMAReductions", "R_")}[directory]
    module = prefix + Path(name).stem.replace("-", "_").replace(".", "_")
    destination = LEAN / ".lake" / "registry" / category / (module + ".lean")
    if destination.exists() and hashlib.sha256(destination.read_bytes()).hexdigest() == checksum:
        return
    url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{revision}/{source}"
    curl = ["curl", "--fail", "--silent", "--show-error", "--location",
            "--retry", "2", "--max-time", "90"]
    try:
        data = subprocess.check_output([*curl, url])
    except subprocess.CalledProcessError:
        api = (f"https://api.github.com/repos/lefttosolve2/open-math-agents/"
               f"contents/{source}?ref={revision}")
        response = json.loads(subprocess.check_output([*curl, api]))
        data = base64.b64decode(response["content"])
    if hashlib.sha256(data).hexdigest() != checksum:
        raise ValueError(f"SHA-256 mismatch for {source} at {revision}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=destination.parent, delete=False) as tmp:
        tmp.write(data)
        temporary = Path(tmp.name)
    temporary.replace(destination)


def main():
    lock = json.loads((LEAN / "registry-lock.json").read_text())
    with ThreadPoolExecutor(max_workers=4) as pool:
        tasks = [pool.submit(install, lock["revision"], source, digest)
                 for source, digest in lock["files"].items()]
        for task in tasks:
            task.result()
    print(f"Verified {len(lock['files'])} upstream modules.")


if __name__ == "__main__":
    main()
