"""Run in the pinned Lean environment with CaDiCaL 2.1.2 on PATH."""

import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

from fan_cnf import write_fan, check_sharp
from check import main as point_checks


def run(root, k, seconds):
    cnf = root / f'fan{k}.cnf'
    proof = root / f'fan{k}.lrat'
    ids, clauses = write_fan(k, 2**k, cnf)
    print('DIMACS sha256', hashlib.sha256(cnf.read_bytes()).hexdigest(), flush=True)
    cmd = ['cadical', '-q', '--lrat', '--no-binary']
    # No trace requested for the open instance under a bounded search.
    if k == 5:
        cmd = ['cadical', '-q']
    try:
        result = subprocess.run(cmd + [str(cnf)] + ([str(proof)] if k < 5 else []),
                                capture_output=True, text=True, timeout=seconds)
    except subprocess.TimeoutExpired:
        if k < 5:
            raise
        print(f'No conclusion after {seconds} seconds on the 32-point instance.')
        return
    print('solver exit', result.returncode, result.stdout[:100], result.stderr[:160], flush=True)
    if k < 5:
        if result.returncode != 20:
            raise RuntimeError('Small test did not return UNSAT')
        print('trace bytes', proof.stat().st_size, flush=True)
        import rup
        rup.validate(clauses, proof)
    elif result.returncode == 0:
        print('The 32-point search is inconclusive.')
    elif result.returncode in (10, 20):
        (root / 'candidate.log').write_text(result.stdout, encoding='ascii')
        raise RuntimeError('Candidate result on open instance needs separate verification')
    else:
        raise RuntimeError('Unexpected solver exit')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--open-seconds', type=int, default=0)
    parser.add_argument('--work', type=Path)
    args = parser.parse_args()
    if not __debug__:
        sys.exit('This check requires Python assertions.')
    with tempfile.TemporaryDirectory() as d:
        root = args.work or Path(d)
        root.mkdir(exist_ok=True, parents=True)
        point_checks()
        print('CaDiCaL', subprocess.check_output(['cadical', '--version'], text=True).strip())
        for k in range(2, 6):
            check_sharp(k, *write_fan(k, 2**k - 1, root / f'sharp{k}.cnf'))
            if k < 5 or args.open_seconds:
                run(root, k, 900 if k < 5 else args.open_seconds)


if __name__ == '__main__':
    main()
