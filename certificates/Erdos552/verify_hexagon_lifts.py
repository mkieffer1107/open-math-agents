"""Regenerate the ten DIMACS inputs and check their compressed LRAT proofs."""

import csv
import gzip
import hashlib
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
PROOFS = ROOT / "hexagon-proofs"


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 verify_hexagon_lifts.py CAKE_LPR_EXECUTABLE")
    checker = Path(sys.argv[1]).resolve(strict=True)
    with (PROOFS / "verified.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    if [int(row["case"]) for row in rows] != list(range(10)):
        raise ValueError("expected certificate rows for cases 0 through 9")
    with TemporaryDirectory() as work:
        temporary = Path(work)
        subprocess.run(
            [sys.executable, ROOT / "classify_hexagon_quotients.py"],
            cwd=temporary, check=True,
        )
        for row in rows:
            case = row["case"]
            formula = temporary / "problem.cnf"
            proof = temporary / "proof.lrat"
            subprocess.run(
                [sys.executable, ROOT / "encode_hexagon_lift.py", "generate", case, formula],
                cwd=temporary, check=True,
            )
            with gzip.open(PROOFS / f"case-{case}.lrat.gz", "rb") as source, proof.open("wb") as target:
                shutil.copyfileobj(source, target)
            if sha256(formula) != row["dimacs_sha256"] or sha256(proof) != row["lrat_sha256"]:
                raise ValueError(f"case {case} does not match its verification receipt")
            checked = subprocess.run(
                [checker, "--CML_HEAP_SIZE=512", "--CML_STACK_SIZE=128", formula, proof],
                capture_output=True, text=True, check=True,
            )
            if "s VERIFIED UNSAT" not in checked.stdout.splitlines():
                raise ValueError(f"case {case} failed proof verification\n{checked.stdout}{checked.stderr}")
            print(f"case {case}: VERIFIED UNSAT", flush=True)


if __name__ == "__main__":
    main()
