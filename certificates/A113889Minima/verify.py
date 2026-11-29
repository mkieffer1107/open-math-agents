"""Independently replay the finite A113889 table with Python 3 and PARI/GP."""

import argparse
import csv
import gzip
import json
import math
from pathlib import Path
import subprocess


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def read_rows(path):
    with path.open() as file:
        return list(csv.DictReader(file, delimiter="\t"))


def verify(directory, gp):
    entries = read_rows(directory / "entries.tsv")
    require([int(row["index"]) for row in entries] == list(range(5, 101)), "missing or repeated index")
    primes = [n for n in range(2, 542) if all(n % p for p in range(2, math.isqrt(n) + 1))]
    certificates_path = directory / "primality.json.gz"
    with gzip.open(certificates_path, "rt") as file:
        certificates = json.load(file)
    witnesses = {}
    for row in read_rows(directory / "composites.tsv"):
        key = int(row["index"]), int(row["prefix_length"])
        require(key not in witnesses, ("duplicate witness", key))
        witnesses[key] = row["kind"], int(row["value"])
    count = len(witnesses)
    for row in entries:
        index, p, k = (int(row[field]) for field in ("index", "prime", "least_prefix_length"))
        require(primes[index - 1] == p and k > 0, ("index or length mismatch", index))
        totals = {"d": 0, "f": 0}
        for j in range(1, k):
            n = int("7" * j + str(p))
            kind, value = witnesses.pop((index, j))
            if kind == "d":
                valid = 1 < value < n and n % value == 0
            else:
                valid = kind == "f" and pow(value, n, n) != value % n
            require(valid, ("invalid compositeness witness", index, j))
            totals[kind] += 1
        require(totals["d"] == int(row["proper_divisor_witnesses"]), ("divisor count", index))
        require(totals["f"] == int(row["fermat_witnesses"]), ("Fermat count", index))
        n = int("7" * k + str(p))
        cert = n if n < 2**64 else certificates.pop(str(index))
        require((cert[0][0] if isinstance(cert, list) else cert) == n, ("certificate subject", index))
        program = ("default(parisizemax,4000000000);\nc="
                   + json.dumps(cert, separators=(",", ":"))
                   + ";\nprint(primecertisvalid(c));\nquit;\n")
        result = subprocess.run([gp, "-q", "-f", "-s", "300M"], input=program,
                                text=True, capture_output=True, check=True)
        require(result.stdout.strip() == "1", ("invalid primality certificate", index, result.stderr))
    require(not witnesses and not certificates, "unused certificates")
    print(f"Verified {len(entries)} least lengths and all {count} shorter composite prefixes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp", help="PARI/GP executable")
    args = parser.parse_args()
    verify(Path(__file__).resolve().parent, args.gp)
