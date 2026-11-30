"""Verify explicit proper-divisor sums. Run with Python 3 and the companion archive."""

import csv
import gzip
from math import gcd, prod
from pathlib import Path
import sys


def check_row(row):
    bases = tuple(map(int, row["bases"].split(",")))
    powers = tuple(map(int, row["exponents"].split(",")))
    n = int(row["n"])
    if not (len(bases) == len(powers) == 8 and min(powers) > 0 and sum(powers) == 10):
        raise ValueError("invalid exponent pattern")
    if bases != tuple(sorted(set(bases))) or any(p < 3 or p % 2 == 0 for p in bases):
        raise ValueError("bases must be distinct increasing odd integers")
    if any(gcd(p, q) != 1 for i, p in enumerate(bases) for q in bases[:i]):
        raise ValueError("bases must be pairwise coprime")
    if prod(p**e for p, e in zip(bases, powers)) != n:
        raise ValueError("factor product differs from the named integer")

    divisors = [1]
    for p, e in zip(bases, powers):
        divisors = [d * p**j for j in range(e + 1) for d in divisors]
    divisors.sort()
    proper = divisors[:-1]
    if divisors[-1] != n or len(set(divisors)) != len(divisors):
        raise ValueError("invalid divisor list")
    mask = int(row["excess_mask"], 16)
    if mask < 0 or mask.bit_length() > len(proper):
        raise ValueError("mask extends beyond the proper divisors")
    selected = [d for i, d in enumerate(proper) if ((mask >> i) & 1) == 0]
    if any(d <= 0 or d >= n or n % d for d in selected) or sum(selected) != n:
        raise ValueError("selected divisors do not certify the integer")
    return n, powers


def main(path):
    seen = set()
    patterns = {}
    previous = None
    with gzip.open(path, "rt", encoding="ascii", newline="") as source:
        rows = csv.DictReader(source, delimiter="\t")
        columns = ["case", "shard", "input_row", "bases", "exponents", "n", "excess_mask"]
        if rows.fieldnames != columns:
            raise ValueError("unexpected certificate columns")
        for row in rows:
            case, shard, index = key = tuple(int(row[k]) for k in columns[:3])
            if not (0 <= case < 36 and 0 <= shard < 8 and index > 0):
                raise ValueError(f"invalid row address {key}")
            if previous is not None and previous >= key:
                raise ValueError(f"repeated or unordered row address {key}")
            n, powers = check_row(row)
            if patterns.setdefault(case, powers) != powers or n in seen:
                raise ValueError(f"inconsistent exponent pattern or duplicate integer at {key}")
            seen.add(n)
            previous = key
    if len(seen) != 14014 or len(set(patterns.values())) != 36:
        raise ValueError("incomplete witness archive")
    print(f"{len(seen):,} distinct odd integers verified across {len(patterns)} exponent patterns")
    print(f"Smallest integer: {min(seen)}")
    print(f"Largest integer: {max(seen)}")


if __name__ == "__main__":
    default = Path(__file__).with_name("Erdos470EightFixed.tsv.gz")
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else default)
