#!/usr/bin/env python3
"""Replay the exact candidate checks for the next nine-input maxima."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from math import prod
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from grouped_primes import covered_by_groups
from replay import ANCHOR_SUMMARY, SUMMARY, require_process, unresolved_targets


DEFAULT_MAXIMA = tuple(range(89, 141))
MAXIMUM_SUMMARY = re.compile(r"M = (\d+), (\d+) sets, (\d+) products, (\d+) unresolved")
HEADER = "maximum\tcandidate_sets\tdistinct_products\tbefore_grouped_prime_check\tafter_grouped_prime_check"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="c++")
    parser.add_argument("--workers", type=int, default=1)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--maxima", type=int, nargs="+")
    selection.add_argument("--table", type=Path)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("workers must be positive")

    source = Path(__file__).resolve().parent
    expected_rows = None
    if args.table is not None:
        expected_rows = args.table.read_text().splitlines()
        if len(expected_rows) < 2 or expected_rows[0] != HEADER:
            parser.error("the proof table must supply a header and at least one maximum")
        maxima = tuple(int(row.split("\t")[0]) for row in expected_rows[1:])
        if maxima != tuple(sorted(set(maxima))):
            parser.error("the maxima in the proof table must be distinct and increasing")
    elif args.maxima:
        maxima = tuple(sorted(set(args.maxima)))
    else:
        maxima = DEFAULT_MAXIMA
        expected_rows = (source / "through140.tsv").read_text().splitlines()
    if min(maxima) < 89 or max(maxima) > 180:
        parser.error("the supported maxima range from 89 to 180")

    with TemporaryDirectory() as directory, ThreadPoolExecutor(max_workers=args.workers) as pool:
        enumerate_binary = Path(directory) / "enumerate_extended"
        anchors_binary = Path(directory) / "anchors"
        require_process([args.compiler, "-std=c++17", "-O3", source / "enumerate_extended.cpp", "-o", enumerate_binary])
        require_process([args.compiler, "-std=c++17", "-O3", source / "anchors.cpp", "-o", anchors_binary])

        def verify_maximum(maximum):
            lines = require_process([enumerate_binary, maximum, maximum], allowed=(0, 1))
            single = MAXIMUM_SUMMARY.fullmatch(lines[-2])
            run = SUMMARY.fullmatch(lines[-1])
            if single is None or run is None or (int(run[1]), int(run[2]), int(single[1])) != (maximum,) * 3:
                raise ValueError(f"Missing enumeration receipt for M = {maximum}")
            targets = unresolved_targets(lines[:-2])
            if (int(single[2]) != int(run[3]) or len(targets) != int(single[4]) or len(targets) != int(run[5])
                    or any(m != maximum for m, _ in targets)
                    or len({prod(inputs) for _, inputs in targets}) != len(targets)):
                raise ValueError(f"Invalid target count for M = {maximum}")
            remainder = [(m, a) for m, a in targets if not covered_by_groups(m, a)]
            row = (maximum, int(single[2]), int(single[3]), len(targets), len(remainder))
            return row, remainder

        rows = [HEADER]
        final_targets = []
        print(HEADER, flush=True)
        for row, remainder in pool.map(verify_maximum, maxima):
            formatted = "\t".join(map(str, row))
            print(formatted, flush=True)
            rows.append(formatted)
            final_targets.extend(remainder)

        inputs = "".join(" ".join(map(str, (m, *a))) + "\n" for m, a in final_targets)
        lines = require_process([anchors_binary], input_text=inputs)
        result = ANCHOR_SUMMARY.fullmatch(lines[-1])
        if result is None or int(result[1]) != len(final_targets):
            raise ValueError("Missing final anchor receipt")
        if int(result[2]):
            raise ValueError("Unresolved targets\n" + "\n".join(lines[:-1]))
        if expected_rows is not None and rows != expected_rows:
            raise ValueError("Enumeration counts differ from the checked table")
        print(f"Checked every selected maximum, with {len(final_targets)} final anchor covers", flush=True)


if __name__ == "__main__":
    main()
