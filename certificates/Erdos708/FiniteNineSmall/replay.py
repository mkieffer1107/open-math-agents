#!/usr/bin/env python3
"""Replay the nine-input certificate for maxima between 13 and 88."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from math import prod
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


BANDS = ((13, 24), (25, 40), (41, 56), (57, 72), (73, 88))
SUMMARY = re.compile(r"(\d+)\.\.(\d+): (\d+) sets after pruning, (\d+) through factorization, (\d+) unresolved")
ANCHOR_SUMMARY = re.compile(r"Checked (\d+) candidates, (\d+) needed residues")


def require_process(args, allowed=(0,), input_text=None):
    result = subprocess.run([str(arg) for arg in args], input=input_text, text=True, capture_output=True)
    if result.returncode not in allowed:
        raise RuntimeError(f"{' '.join(map(str, args))} exited with {result.returncode}\n{result.stdout}{result.stderr}")
    return result.stdout.splitlines()


def unresolved_targets(lines):
    targets = []
    for line in lines:
        words = line.split()
        if len(words) != 11 or words[0] != "Remaining":
            raise ValueError(f"Invalid target line {line!r}")
        maximum, *inputs = map(int, words[1:])
        if max(inputs) != maximum or min(inputs) < 2 or len(set(inputs)) != 9:
            raise ValueError(f"Invalid input set {inputs}")
        targets.append((maximum, tuple(inputs)))
    return targets


def covered_by_prime_groups(maximum, inputs):
    if maximum < 85 or maximum > 88:
        return False
    target = prod(inputs)
    valuation = {}
    for prime in (2, 3, 5, 7, 11, 13, 17):
        valuation[prime] = 0
        while target % prime == 0:
            target //= prime
            valuation[prime] += 1
    if target != 1 or valuation[2] > 11 or valuation[3] > 2 or valuation[7] > 1:
        return False
    if valuation[11] == valuation[13] == valuation[17] == 3:
        return valuation[5] <= 3
    return (valuation[17] == 0 and valuation[11] in (5, 6)
            and valuation[11] + valuation[13] == 9 and valuation[5] <= 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="c++")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--block-size", type=int, default=6_000_000)
    args = parser.parse_args()
    if args.workers < 1 or args.block_size < 1:
        parser.error("workers and block-size must be positive")

    source = Path(__file__).resolve().parent
    with TemporaryDirectory() as directory, ThreadPoolExecutor(max_workers=args.workers) as pool:
        names = ("enumerate", "anchors", "residues")
        binaries = {name: Path(directory) / name for name in names}

        def build(name):
            require_process([args.compiler, "-std=c++17", "-O3", source / f"{name}.cpp", "-o", binaries[name]])

        list(pool.map(build, names))

        def enumerate_band(band):
            lines = require_process([binaries["enumerate"], *band], allowed=(0, 1))
            result = SUMMARY.fullmatch(lines[-1])
            if result is None or tuple(map(int, result.groups()[:2])) != band:
                raise ValueError(f"Missing enumeration receipt for {band}")
            targets = unresolved_targets(lines[:-1])
            if len(targets) != int(result[5]):
                raise ValueError(f"Wrong number of targets for {band}")
            return targets, lines[-1]

        all_targets = []
        for targets, receipt in pool.map(enumerate_band, BANDS):
            all_targets.extend(targets)
            print(receipt, flush=True)

        inputs = "".join(" ".join(map(str, (maximum, *values))) + "\n" for maximum, values in all_targets)
        lines = require_process([binaries["anchors"]], input_text=inputs)
        result = ANCHOR_SUMMARY.fullmatch(lines[-1])
        targets = unresolved_targets(lines[:-1])
        if result is None or (int(result[1]), int(result[2])) != (len(all_targets), len(targets)):
            raise ValueError("Incomplete anchor receipt")
        print(lines[-1], flush=True)

        checks = []
        total_period = 0
        representatives = {}
        group_covered = 0
        for maximum, values in targets:
            if covered_by_prime_groups(maximum, values):
                group_covered += 1
                continue
            representatives.setdefault((maximum, prod(values)), values)
        print(f"Covered {group_covered} candidates by grouped prime multiples", flush=True)
        for (maximum, _), values in representatives.items():
            inputs = " ".join(map(str, values)) + "\n"
            lines = require_process([binaries["residues"], maximum], input_text=inputs)
            period, = re.fullmatch(r"Period (\d+)", lines[0]).groups()
            period = int(period)
            total_period += period
            for start in range(0, period, args.block_size):
                checks.append((maximum, inputs, start, min(period, start + args.block_size)))

        def check_block(block):
            maximum, inputs, start, end = block
            lines = require_process([binaries["residues"], maximum, start, end], input_text=inputs)
            if len(lines) != 1 or not re.fullmatch(rf"Covered \[{start}, {end}\) in \d+ checked windows", lines[0]):
                raise ValueError(f"Incomplete residue receipt for {block}")

        for _ in pool.map(check_block, checks):
            pass
        print(f"Covered all {total_period} residue classes across {len(representatives)} distinct targets")


if __name__ == "__main__":
    main()
