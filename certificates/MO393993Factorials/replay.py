"""Recheck the finite factorial theorem from its Lean sources."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import subprocess

from render_segments import render


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="pinned project containing the merged reduction")
    parser.add_argument("--jobs", default=1, type=int, help="independent segment proofs to run at once")
    parser.add_argument("--interim", action="store_true", help="check the theorem through 1,450,040")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    project = args.project.resolve()
    root = Path(__file__).resolve().parent
    names = render(root / "Factorial393")
    for row in (root / "SHA256SUMS").read_text().splitlines():
        expected, name = row.split()
        actual = hashlib.sha256((root / name).read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f"Source digest mismatch for {name}: {actual}")
    subprocess.run(["lake", "build", "OMAReductions.R_mo_393993_R1"], cwd=project, check=True)

    def lake_value(*args):
        return subprocess.check_output(["lake", "env", *args], cwd=project, text=True).strip()

    binary = lake_value("which", "lean")
    dependencies = [str((project / p).resolve()) for p in lake_value("printenv", "LEAN_PATH").split(os.pathsep) if p]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(root), *dependencies])}

    def build(name):
        stem = Path("Factorial393") / name
        cmd = [binary, "-j1", "-o", str(stem.with_suffix(".olean")), str(stem.with_suffix(".lean"))]
        checked = subprocess.run(cmd, cwd=root, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(checked.stdout if checked.returncode else f"Checked {name}", flush=True)
        checked.check_returncode()
        return checked.stdout

    build("Code")
    if args.interim:
        names = names[:7]
    else:
        build("Arithmetic")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(build, names))
    if args.interim:
        theorem = "OMA.Factorial393.prefix_1450040"
        output = build("Interim")
    else:
        theorem = "OMA.solution"
        build("Checked")
        output = build("Solution")
    match = re.search("'" + re.escape(theorem) + r"' depends on axioms: \[([^\]]+)\]", output)
    if not match:
        raise SystemExit(f"Missing axiom report for {theorem}")
    axioms = set(x.strip() for x in match.group(1).split(","))
    if extra := axioms - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Additional axioms: {sorted(extra)}")
    print(match.group())


if __name__ == "__main__":
    main()
