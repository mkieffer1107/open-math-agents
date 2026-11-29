"""Compile all 96 primality witnesses and audit the final Lean theorem."""
import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="pinned Lean project containing the A113889 reduction")
    parser.add_argument("--jobs", type=int, default=1, help="independent certificate modules to compile at once")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    project = args.project.resolve()
    base = Path(__file__).resolve().parent
    subprocess.run(["lake", "build", "OMAReductions.R_oeis_a113889_R1"], cwd=project, check=True)
    binary = subprocess.check_output(["lake", "env", "which", "lean"], cwd=project, text=True).strip()
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
    paths = [str((project / part).resolve()) for part in search.split(os.pathsep) if part]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(base), *paths])}

    def build(name):
        path = Path("A113889") / name
        cmd = [binary, "-j1", "-o", str(path.with_suffix(".olean")), str(path.with_suffix(".lean"))]
        result = subprocess.run(cmd, cwd=base, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        return result.stdout

    build("Kernel")
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(build, name) for name in ["Table95", *(f"Part{i:02}" for i in range(31))]]
        for future in concurrent.futures.as_completed(futures):
            future.result()
    build("Prime293")
    output = build("Solution")
    match = re.search(r"'OMA\.solution' depends on axioms: \[([^\]]+)\]", output)
    if not match:
        raise SystemExit("Lean did not print the axiom report for OMA.solution")
    axioms = {word.strip() for word in match.group(1).split(",")}
    if extra := axioms - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Additional axioms: {sorted(extra)}")


if __name__ == "__main__":
    main()
