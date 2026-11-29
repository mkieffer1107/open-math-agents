"""Build the bounded classification of the original OEIS terms."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", required=True, type=Path)
parser.add_argument("--reduction", required=True, type=Path, help="Original reduction from PR 120368")
parser.add_argument("--jobs", default=2, type=int)
args = parser.parse_args()
if args.jobs < 1:
    parser.error("--jobs must be positive")
directory = args.output.resolve()
directory.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env["LEAN_PATH"] = str(directory) + os.pathsep + env["LEAN_PATH"]
reduction = args.reduction.read_bytes()
if hashlib.sha256(reduction).hexdigest() != "f69bf734c96031a5f0f64cd90b097618b028549addb28cb62fde75ba9d1bc696":
    raise ValueError("Expected the verified reduction from PR 120368")

def compile_one(path):
    subprocess.run(["lean", "-j2", "-o", path.with_suffix(".olean"), path], cwd=directory,
                   env=env, check=True)

def build_range(pair):
    lo, hi = pair
    path = directory / f"A373348_{lo}_{hi}.lean"
    subprocess.run([sys.executable, here / "generate.py", root / "A373348-p30000.tsv",
                    str(lo), str(hi), path], check=True)
    compile_one(path)

core = directory / "A373348FiniteTools.lean"
core.write_bytes((root / core.name).read_bytes())
compile_one(core)
bounds = [13,100,*range(125,1001,25)]
ranges = [(13,100)]+[(hi-24,hi) for hi in bounds[2:]]
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    list(pool.map(build_range, ranges))
joined = directory / "A373348Range1000.lean"
subprocess.run([sys.executable, here / "group_ranges.py", joined, *map(str,bounds)], check=True)
compile_one(joined)
target = directory / "A373348Classification.lean"
target.write_bytes(b"import A373348Range1000\n" + reduction + (here / "classification.lean.inc").read_bytes())
compile_one(target)

window = directory / "A373348ExactWindow.lean"
window.write_bytes(reduction + (here / "exact-window.lean.inc").read_bytes())
compile_one(window)
