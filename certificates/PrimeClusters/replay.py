"""Replay the project sources against the caller's existing lake env."""
import argparse
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", required=True, type=Path)
parser.add_argument("--jobs", default=2, type=int)
args = parser.parse_args()
if args.jobs < 1:
    parser.error("--jobs must be positive")
root = args.output.resolve()
src = root / "src"
out = root / "olean"
logs = root / "logs"
stamps = root / "stamps"
for directory in (out, logs, stamps):
    directory.mkdir(parents=True, exist_ok=True)
catalog = json.loads((Path(__file__).resolve().parent / "modules.json").read_text())["modules"]
dependencies = {}
keys = {}
target = "A244349Linked"
expected = {"propext", "Classical.choice", "Quot.sound"}
lean_version = subprocess.check_output(["lean", "--version"], text=True).strip()
mathlib_commit = subprocess.check_output(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True).strip()
os.environ["LEAN_PATH"] = str(out) + ":" + os.environ["LEAN_PATH"]

def leanfile(k):
    return Path(*k.split(".")).with_suffix(".lean")

def olean(k):
    return (out / leanfile(k)).with_suffix(".olean")

def logpath(k):
    return logs / (k + ".log")

def fingerprint(k):
    if k in keys:
        return keys[k]
    p = src / leanfile(k)
    content = p.read_bytes()
    sha = hashlib.sha256(content).hexdigest()
    if sha != catalog[k]["build_sha256"]:
        sys.exit("Source checksum mismatch: " + k)
    children = set()
    for mod in re.findall(rb"^(?:public\s+)?import\s+(\S+)", content, re.M):
        m = mod.decode()
        if m in catalog:
            children.add(m)
        elif m.split(".")[0] not in {"Mathlib", "Lean", "Std", "Batteries", "Aesop", "Qq"}:
            sys.exit("Unresolved project import: " + m)
    dependencies[k] = children
    ingredients = [lean_version, mathlib_commit, k, sha] + [fingerprint(i) for i in sorted(children)]
    keys[k] = hashlib.sha256("\n".join(ingredients).encode()).hexdigest()
    return keys[k]

def stamp(k):
    return stamps / (k + ".sha256")

def compile_one(k):
    tmp = olean(k).with_suffix(".new.olean")
    tmp.parent.mkdir(parents=True, exist_ok=True)
    args = ["lean", "-j2", "-R", str(src), "-o", str(tmp), str(src / leanfile(k))]
    before = time.monotonic()
    with logpath(k).open("w") as f:
        rc = subprocess.run(args, stdout=f, stderr=subprocess.STDOUT).returncode
    if rc == 0:
        os.replace(tmp, olean(k))
        stamp(k).write_text(keys[k] + "\n")
    return rc, time.monotonic() - before

def audit():
    s = logpath(target).read_text()
    print(s, flush=True)
    for name in ("MaynardBFT.consecutive_primes", "A244349.of_consecutive_primes", "A244349.full"):
        m = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", s)
        if not m:
            raise RuntimeError("Missing axiom audit for " + name)
        observed = set(re.findall(r"[^,\s]+", m.group(1)))
        if not observed <= expected:
            raise RuntimeError(f"Unexpected axiom in {name}: {observed - expected}")
    (root / "verified.json").write_text(json.dumps({
        "theorem": "A244349.full", "lean": lean_version, "mathlib": mathlib_commit,
        "module_count": len(keys), "fingerprint": keys[target], "print_axioms": s,
    }, indent=2) + "\n")

fingerprint(target)
done = {k for k in keys if olean(k).exists() and logpath(k).exists() and stamp(k).exists() and stamp(k).read_text().strip() == keys[k]}
workers = args.jobs
print(f"Replaying {len(keys)} modules ({len(done)} cached), {workers} concurrent Lean processes.", flush=True)
print(lean_version, mathlib_commit, flush=True)
active = {}
failed = set()
with futures.ThreadPoolExecutor(max_workers=workers) as pool:
    while len(done) < len(keys):
        active_names = set(active.values())
        ready = sorted(k for k in keys if k not in done and k not in active_names and k not in failed and dependencies[k] <= done)
        for k in ready[:workers-len(active)]:
            active[pool.submit(compile_one, k)] = k
        if not active:
            break
        finished, _ = futures.wait(active, return_when=futures.FIRST_COMPLETED)
        for f in finished:
            k = active.pop(f)
            rc, elapsed = f.result()
            if rc:
                failed.add(k)
                print(f"ERROR {k} returned {rc}, see {logpath(k)}", flush=True)
            else:
                done.add(k)
                if len(done) % 20 == 0 or elapsed > 90 or k == target:
                    print(f"{len(done)}/{len(keys)} {k} {elapsed:.1f}s", flush=True)
if target not in done:
    sys.exit(f"Stopped with {len(done)} modules verified. Failed modules: {sorted(failed)}")
audit()
