"""Assemble the hash-checked Lean sources from immutable Git revisions."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
catalog = json.loads((here / "modules.json").read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean-proofs", required=True, type=Path)
parser.add_argument("--formal-pantheon", required=True, type=Path)
parser.add_argument("--output", required=True, type=Path)
args = parser.parse_args()
src = args.output.resolve() / "src"
src.mkdir(parents=True, exist_ok=True)

def git_blob(repo, commit, name):
    return subprocess.check_output(["git", "-C", repo, "show", f"{commit}:{name}"])

def file_for(module):
    return Path(*module.split(".")).with_suffix(".lean")

def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)

def check(data, digest, name):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Source hash mismatch for {name}")

def patch(root, contents):
    subprocess.run(["patch", "-p1", "-s", "-f"], cwd=root, input=contents, check=True)

with tempfile.TemporaryDirectory() as stage_name:
    stage = Path(stage_name)
    for name in catalog["patch_order"][:-1]:
        contents = git_blob(args.lean_proofs, catalog["plby"], "src/latest/patches/" + name)
        for raw in re.findall(rb"^--- a/([^\t\r\n]+)", contents, re.M):
            rel = raw.decode()
            if not (stage / rel).exists():
                write(stage / rel, git_blob(args.formal_pantheon, catalog["formalpantheon"], rel))
        patch(stage, contents)

    for module, record in catalog["modules"].items():
        rel = file_for(module)
        if module.startswith("BoundedGaps."):
            origin = "BoundedGaps/" + rel.as_posix()
            data = git_blob(args.formal_pantheon, catalog["formalpantheon"], origin)
            check(data, record["raw_sha256"], module)
            if (stage / origin).exists():
                data = (stage / origin).read_bytes()
        elif module in {"A244349Linked", "A244349PracticalGaps"}:
            data = (here.parent / rel).read_bytes()
            check(data, record["raw_sha256"], module)
        elif module == "OMAStatements.S_oeis_a244349":
            data = (here.parents[1] / "statements" / "oeis-a244349.lean").read_bytes()
            check(data, record["raw_sha256"], module)
        else:
            data = git_blob(args.lean_proofs, catalog["plby"], "src/latest/" + rel.as_posix())
            check(data, record["raw_sha256"], module)
        write(src / rel, data)
    patch(src, (here / catalog["patch_order"][-1]).read_bytes())

for module, record in catalog["modules"].items():
    check((src / file_for(module)).read_bytes(), record["build_sha256"], module)
print(f"Prepared {len(catalog['modules'])} verified source files.")
