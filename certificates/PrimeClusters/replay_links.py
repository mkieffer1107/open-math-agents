"""Check the prime-mesh and normalized-prime-ratio conclusions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", type=Path, required=True, help="Verified prime-cluster build")
parser.add_argument("--project", type=Path, required=True, help="Open Math Agents Git checkout")
parser.add_argument("--empty-interval-proof", type=Path, required=True, help="Proof from PR 94193")
args = parser.parse_args()
root = args.output.resolve()
report = json.loads((root / "verified.json").read_text())
if report["theorem"] != "A244349.full" or report["module_count"] != 653:
    raise ValueError("Expected the full prime-cluster verification report")
if subprocess.check_output(["lean", "--version"], text=True).strip() != report["lean"]:
    raise ValueError("Lean version differs from the analytic proof replay")

project_commit = "5a59658a7abc572b0428fbaf93fd6eca82cf8013"
source = root / "link-sources"
compiled = root / "link-olean"
source.mkdir(exist_ok=True)
compiled.mkdir(exist_ok=True)
environment = os.environ.copy()
environment["LEAN_PATH"] = os.pathsep.join([str(compiled), str(root / "olean"), environment["LEAN_PATH"]])

def project_file(path):
    return subprocess.check_output(["git", "-C", args.project, "show", project_commit + ":" + path])

def verify_module(name, data, expected=()):
    path = Path(*name.split("."))
    src = (source / path).with_suffix(".lean")
    out = (compiled / path).with_suffix(".olean")
    src.parent.mkdir(parents=True, exist_ok=True)
    out.parent.mkdir(parents=True, exist_ok=True)
    src.write_bytes(data)
    result = subprocess.run(["lean", "-R", source, "-o", out, src], env=environment,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for theorem in expected:
        match = re.search(r"'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]+)\]",
                          result.stdout)
        if not match or set(re.findall(r"[^,\s]+", match.group(1))) != {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("Axiom audit failed for " + theorem)

verify_module("OMAReductions.R_Erdos968_erdos_968_variants_infinite_decreasingTriples_R1",
              project_file("reductions/Erdos968.erdos_968.variants.infinite_decreasingTriples.R1.lean"))
verify_module("Erdos968Density", project_file("proofs/Erdos968.erdos_968.variants.infinite_decreasingTriples.R1.H2.lean"))
for name in ("Erdos968Cluster", "Erdos968Runs"):
    verify_module(name, (here.parent / (name + ".lean")).read_bytes())
verify_module("Erdos968Linked", (here.parent / "Erdos968Linked.lean").read_bytes(),
              ["PrimeRatioTriples." + t for t in ("bounded_intervals", "decreasing_triples", "arbitrary_decreasing_runs")])
verify_module("OMAStatements.S_oeis_a217864", project_file("statements/oeis-a217864.lean"))
verify_module("OMAReductions.R_oeis_a217864_R1", project_file("reductions/oeis-a217864.R1.lean"))
verify_module("BoundedPrimeClusters", (here.parent / "BoundedPrimeClusters.lean").read_bytes())
empty = args.empty_interval_proof.read_bytes()
if hashlib.sha256(empty).hexdigest() != "6fb2ec481294cfeb3d67a81ddddbe3dff92bce533f9e4935abcbfe17294cd3f4":
    raise ValueError("Expected the empty-interval proof from the cited revision of PR 94193")
verify_module("MeshGaps", empty)
verify_module("A217864Linked", (here.parent / "A217864Linked.lean").read_bytes(),
              ["PrimeMesh.clustered_intervals", "PrimeMesh.unbounded_and_infinitely_often_zero"])
