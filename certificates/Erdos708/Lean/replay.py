"""Recheck the covering lemmas and the explicit 43-input lower bound."""

import argparse
import os
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path, help='a project with the pinned Lean and Mathlib installation')
    project = parser.parse_args().project.resolve()
    root = Path(__file__).resolve().parent

    def lake_value(*args):
        return subprocess.check_output(['lake', 'env', *args], cwd=project, text=True).strip()

    binary = lake_value('which', 'lean')
    paths = [str((project / p).resolve()) for p in lake_value('printenv', 'LEAN_PATH').split(os.pathsep) if p]
    env = {**os.environ, 'LEAN_PATH': os.pathsep.join([str(root), *paths])}
    targets = {'PrimeSiteCover': ['cover_of_credits'], 'ForestCredits': ['forest_savings'],
               'CoverAssembly': ['consecutive_supply', 'cover_from_forest', 'cover_interval'],
               'Boundary': ['at_least_71']}
    for name, theorems in targets.items():
        cmd = [binary, '-j2', '-o', f'{name}.olean', f'{name}.lean']
        run = subprocess.run(cmd, cwd=root, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(run.stdout, end='', flush=True)
        run.check_returncode()
        for theorem in theorems:
            result = re.search(r"'OMA\.Semiprime(?:Cover|Boundary)\." + theorem + r"' depends on axioms: \[([^\]]*)\]", run.stdout)
            if not result or set(x.strip() for x in result.group(1).split(',')) != {'propext', 'Classical.choice', 'Quot.sound'}:
                raise SystemExit(f'Missing or unexpected axiom report for {theorem}')


if __name__ == '__main__':
    main()
