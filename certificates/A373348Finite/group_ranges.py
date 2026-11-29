"""Create a single Lean theorem joining the checked ranges."""
from pathlib import Path
import argparse
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('output',type=Path)
parser.add_argument('bounds',type=int,nargs='+',help='First lower bound and all upper bounds')
args=parser.parse_args()
lo=args.bounds[0]
ranges=[]
for hi in args.bounds[1:]:
    if hi<lo:raise ValueError('overlapping bounds')
    ranges.append((lo,hi));lo=hi+1
out=[f'import A373348_{lo}_{hi}' for lo,hi in ranges]
out.extend(['','namespace SemiprimeBounds',
    f'theorem excluded_range_{ranges[0][0]}_{ranges[-1][1]} {{p q : ℕ}}',
    f'    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hl : {ranges[0][0]} ≤ p) (hu : p ≤ {ranges[-1][1]}) :',
    '    ¬ Window p q := by'])
for lo,hi in ranges[:-1]:
    out += [f'  by_cases h{hi} : p ≤ {hi}',
            f'  · exact excluded_{lo}_to_{hi} hp hq hpq (by omega) h{hi}']
lo,hi=ranges[-1]
out += [f'  exact excluded_{lo}_to_{hi} hp hq hpq (by omega) hu',
        f'#print axioms excluded_range_{ranges[0][0]}_{hi}','end SemiprimeBounds']
args.output.write_text('\n'.join(out)+'\n')
