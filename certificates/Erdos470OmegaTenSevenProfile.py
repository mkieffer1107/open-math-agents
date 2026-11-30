"""Measure the final-prime frontier for Ω=10 on seven odd prime bases."""
from itertools import combinations
from pathlib import Path
import json
import sys

from Erdos470MultiplicityCheck import PatternRun


def cases():
    for cuts in combinations(range(1,10),6):
        edges = (0,*cuts,10)
        yield tuple(b-a for a,b in zip(edges,edges[1:]))


class Frontier(PatternRun):
    def __init__(self,band315,bands=None):
        super().__init__('profile',prefix=(3,))
        self.band315 = band315
        self.bands = bands
        self.pair_cores = self.ordinary_cores = self.positions = 0
        self.max_pair_span = 0
        self.largest_pair = None
        self.largest = []

    def visit_pattern(self,primes,m,s,divisors,exponents):
        if self.bands and self.bands(primes):
            return
        if (self.band315 and len(primes)==4 and primes[:3]==[(3,2),(5,1),(7,1)]
                and primes[-1][0] <= 304):
            return
        if len(exponents) != 2:
            super().visit_pattern(primes,m,s,divisors,exponents)
            return
        d = 2*m-s
        low = max(primes[-1][0]+2,s//d+1)|1
        high = (4*m-1)//d
        if low > high:
            return
        span = (high-low)//2+1
        if exponents == (1,1):
            self.pair_cores += 1
            if span > self.max_pair_span:
                self.max_pair_span = span
                self.largest_pair = (primes,m,d,(low,high))
        else:
            self.ordinary_cores += 1
            self.positions += span
            record = (span,primes,m,d,(low,high))
            if len(self.largest) < 8 or span > self.largest[-1][0]:
                self.largest = sorted([*self.largest,record],reverse=True)[:8]


if __name__ == '__main__':
    band315 = '--band315' in sys.argv
    bands = None
    if '--bands' in sys.argv:
        from Erdos470OmegaTenSevenCheck import band_proves_completion as bands
    work = tuple(cases())
    assert len(work) == 84
    rows = []
    for index, exponents in enumerate(work):
        run = Frontier(band315,bands)
        # The profile does not enter any routine that uses the divisor list.
        run.visit_pattern([],1,1,[],exponents)
        rows.append(dict(case=index,exponents=exponents,pair_cores=run.pair_cores,
                         ordinary_cores=run.ordinary_cores,positions=run.positions,
                         max_pair_span=run.max_pair_span,largest=run.largest,
                         largest_pair=run.largest_pair))
    target = 'profile-bands.json' if bands else 'profile-band315.json' if band315 else 'profile.json'
    Path(target).write_text(json.dumps(rows,indent=1)+'\n')
    heavy = sorted(rows,key=lambda r:r['positions'],reverse=True)[:8]
    pair = sorted(rows,key=lambda r:r['pair_cores'],reverse=True)[:5]
    print(json.dumps(dict(patterns=len(rows),pair_cores=sum(r['pair_cores'] for r in rows),
                          ordinary_positions=sum(r['positions'] for r in rows),
                          heavy=[(r['case'],r['exponents'],r['positions'],r['largest'][:1])
                                 for r in heavy],
                          pair=[(r['case'],r['exponents'],r['pair_cores'],r['max_pair_span'],r['largest_pair'])
                                for r in pair])))
