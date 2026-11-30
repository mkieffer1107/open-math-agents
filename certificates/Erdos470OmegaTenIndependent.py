"""Audit prime-prefix cases with exact Euler factors and alternate sum intervals."""
from collections import Counter
from functools import lru_cache
from heapq import merge
from math import prod
from pathlib import Path
import json
import sys

from flint import fmpz
import Erdos470SquarefreeCheck as bands
from Erdos470OmegaNineCheck import cases
from Erdos470SixPrimeCheck import has_excess


@lru_cache(maxsize=131072)
def proved_prime(n):
    return n > 1 and bool(fmpz(n).is_prime())


def half_open_subset_sums(divisors):
    reached = [(0,1)]
    for divisor in sorted(divisors):
        joined = []
        shifted = ((a+divisor,b+divisor) for a,b in reached)
        for a,b in merge(reached,shifted):
            if joined and a <= joined[-1][1]:
                joined[-1] = (joined[-1][0],max(b,joined[-1][1]))
            else:
                joined.append((a,b))
        if len(joined) <= 5000:
            reached = joined
    return [(a,b-1) for a,b in reached]


bands.possible_prime = proved_prime
bands.subset_intervals = half_open_subset_sums
seven_bands = None


def divisor_sum(p,e):
    return sum(p**j for j in range(e+1))


def possible_extension(m,s,exponents,p):
    # The distinct remaining primes are at least p,p+2,..., in that order.
    odds = range(p,p+2*len(exponents),2)
    return s*prod(divisor_sum(q,e) for q,e in zip(odds,exponents)) > 2*m*prod(
        q**e for q,e in zip(odds,exponents))


class Independent(bands.Run):
    def walk(self, entries, m, s, divisors, exponents):
        assert s < 2*m
        if seven_bands and seven_bands.band_proves_completion(entries):
            self.stats['band_prefixes'] += 1
            return
        if (seven_bands and len(exponents)==2
                and seven_bands.band_proves_final_pair(m,s,divisors,entries[-1][0])):
            self.stats['final_pair_bands'] += 1
            return
        if exponents == (1,1) and entries:
            self.pair(entries,m,s,divisors)
            return
        previous = entries[-1][0] if entries else 1
        if len(exponents) == 1:
            (e,) = exponents
            if e == 1:
                self.last(entries,m,s,divisors)
                return
            d = 2*m-s
            p = s//d + 1
            if p <= previous or not proved_prime(p):
                return
            power = p**e
            sigma = s*divisor_sum(p,e)
            if sigma <= 2*m*power:
                return
            self.stats['repeated_final_abundant'] += 1
            factors = [(q,a,False) for q,a in entries+[(p,e)]]
            if not has_excess(factors,m*power,sigma):
                self.leftovers.append((entries,p,e))
            return

        e = exponents[0]
        p = max(previous+2,(s//(2*m-s)+1)|1)
        while possible_extension(m,s,exponents,p):
            if proved_prime(p):
                power = p**e
                sigma = s*divisor_sum(p,e)
                if sigma < 2*m*power:
                    ds = [d*p**j for j in range(e+1) for d in divisors]
                    self.walk(entries+[(p,e)],m*power,sigma,ds,exponents[1:])
            p += 2


def check(index,exponents,prefix):
    n,s = 1,1
    entries,divisors = [],[1]
    run = Independent(f'audit-{index}')
    for p,e in zip(prefix,exponents):
        assert proved_prime(p)
        n *= p**e
        s *= divisor_sum(p,e)
        if s >= 2*n:
            break
        entries.append((p,e))
        divisors = [d*p**j for j in range(e+1) for d in divisors]
    else:
        run.walk(entries,n,s,divisors,exponents[len(prefix):])
    data = dict(case=index,exponents=exponents,prefix=prefix,
                counts=dict(run.stats),unresolved=run.leftovers)
    target = Path(f'independent-{index}.json')
    pending = target.with_suffix('.part')
    pending.write_text(json.dumps(data)+'\n')
    assert not run.leftovers, data
    pending.replace(target)


if sys.argv[-1] == 'omega10-seven':
    import Erdos470OmegaTenSevenCheck as seven_bands

    seven_bands.subset_intervals = half_open_subset_sums
    seven_bands.check_band_seeds()
    work = tuple(seven_bands.cases())
    ordered = json.loads(Path('profile-bands.json').read_text())
    ordered.sort(key=lambda r: r['positions']+100*r['pair_cores'],reverse=True)
    for row in ordered[int(sys.argv[1])::24]:
        index = row['case']
        check(index,work[index],(3,))
elif sys.argv[-1] == 'omega10-small-support':
    from Erdos470OmegaTenSmallSupportCheck import cases as small_support_cases

    for index, exponents in enumerate(small_support_cases()):
        check(index,exponents,(3,))
elif sys.argv[-1] == 'omega10':
    from Erdos470OmegaTenCheck import cases as ten_cases

    without_five = (7,11,13,17,19,23,29,31,37,41)
    assert prod(without_five) < 2*prod(p-1 for p in without_five)
    work = tuple(ten_cases())
    for index in range(int(sys.argv[1]),len(work),23):
        check(index,work[index],(5,))
else:
    work = tuple(cases())
    for index in range(244+int(sys.argv[1]),len(work),32):
        check(index,*work[index])
