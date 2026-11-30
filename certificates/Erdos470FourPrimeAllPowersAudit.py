"""Audit the affine gaps with strided prime ranges and different exponent boxes."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from pathlib import Path
from runpy import run_path
from sys import argv
import json

from flint import fmpz


helper = run_path(str(Path(__file__).resolve().with_name("Erdos470FourPrimeGapAudit.py")))
m = helper["SEED"]
s = 2*m - 6


def band_identities():
    for p in range(2, 9):
        u, v, r, q = p, p+2, p+4, p+6
        h = prod(Fraction(x, x-1) for x in (u,v,r,q)) - 1
        r2 = Fraction(1,u) + Fraction(1,v) + Fraction(r,u*v) + Fraction(r,v*v)
        r3 = prod(Fraction(x+1, x) for x in (u,v,r)) - 1 + Fraction(r, u*v)
        den = prod(x-1 for x in (u,v,r,q))
        assert (r2-h) * den * p*(p+2)**2 == 2*p**5+4*p**4-71*p**3-304*p**2-396*p-180
        assert (r3-h) * den * p*(p+2)*(p+4) == p**5+3*p**4-53*p**3-348*p**2-713*p-465
    delta = Fraction(2*(m-27), m*(m-11)) - Fraction(48, m*(m-10)**3)
    assert delta > 0 and 2/delta < m+19


def refined(bases, start, free, target, counts, witnesses):
    powers = [p**a for p,a in zip(bases,start)]
    sums = [sum(p**i for i in range(a+1)) for p,a in zip(bases,start)]
    exp = list(start)
    num = s*prod(bases[i] if i in free else sums[i] for i in range(4))
    den = m*prod(bases[i]-1 if i in free else powers[i] for i in range(4))

    def walk(n, sigma, high_num, high_den, variable):
        counts["boxes"] += 1
        if high_num <= 2*high_den:
            return
        excess = sigma-2*n
        if excess >= 0:
            if excess == target:
                witnesses.append((bases, tuple(exp), excess))
            return
        i = min(variable, key=lambda j: (exp[j], bases[j]))
        p = bases[i]
        old_power, old_sum = powers[i], sums[i]
        powers[i], sums[i] = old_power*p, old_sum*p+1
        exp[i] += 1
        walk(n*p, sigma*p+sigma//old_sum, high_num, high_den, variable)
        powers[i], sums[i] = old_power, old_sum
        exp[i] -= 1
        walk(n, sigma, high_num//p*old_sum, high_den//(p-1)*old_power, variable-{i})

    walk(m*prod(powers), s*prod(sums), num, den, free)


def closes(bases, target, alternate, counts, witnesses):
    table = [[(p**a, sum(p**i for i in range(a+1))) for a in range(1,6)] for p in bases]
    for start in product(range(1,6), repeat=3):
        counts["exponent_prefixes"] += 1
        rows = [table[i][a-1] for i,a in enumerate(start)]
        least_n = m*prod(power for power,_ in rows)
        least_sigma = s*prod(sigma for _,sigma in rows)
        least_def = 2*least_n - least_sigma
        assert least_def > target
        free = {i for i,a in enumerate(start) if a == 5}
        top_n = m*prod(bases[i]-1 if i in free else rows[i][0] for i in range(3))
        top_s = s*prod(bases[i] if i in free else rows[i][1] for i in range(3))
        top_def = 2*top_n-top_s
        assert top_def > 0
        lo = max(bases[-1]+1, (2*least_n)//least_def-1)
        hi = (2*top_n)//top_def
        assert hi-lo <= 3
        for q in range(lo,hi+1):
            if q <= target and q != alternate:
                continue
            counts["integer_positions"] += 1
            if fmpz(q).is_prime():
                counts["prime_positions"] += 1
                refined(bases+(q,), start+(1,), free|{3}, target, counts, witnesses)


def search(shard, shards):
    assert shards > 0 and shards & (shards-1) == 0 and 0 <= shard < shards
    band_identities()
    cap = (8*m-1)//6
    step = 12*shards
    filters = [(p,pow(step,-1,p)) for p in helper["small_primes"](isqrt(cap+10)) if p >= 5]
    outcome = []
    for a,b,j,residue in helper["offsets"](m,s):
        origin = m+1+(residue-m-1)%12+12*shard
        count = (cap-origin)//step+1
        flags = bytearray(b"\1")*count
        for p, inverse in filters:
            for shift in (0,a,b):
                first = (-(origin+shift)*inverse)%p
                if first < count:
                    flags[first::p] = b"\0"*((count-1-first)//p+1)
        counts = Counter()
        witnesses = []
        for i, flag in enumerate(flags):
            if flag:
                u = origin+step*i
                target = u+m+j
                if s < target < 2*u:
                    counts["prime_triplets"] += 1
                    closes((u,u+a,u+b), target, u+10 if (a,b) == (4,6) else 0, counts, witnesses)
        outcome.append({"pattern": [a,b,j,residue], "origin": origin, "step": step, "count": count,
                        "counts": counts, "witnesses": witnesses})
    return {"shard": shard, "shards": shards, "shapes": outcome}


if __name__ == "__main__":
    print(json.dumps(search(*map(int,argv[1:])), sort_keys=True))
