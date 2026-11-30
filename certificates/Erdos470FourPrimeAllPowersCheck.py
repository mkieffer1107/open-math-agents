"""Test the four affine excess patterns with every exponent unrestricted."""

from collections import Counter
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


def prime(n):
    return bool(fmpz(n).is_prime())


def exact_boxes(bases, initial, free, target, counts, found):
    pending = [(initial, free)]
    while pending:
        exponents, mask = pending.pop()
        counts["boxes"] += 1
        powers = [p**a for p, a in zip(bases, exponents)]
        sums = [(p*power - 1) // (p-1) for p, power in zip(bases, powers)]
        excess = s*prod(sums) - 2*m*prod(powers)
        if excess >= 0:
            if excess == target:
                found.append((bases, exponents, excess))
            continue
        index = [i for i in range(4) if mask & (1 << i)]
        if not index:
            continue
        upper_numerator = s*prod(bases[i] if mask & (1 << i) else sums[i] for i in range(4))
        upper_denominator = m*prod(bases[i]-1 if mask & (1 << i) else powers[i] for i in range(4))
        if upper_numerator <= 2*upper_denominator:
            continue
        i = min(index, key=lambda j: powers[j]*bases[j])
        raised = exponents[:i] + (exponents[i]+1,) + exponents[i+1:]
        pending.append((raised, mask))
        pending.append((exponents, mask ^ (1 << i)))


def check_triplet(bases, target, alternate, cutoff, counts, found):
    table = []
    for p in bases:
        table.append([(p**a, (p**(a+1)-1)//(p-1)) for a in range(1, cutoff+1)])
    for exponents in product(range(1, cutoff+1), repeat=3):
        counts["exponent_prefixes"] += 1
        lower = [table[i][a-1] for i, a in enumerate(exponents)]
        min_n = m*prod(power for power, _ in lower)
        min_sigma = s*prod(sigma for _, sigma in lower)
        min_deficiency = 2*min_n - min_sigma
        assert min_deficiency > target
        up_n = m*prod(bases[i]-1 if a == cutoff else lower[i][0] for i, a in enumerate(exponents))
        up_s = s*prod(bases[i] if a == cutoff else lower[i][1] for i, a in enumerate(exponents))
        up_deficiency = 2*up_n - up_s
        assert up_deficiency > 0
        lower_q = max(bases[-1]+1, (min_sigma-target+min_deficiency-1)//min_deficiency)
        upper_q = (2*up_n-1)//up_deficiency
        if lower_q > upper_q:
            continue
        assert upper_q - lower_q <= 2
        for q in range(lower_q, upper_q+1):
            if q <= target and q != alternate:
                continue
            counts["integer_closings"] += 1
            if not prime(q):
                continue
            counts["prime_closings"] += 1
            mask = (1 << 3) | sum(1 << i for i, a in enumerate(exponents) if a == cutoff)
            exact_boxes(bases+(q,), exponents+(1,), mask, target, counts, found)


def search(shard, shards, cutoff):
    cap = (8*m-1)//6
    sieve = helper["small_primes"](isqrt(cap+10))
    filters = [(p, pow(12,-1,p)) for p in sieve if p >= 5]
    totals = []
    for a, b, j, residue in helper["offsets"](m, s):
        first = m+1 + (residue-m-1)%12
        length = (cap-first)//12 + 1
        start, finish = length*shard//shards, length*(shard+1)//shards
        origin = first+12*start
        n = finish-start
        flags = bytearray(b"\1")*n
        for p, inv in filters:
            for shift in (0,a,b):
                index = (-(origin+shift)*inv)%p
                if index < n:
                    flags[index::p] = b"\0"*((n-1-index)//p+1)
        counts = Counter()
        found = []
        for i, allowed in enumerate(flags):
            if not allowed:
                continue
            u = origin+12*i
            target = u+m+j
            if not s < target < 2*u:
                continue
            counts["prime_triplets"] += 1
            alternate = u+10 if (a,b) == (4,6) else 0
            check_triplet((u,u+a,u+b), target, alternate, cutoff, counts, found)
        totals.append({"pattern": [a,b,j,residue], "interval": [start,finish],
                       "counts": counts, "witnesses": found})
    return {"shard": shard, "shards": shards, "cutoff": cutoff, "shapes": totals}


if __name__ == "__main__":
    print(json.dumps(search(*map(int, argv[1:])), sort_keys=True))
