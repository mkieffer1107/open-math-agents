"""Exclude a primitive odd weird number with a prescribed exponent pattern.

Supply the exponents in order of increasing prime bases, e.g. 1 2 1 1 1 1 1.
The squarefree and six-prime checkers in this directory supply the interval
and subset-sum certificates. The output records any unresolved case.
"""
import argparse
import json

from Erdos470SixPrimeCheck import has_excess
from Erdos470SquarefreeCheck import Run, possible_prime


class PatternRun(Run):
    def __init__(self, tag, least_prime=3, prefix=()):
        super().__init__(tag)
        self.least_prime = least_prime
        self.prefix = prefix

    def visit_pattern(self, primes, m, s, divisors, exponents):
        # Every proper divisor of a minimal odd weird number is deficient.
        assert s < 2*m and exponents
        if primes and exponents == (1, 1):
            self.pair(primes, m, s, divisors)
            return
        if len(exponents) == 1:
            e = exponents[0]
            if e == 1:
                self.last(primes, m, s, divisors)
                return
            # mq must be deficient. Even the limiting Euler factor of q
            # must make m abundant. These inequalities leave at most one q.
            d = 2*m-s
            q = s//d+1
            if q <= primes[-1][0] or q*d >= 2*m or not possible_prime(q):
                return
            qe = q**e
            sig = s*((q*qe-1)//(q-1))
            n = m*qe
            if sig <= 2*n:
                return
            self.stats['repeated_final_abundant'] += 1
            factors = [(p, a, False) for p, a in primes+[(q, e)]]
            if not has_excess(factors, n, sig):
                self.leftovers.append((primes, q, e, 'unresolved'))
            return
        k = len(exponents)
        lower = max(primes[-1][0]+2 if primes else self.least_prime,
                    s//(2*m-s)+1)
        if len(primes) < len(self.prefix):
            p = self.prefix[len(primes)]
            if p < lower:
                return
            upper = p
        else:
            p = lower | 1
            upper = None
        e = exponents[0]
        while (upper is None or p <= upper) and s*p**k > 2*m*(p-1)**k:
            if possible_prime(p):
                pe = p**e
                ns = s*((p*pe-1)//(p-1))
                nm = m*pe
                if ns < 2*nm:
                    ds = [v*p**j for v in divisors for j in range(e+1)]
                    self.visit_pattern(primes+[(p, e)], nm, ns, ds, exponents[1:])
            p += 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('exponents', type=int, nargs='+')
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument('--least-prime', type=int, default=3)
    selection.add_argument('--prefix', type=int, nargs='+', default=())
    args = parser.parse_args()
    es = tuple(args.exponents)
    if len(es) < 2 or min(es) < 1:
        parser.error('Supply at least two positive exponents')
    if args.least_prime < 3:
        parser.error('The lower bound on the least prime must be at least 3')
    if (len(args.prefix) > len(es)-2 or any(p < 3 or p%2 == 0 for p in args.prefix)
            or any(a >= b for a,b in zip(args.prefix,args.prefix[1:]))):
        parser.error('Supply a strictly increasing odd prefix leaving at least two bases')
    run = PatternRun('pattern', args.least_prime, tuple(args.prefix))
    run.visit_pattern([], 1, 1, [1], es)
    print(json.dumps(dict(exponents=es, counts=dict(run.stats),
                          least_prime=args.least_prime, prefix=args.prefix,
                          unresolved=run.leftovers)))
    if run.leftovers:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
