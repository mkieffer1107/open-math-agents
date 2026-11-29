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
        p = max(primes[-1][0]+2 if primes else 3, s//(2*m-s)+1) | 1
        e = exponents[0]
        while s*p**k > 2*m*(p-1)**k:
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
    args = parser.parse_args()
    es = tuple(args.exponents)
    if len(es) < 2 or min(es) < 1:
        parser.error('Supply at least two positive exponents')
    run = PatternRun('pattern')
    run.visit_pattern([], 1, 1, [1], es)
    print(json.dumps(dict(exponents=es, counts=dict(run.stats),
                          unresolved=run.leftovers)))
    if run.leftovers:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
