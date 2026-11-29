"""Independently verify the signed factorizations and Catalan divisor ratios.

Run with Python 3.11 or later and python-flint. The optional second argument
sets the number of workers used for rigorous primality tests.
"""
import json
import math
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

from flint import fmpz


def prove_prime(p):
    if not fmpz(p).is_prime():
        raise ValueError(f"Composite factor: {p}")


def digit_sum(n, p):
    total = 0
    while n:
        n, digit = divmod(n,p)
        total += digit
    return total


def check(source, workers):
    data = json.loads(Path(source).read_text())
    primes = list(map(int, data["primes"]))
    if primes != sorted(set(primes)):
        raise ValueError("Incorrect prime index")
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for _ in pool.map(prove_prime, reversed(primes), chunksize=1):
            pass
    print("Primes proved",len(primes),flush=True)
    ratios = {}
    for k, factors, num, den in data["records"]:
        n = 2**k-1
        positive = 2*n+1
        negative = n+2
        g = math.gcd(positive,negative)
        positive //= g
        negative //= g
        ratio = Fraction(2)
        if len({i for i,_ in factors}) != len(factors):
            raise ValueError("Repeated primes")
        for i,e in factors:
            p=primes[i]
            if e>0:
                positive,r=divmod(positive,p**e)
            elif e<0:
                negative,r=divmod(negative,p**(-e))
            else:
                raise ValueError("Zero exponent")
            if r:
                raise ValueError("Invalid prime power")
            difference=2*digit_sum(n,p)-digit_sum(2*n,p)
            old,remainder=divmod(difference,p-1)
            if remainder or old+e<0:
                raise ValueError("Invalid binomial valuation")
            ratio *= Fraction(old+e+1,old+1)
        if positive != 1 or negative != 1 or ratio!=Fraction(num,den):
            raise ValueError(f"Invalid ratio for k={k}")
        ratios[k]=ratio
    if list(ratios)!=list(range(1,data["last_exponent"]+1)):
        raise ValueError("Missing exponents")
    terms=[k for k,value in ratios.items() if value<1]
    equal=[k for k,value in ratios.items() if value==1]
    print("All ratios verified through",data["last_exponent"])
    print("A355041 terms",terms)
    print("Equalities",equal)
    print("Closest to equality",min(ratios.items(),key=lambda kv:abs(kv[1]-1)))
    prime_ratios=[(k,v) for k,v in ratios.items() if fmpz(k).is_prime()]
    print("Smallest ratio at prime index",min(prime_ratios,key=lambda kv:kv[1]))


if __name__=="__main__":
    check(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 1)
