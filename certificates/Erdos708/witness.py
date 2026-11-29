"""Construct and verify a concrete sharp semiprime interval-product instance."""
import argparse
from collections import Counter
from itertools import combinations_with_replacement, product
import json
from math import isqrt, prod


def primes_up_to(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit-p*p)//p + 1)
    return [p for p in range(2, limit+1) if prime[p]]


def modulus_phases(congruences):
    residue, modulus = 0, 1
    for phase, base in congruences:
        multiple = (phase - residue) * pow(modulus, -1, base) % base
        residue += modulus * multiple
        modulus *= base
    return residue, modulus


def construct(n):
    if n < 43:
        raise ValueError("The exact upper theorem applies from 43 inputs")
    k = 1
    while (2*k+1)**2 < 24*n:
        k += 1
    s = (k+1)//3
    t = k-2*s
    X = 100
    while True:
        primes = primes_up_to(111*X//100)
        P = [p for p in primes if 100*X <= 100*p <= 101*X][:s]
        Q = [q for q in primes if 110*X <= 100*q <= 111*X][:t]
        if len(P)==s and len(Q)==t:
            break
        X *= 2
    # Discard only small-small pairs, preserving all mixed products and all supports.
    mixed = list(product(P,Q))
    pairs = list(combinations_with_replacement(P,2))[:n-len(mixed)] + mixed
    if len(pairs)!=n or n<len(mixed):
        raise ValueError("The requested size did not fit the construction")
    M = max(a*b for a,b in pairs)
    h = (M-1)//2
    phases = [(p*p-p,p**3) for p in P] + [(q*(q-1)//2,q*q) for q in Q]
    u, period = modulus_phases(phases)
    if u <= h:
        u += period
    # These inequalities prove all the lower-bound site restrictions, without
    # iterating through M possibly very large consecutive integers.
    if M!=P[-1]*Q[-1] or M!=2*h+1 or u<=h:
        raise ValueError("Wrong interval or maximum")
    if any(u % m != residue for residue,m in phases):
        raise ValueError("Incorrect CRT center")
    if any(not (p<h and h+p<p*p) for p in P):
        raise ValueError("A small prime square can have another site")
    if any(q*q-q <= 2*h for q in Q):
        raise ValueError("A large prime square can occur in the interval")
    support = P+Q
    if any(a*b<=h for i,a in enumerate(support) for b in support[i+1:]):
        raise ValueError("A mixed product can have another site")
    demand = Counter(p for pair in pairs for p in pair)
    offsets = {0}
    for p in P:
        if demand[p]<3:
            raise ValueError("A small prime lacks three required factors")
        offsets.add(p)
    # Each noncentral nonsquare site can serve just one support prime.
    for p in support:
        needed = demand[p]-1-(2 if p in P else 0)
        for i in range(1,needed+1):
            offset=-i*p
            if offset < -h or offset in offsets:
                raise ValueError("The explicit ordinary multiples did not fit")
            offsets.add(offset)
    A = sorted(a*b for a,b in pairs)
    B = sorted(offsets)
    optimum=2*n-k+1
    if len(set(A))!=n or len(B)!=optimum or prod(u+b for b in B)%prod(A):
        raise ValueError("The proposed upper witness is invalid")
    lower=2*n-(len(support)-1)-len(P)
    if lower!=optimum:
        raise ValueError("The valuation bound disagrees with the cover")
    return dict(size=n, small_primes=P, large_primes=Q, inputs=A,
                maximum=M, center=str(u), selected_offsets=B, optimum=optimum)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int)
    args=parser.parse_args()
    print(json.dumps(construct(args.size), separators=(",",":")))
