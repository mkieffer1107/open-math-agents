"""Certify the absence of odd squarefree weird numbers with a bounded number of primes.

Run python3 Erdos470SquarefreeCheck.py r for each r from 3 through 8. The
program accepts python-flint or SymPy to generate candidate factorizations.
Each factorization is verified by exact multiplication and recursive Lucas
primality certificates. The finite search tests a superset of the primes.

For a deficient core m put s=sigma(m), d=2m-s. If q is a new prime,
the excess of mq is s-dq. It is a sum of proper divisors whenever
q(d+y)=z with y,z subset sums of divisors of m: take the complement
of z among those divisors and add q times the subset for y.
"""
import argparse
from functools import lru_cache
from math import gcd
import json
from collections import Counter
from pathlib import Path
from time import monotonic
from math import isqrt, prod
try:
    from flint import fmpz
    def factor_candidates(n):
        return [(int(p),int(e)) for p,e in fmpz(n).factor()]
except ImportError:
    from sympy import factorint
    def factor_candidates(n):
        return [(int(p),int(e)) for p,e in factorint(n).items()]


def merge(intervals):
    ans = []
    for lo, hi in sorted(intervals):
        if ans and lo <= ans[-1][1] + 1:
            if hi > ans[-1][1]:
                ans[-1] = (ans[-1][0], hi)
        else:
            ans.append((lo, hi))
    return ans


def subtract(base, cuts):
    cuts = merge(cuts)
    ans = []
    j = 0
    for a, b in base:
        while j < len(cuts) and cuts[j][1] < a:
            j += 1
        i = j
        while i < len(cuts) and cuts[i][0] <= b:
            lo, hi = cuts[i]
            if a < lo:
                ans.append((a, lo - 1))
            a = max(a, hi + 1)
            i += 1
        if a <= b:
            ans.append((a, b))
    return ans


def subset_intervals(divisors):
    reached = [(0, 0)]
    for x in sorted(divisors):
        proposal = merge(reached + [(lo+x, hi+x) for lo, hi in reached])
        if len(proposal) <= 3000:
            reached = proposal
    return reached


@lru_cache(maxsize=131072)
def possible_prime(q):
    """One-sided filter. Every genuine prime passes, even if composites also pass."""
    if q<2: return False
    for small in (2,3,5,7,11,13,17,19,23,29,31,37):
        if q%small==0: return q==small
    return all(pow(a,q-1,q)==1 for a in (2,3,5,7))


@lru_cache(maxsize=131072)
def lucas_prime(q):
    """Verify Lucas certificates. Candidate factors are untrusted."""
    if q<2: return False
    if q<=1000: return all(q%d for d in range(2,isqrt(q)+1))
    if not possible_prime(q): return False
    factors=verified_factor(q-1)
    for p,_ in factors:
        for a in range(2,q):
            if pow(a,q-1,q)==1 and gcd(pow(a,(q-1)//p,q)-1,q)==1:
                break
        else: return False
    return True


@lru_cache(maxsize=16384)
def verified_factor(value):
    factors=tuple(factor_candidates(value))
    assert value>0 and prod(p**e for p,e in factors)==value
    assert all(p>=2 and e>=1 and lucas_prime(p) for p,e in factors)
    assert len({p for p,_ in factors})==len(factors)
    return factors


def affine_coverage(rows, m, t, b, low, high):
    """Certify bands of p by a chain of affine intervals at both endpoints."""
    if low>high: return []
    spans=[((u,off+b),(v,off+t-b)) for u,v in rows for off in (0,m)]
    # Starts are compared with ends + 1, and ends with other ends. Between
    # adjacent affine crossings all these comparisons have the same signs.
    lines=[line for l,r in spans for line in (l,r,(r[0],r[1]+1))]
    cuts={low,high+1}
    for i,(a,c) in enumerate(lines):
        for f,g in lines[:i]:
            if a==f: continue
            k=(g-c)//(a-f)
            for u in (k,k+1):
                if low<u<=high: cuts.add(u)
    cuts=sorted(cuts)
    answer=[]
    def at(line,x): return line[0]*x+line[1]
    for l,r0 in zip(cuts,cuts[1:]):
        r=r0-1
        mid=(l+r)//2
        current=(0,b-1)
        goal=(t,m+t-b)
        pending=spans.copy()
        while at(current,l)<at(goal,l) or at(current,r)<at(goal,r):
            possibilities=[(at(v,mid),i,v) for i,(u,v) in enumerate(pending)
                           if at(u,l)<=at(current,l)+1 and at(u,r)<=at(current,r)+1
                           and at(v,l)>=at(current,l) and at(v,r)>=at(current,r)]
            if not possibilities: break
            _,i,current=max(possibilities)
            pending.pop(i)
        else: answer.append((l,r))
    return merge(answer)


class Run:
    def __init__(self, tag):
        self.tag = tag
        self.checkpoint = False
        self.stats = Counter()
        self.maxima = {}
        self.leftovers = []
        self.start = monotonic()

    def record(self):
        if not self.checkpoint: return
        data = dict(tag=self.tag, elapsed=round(monotonic()-self.start, 3),
                    counts=dict(self.stats), maxima=self.maxima, unknown=self.leftovers[:80])
        Path(self.tag+'.part').write_text(json.dumps(data, indent=1)+'\n')
        Path(self.tag+'.part').replace(self.tag+'.json')

    def maximum(self, name, val, core):
        if val > self.maxima.get(name, [0])[0]:
            self.maxima[name] = (val, core)

    def last(self, primes, m, s, divisors):
        d = 2*m-s
        lower = primes[-1][0]+1
        upper = (s-1)//d
        if lower > upper:
            return
        self.stats['cores'] += 1
        self.stats['integer_candidates'] += upper-lower+1
        self.maximum('largest_possible_n', m*upper, primes)
        self.maximum('largest_possible_q', upper, primes)
        sums = subset_intervals(divisors)
        self.maximum('intervals',len(sums),primes)
        holes = [(lower,upper)]
        def use(y):
            nonlocal holes
            den = d+y
            cuts = [((a+den-1)//den,b//den) for a,b in sums if (a+den-1)//den <= b//den]
            holes = subtract(holes, cuts)
        use(0)
        if holes:
            self.stats['cores_needing_y'] += 1
        # These few small row indices suffice in nearly all cores. Their
        # interval membership is derived only from exact subset sums.
        for a,b in sums:
            if not holes or a>160: break
            for y in range(max(1,a),min(b,160)+1):
                use(y)
                if not holes: break
        self.stats['unchecked_integer_positions'] += sum(b-a+1 for a,b in holes)
        # Use each remaining prior interval, this time with q fixed. Solve
        # for whole intervals of y by intersecting the two lists.
        for lo,hi in holes:
            if hi-lo>80000:
                self.leftovers.append((primes,(lo,hi),'unswept interval'))
                self.stats['unswept_intervals']+=1
                continue
            for q in range(lo|1,hi+1,2):
                if not possible_prime(q): continue
                j = 0
                certified = False
                for a,b in sums:
                    yl = (a+q-1)//q-d
                    yr = b//q-d
                    if yl>yr: continue
                    while j<len(sums) and sums[j][1]<yl: j+=1
                    if j==len(sums): break
                    if sums[j][0]<=yr:
                        certified = True
                        break
                if certified: self.stats['fixed_q_certificates']+=1
                else:
                    self.stats['uncertified_prime_positions']+=1
                    self.leftovers.append((primes,q,'unresolved'))
        if self.stats['cores'] % 2000==0: self.record()

    def pair(self, primes, m, s, divisors):
        d = 2*m-s
        lo = max(primes[-1][0]+1, s//d+1)
        hi = (s+isqrt(s*(s+d)-1))//d
        if lo>hi: return
        self.stats['pair_cores'] += 1
        self.maximum('largest_two_prime_search',hi-lo+1,primes)
        covered=[]
        if hi-lo>100:
            proper = [u for u in divisors if u!=m]
            sums = subset_intervals(proper)
            t=s-m
            assert sums[0][0]==0 and sums[-1][1]==t
            gap = max([1]+[nxt[0]-prev[1] for prev,nxt in zip(sums,sums[1:])])
            b0 = min((max(l,t-h) for l,h in sums if 2*l<=t<=2*h),default=t)
            if b0<=100000 and 4*d<=m:
                a=max(lo,b0,(s+2*(b0+1)+d-1)//d,(10*b0+4+m-1)//m,
                      (m+2*b0-1+t-1)//t-1)
                z=min(hi,t-2*b0+1)
                simple=min(z,(t-2*b0+1)//gap)
                if a<=simple: covered.append((a,simple))
                if max(a,simple+1)<=z:
                    covered+=affine_coverage(sums,m,t,b0,max(a,simple+1),z)
                if covered:
                    self.stats['two_prime_covered_positions']+=sum(v-u+1 for u,v in covered)
                    self.maximum('largest_band_B',b0,primes)
                    self.maximum('largest_band_gap',gap,primes)
                    bits=1
                    mask=(1<<b0)-1
                    for f in divisors:
                        if f<b0: bits=(bits | (bits<<f)) & mask
                    # The excess is divisible by gcd(s, m) and is 2 mod 4.
                    # Both factors of the two-prime identity contain this
                    # odd gcd, so factor the smaller normalized integer.
                    g = gcd(s,m)
                    reduced_s, reduced_d = s//g, d//g
                    self.stats['excess_residue_positions'] += (b0+1)//4
                    for excess in range(2*g,b0,4*g):
                        if (bits>>excess)&1: continue
                        value = reduced_s*(reduced_s+reduced_d)-reduced_d*(excess//g)
                        self.stats['excess_factorizations']+=1
                        fs=verified_factor(value)
                        choices=[1]
                        for prime,e in fs:
                            choices=[u*prime**i for u in choices for i in range(e+1)]
                        for f in choices:
                            if (f*f >= value or (f+reduced_s)%reduced_d
                                    or (value//f+reduced_s)%reduced_d):
                                continue
                            p = (f+reduced_s)//reduced_d
                            q = (value//f+reduced_s)//reduced_d
                            if any(l<=p<=h for l,h in covered) and possible_prime(p) and possible_prime(q):
                                self.stats['weird_witnesses']+=1
                                self.leftovers.append((primes,p,q,excess,'odd weird'))
        for x,y in subtract([(lo,hi)],covered):
            if x>y: continue
            self.stats['two_prime_separate_positions']+=y-x+1
            self.maximum('largest_fallback_span',y-x+1,primes)
            for p in range(x|1,y+1,2):
                if possible_prime(p):
                    self.last(primes+[(p,1)],m*p,s*(1+p),divisors+[v*p for v in divisors])
        if self.stats['pair_cores']%100==0: self.record()

    def visit(self, primes, m, s, divisors, exponents):
        if primes and len(exponents)==2 and self.tag.startswith('twosq'):
            self.pair(primes,m,s,divisors)
            return
        if len(exponents)==1:
            assert exponents[0]==1 and primes
            self.last(primes,m,s,divisors)
            return
        mult=len(exponents)
        p=(primes[-1][0]+2) if primes else 3
        e=exponents[0]
        while s*p**mult > 2*m*(p-1)**mult:
            if possible_prime(p):
                pe=p**e
                ns=s*((p*pe-1)//(p-1))
                nm=m*pe
                if ns<2*nm:
                    ds=[v*p**j for v in divisors for j in range(e+1)]
                    self.visit(primes+[(p,e)],nm,ns,ds,exponents[1:])
            p+=2


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('factors',type=int,choices=range(3,9))
    parser.add_argument('--direct',action='store_true',help='Scan penultimate primes individually')
    parser.add_argument('--checkpoint',action='store_true',help='Write progress to a JSON file')
    args=parser.parse_args()
    tag=('sq' if args.direct else 'twosq')+str(args.factors)
    run=Run(tag)
    run.checkpoint=args.checkpoint
    run.visit([],1,1,[1],[1]*args.factors)
    run.record()
    print(json.dumps(dict(factors=args.factors,counts=run.stats,maxima=run.maxima,
                          unresolved=run.leftovers,elapsed=round(monotonic()-run.start,3))))
    if run.leftovers: raise SystemExit(1)


if __name__=='__main__':
    main()
