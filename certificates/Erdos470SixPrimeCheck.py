"""Replay an unbounded-exponent exclusion for odd weird numbers with six prime bases.

Usage: python3 Erdos470SixPrimeCheck.py 11
Use 5 or 7 for the other possible second-smallest prime. An optional third
prime restricts the check to that branch. An unresolved leaf is an error.
Only Python's standard library is required. Candidate-base tests deliberately
accept a superset of the primes; no uncertain primality assumption is needed
for a completed negative result.
"""
from collections import Counter
from functools import cache
from math import prod
import argparse
import json


@cache
def candidate_base(n):
    if n<2:
        return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:
            return n==p
    # Fermat's theorem ensures that no prime is removed by any of these tests.
    return all(pow(b,n-1,n)==1 for b in (2,3,5,7))


def join(intervals):
    union=[]
    for lo,hi in sorted(intervals,key=lambda ij:(ij[0],ij[1])):
        if lo>hi: continue
        if not union or union[-1][1]+1<lo:
            union.append([lo,hi])
        else:
            union[-1][1]=max(union[-1][1],hi)
    return union


def rest(lo,hi,covered):
    result=[]
    for a,b in join(covered):
        if b<lo: continue
        if a>hi: break
        if lo<a: result.append((lo,min(hi,a-1)))
        lo=max(lo,b+1)
    if lo<=hi: result.append((lo,hi))
    return result


def materialize(entries):
    ds=[1]
    for p,e,_ in entries:
        ds=[d*p**j for d in ds for j in range(e+1)]
    return ds


def represented_intervals(ds, ceiling):
    """Underapproximate the subset sums by closed integer intervals."""
    parts=[[0,0]]
    for v in sorted(ds):
        following=join(parts+[(lo+v,min(ceiling,hi+v)) for lo,hi in parts if lo+v<=ceiling])
        if len(following)<=4000:
            parts=following
    return parts


def has_excess(entries,n,s):
    E=s-2*n
    if E==0: return True
    assert 0<E<n
    ds=sorted(d for d in materialize(entries) if d<=E)
    rem=E
    for d in reversed(ds):
        if d<=rem:
            rem-=d
    if rem==0: return True
    if E<200000:
        mask=(1<<(E+1))-1
        seen=1
        for d in ds:
            seen=(seen | seen<<d)&mask
        return bool((seen>>E)&1)
    return any(lo<=E<=hi for lo,hi in represented_intervals(ds,E))


class Exclusion:
    def __init__(self,third,support=6):
        self.third=third
        self.support=support
        self.counts=Counter()
        self.largest=0
        self.unresolved=[]

    def visit(self,entries):
        self.counts['boxes']+=1
        prime_powers=[p**e for p,e,_ in entries]
        sigma=[(p*pe-1)//(p-1) for (p,_,_),pe in zip(entries,prime_powers)]
        n=prod(prime_powers)
        s=prod(sigma)
        if s>=2*n:
            if has_excess(entries,n,s):
                self.counts['pseudoperfect_minima']+=1
                self.largest=max(self.largest,n)
            else:
                self.unresolved.append(dict(entries=entries,n=n,excess=s-2*n))
            return
        num=prod(p if variable else z for (p,_,variable),z in zip(entries,sigma))
        den=prod(p-1 if variable else pe for (p,_,variable),pe in zip(entries,prime_powers))
        left=self.support-len(entries)
        wild=[i for i,(_,_,variable) in enumerate(entries) if variable]
        def divide_exponent():
            # Maximal missing relative Euler factor, with a different tie-break
            # from a lexicographic traversal of prime/exponent vectors.
            i=min(wild,key=lambda i:(entries[i][0]**(entries[i][1]+1),-i))
            p,e,_=entries[i]
            for nxt in [(p,e+1,True),(p,e,False)]:
                self.visit(entries[:i]+[nxt]+entries[i+1:])
        if num>=2*den:
            assert num>2*den and wild
            divide_exponent()
            return
        if left==0:
            self.counts['deficient_bounds']+=1
            return
        last=entries[-1][0]
        if left>1:
            if self.third and len(entries)==2:
                q=self.third
                assert q>last and candidate_base(q)
                if num*q**left>2*den*(q-1)**left:
                    self.visit(entries+[(q,1,True)])
                return
            q=last+2
            while num*q**left>2*den*(q-1)**left:
                if candidate_base(q):
                    self.visit(entries+[(q,1,True)])
                q+=2
            return
        qmax=(2*den-1)//(2*den-num)
        qmin=last+1
        if qmin>qmax: return
        pending=[(qmin,qmax)]
        if qmax-qmin>14:
            sums=represented_intervals(materialize(entries),s)
            d=2*n-s
            # Independent arithmetic check of each retained interval:
            # q(d+y) lies in [a,b] of attainable sums for this whole q range.
            for lo,hi in sums:
                if lo>20 or not pending: break
                for y in range(lo,min(20,hi)+1):
                    drow=d+y
                    ranges=[((a+drow-1)//drow,b//drow) for a,b in sums]
                    pending=[ij for a,b in pending for ij in rest(a,b,ranges)]
                    if not pending: break
        if wild and sum(b-a+1 for a,b in pending)>48:
            divide_exponent()
            return
        for a,b in pending:
            for q in range(a|1,b+1,2):
                if candidate_base(q):
                    self.visit(entries+[(q,1,True)])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('second',type=int,choices=[5,7,11])
    ap.add_argument('third',type=int,nargs='?',default=None)
    branch=ap.add_mutually_exclusive_group()
    branch.add_argument('--three-exact',type=int)
    branch.add_argument('--three-at-least',type=int)
    args=ap.parse_args()
    job=Exclusion(args.third)
    power=args.three_exact if args.three_exact is not None else args.three_at_least
    if power is not None and power<1: raise ValueError('Exponent must be positive')
    job.visit([(3,power or 1,args.three_exact is None),(args.second,1,True)])
    print(json.dumps(dict(second=args.second,third=args.third,three_exact=args.three_exact,
                          three_at_least=args.three_at_least,counts=dict(job.counts),
                          largest_nondeficient_minimum=job.largest,unresolved=job.unresolved)))
    if job.unresolved: raise SystemExit(1)


if __name__=='__main__': main()
