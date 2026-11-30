"""Check the published modulus-135 ruler and its deterministic CUDA prefix.

Buratti and Stinson, Table 1, doi:10.26493/1855-3974.2374.9ff.
Only standard Python is required. The 124 tested extensions are small.
"""
from itertools import combinations
from math import comb,gcd
import json

PUBLISHED = (0,5,7,11,31,41,49,50,63,66,78)
NORMALIZED = (0,2,3,34,40,48,73,109,116,120,125)

def distances(s):
    return {(a-b)%135 for a in s for b in s if a!=b}

def canonical(v,affine):
    return min(tuple(sorted((m*(x-o))%45 for x in v)) for o in v
               for m in (range(1,45,3) if affine else (1,)) if gcd(m,45)==1)

def profile(s):
    a,b,c=[tuple(x//3 for x in s if x%3==j) for j in range(3)]
    assert a==canonical(a,True)
    e=next(i for i in range(15) if tuple(sorted((x+i)%45 for x in canonical(b,False)))==b)
    f=next(i for i in range(45) if tuple(sorted((x+i)%45 for x in canonical(c,False)))==c)
    rank=sum(comb(x-1,i) for i,x in enumerate(a[1:],1))
    return dict(shape=[len(a),len(b),len(c)],rank=rank,e=e,f=f)

def extension_stats(s):
    scores={}
    weak=[]
    for x in sorted(set(range(135))-set(s)):
        t=tuple(s)+(x,)
        d=66-len(distances(t))//2
        scores[d]=scores.get(d,0)+1
        if len({(a+b)%135 for a,b in combinations(t,2)})==66:
            weak.append(x)
    return dict(defect_histogram=scores,weak_extensions=weak)

assert len(distances(PUBLISHED))==110
assert any(tuple(sorted((u*x+t)%135 for x in PUBLISHED))==NORMALIZED
           for u in range(135) if gcd(u,135)==1 for t in range(135))
p=profile(NORMALIZED)
assert p==dict(shape=[4,4,3],rank=9244,e=11,f=38)
print(json.dumps(dict(published=PUBLISHED,normalized=NORMALIZED,**p,
                      **extension_stats(PUBLISHED)),sort_keys=True))
