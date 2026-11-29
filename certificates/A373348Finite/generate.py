"""Generate reproducible Lean range certificates from the exact TSV."""
import argparse
from pathlib import Path
import sys
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
parser=argparse.ArgumentParser()
parser.add_argument('table', type=Path)
parser.add_argument('lo',type=int)
parser.add_argument('hi',type=int)
parser.add_argument('output',type=Path)
args=parser.parse_args()
if not 13<=args.lo<=args.hi<=30000: raise ValueError('invalid prime range')
def certify(p,d,lower):
    B=10**p; q=B-d; C=p**(p-1)
    S=1<<(C.bit_length()+96)
    for k in range(1,100):
        r=1<<k; n=r+1 if lower else r-1
        a=n+d if lower else n-d
        if a<1: continue
        t=(q-1)//r if lower else (q+r-2)//r
        if not t or (n*t<q if lower else n*t>B): continue
        cell=a*S//n
        for _ in range(k): cell=(cell*cell)//S
        if (C*S<10**(p-1)*cell if lower else B*S<=C*cell):
            return k,n,t,S
    raise ValueError((p,d,lower))
def test(p,entries):
    B=10**p
    offsets=[int(entry.split(':')[0]) for entry in entries]
    bot,top=min(offsets)-1,max(offsets)+1
    # A clean two-sided test for every remaining p uses points below 10^p.
    if top>0: raise ValueError((p,top))
    def proof(d,lower):
        k,n,t,S=certify(p,d,lower)
        q=B-d
        kind='lower' if lower else 'upper'
        comparison=f'W {p} {q} < 10^({p}*{q}-1)' if lower else f'10^({p}*{q}) ≤ W {p} {q}'
        side='lo' if lower else 'hi'
        return (f'  have {side} : {comparison} :=\n'
                f'    {kind}_fixed (p:={p}) (q:={q}) (d:={d}) (n:={n}) (k:={k}) (t:={t}) (S:={S})\n'
                '      '+' '.join(['(by decide)']*8)+' (by decide +kernel)\n')
    s=f"""theorem excluded_{p} {{q : ℕ}} (hq : q.Prime) (hpq : {p} < q) : ¬ Window {p} q := by
  intro hw
"""+proof(-bot,True)+proof(-top,False)+f"""  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ {p}) hpq (by decide) (by decide) lo hi hw
  interval_cases q
"""
    for entry in entries:
        off,w=entry.split(':')
        q=B+int(off)
        if w.startswith('factor='):
            ell=int(w[7:])
            s+=f"  · exact (Nat.not_prime_of_dvd_of_lt (m:={ell}) (by decide +kernel) (by decide) (by decide +kernel)) hq\n"
        elif w.startswith('MR='):
            base=next((a for a in (2,3,5,7,11,13,17,19,23,29) if pow(a,q,q)!=a),None)
            if base is None: raise ValueError(f'no simple Fermat witness for {q}')
            s+=f"  · exact not_prime_fermat {q} {base} (by decide) (by decide) (by decide +kernel) hq\n"
        else: raise ValueError((p,w))
    return s
rows=[]
for line in args.table.read_text().splitlines():
    z=line.split('\t'); p=int(z[0])
    if args.lo<=p<=args.hi: rows.append((p,z[3:]))
if not rows: raise ValueError('no primes in range')
out=['import A373348FiniteTools','namespace SemiprimeBounds','set_option maxRecDepth 100000','set_option maxHeartbeats 2000000']
if args.hi>250: out.append(f'set_option exponentiation.threshold {args.hi+5}')
for p,entries in rows: out.append(test(p,entries))
primes=[p for p,_ in rows]
out.append(f"""theorem excluded_{args.lo}_to_{args.hi} {{p q : ℕ}} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hl : {args.lo} ≤ p) (hu : p ≤ {args.hi}) : ¬ Window p q := by
  have cover : ∀ j ∈ Finset.Icc {args.lo} {args.hi}, j.Prime → j ∈ ({primes} : List ℕ) := by decide +kernel
  have h := cover p (Finset.mem_Icc.mpr ⟨hl,hu⟩) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with """+' | '.join(['rfl']*len(rows))+''.join(f'\n  · exact excluded_{p} hq hpq' for p in primes))
out+=['#print axioms excluded_'+str(args.lo)+'_to_'+str(args.hi),'end SemiprimeBounds']
args.output.write_text('\n\n'.join(out)+'\n')
