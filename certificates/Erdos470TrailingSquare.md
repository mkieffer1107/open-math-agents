# A nine-factor restriction when one of the two largest primes is repeated

Let $n$ be an odd weird number with nine prime factors counted with multiplicity and eight distinct primes. Suppose the repeated prime is one of the two largest. **If $105$ divides $n$, then $1155$ divides $n$ and its fifth prime is at least 1153.** This extends the fourth- and fifth-prime restrictions in the squarefree case to these two exponent patterns. [Squarefree proof and finite verifier](Erdos470NinePrimeBand.md)

Every proper divisor of $n$ is deficient, by the exclusion through multiplicity eight. The repeated prime is squared, and the first six distinct primes have exponent one. For a prefix $m$, let $T(m)=\sigma(m)-m$, let $D=2m-\sigma(m)$, and let $r$ count the remaining prime factors with multiplicity. The next prime $p$ satisfies $pD<2rm$ exactly as in the squarefree proof. Indeed, the abundancy ratio for a fresh prime power $q^a$ is less than $(q/(q-1))^a$, and multiplying these bounds gives the required inequality for the total remaining exponent count. For all prefixes containing 105, the divisor sum is divisible by 12, so $D\equiv6\pmod{12}$. Before the repeated prime enters, the finite checks of deficiency 6 at lengths five, six and seven apply verbatim. After the repeated prime enters, at most one prime factor remains.

## Adjoining a fresh prime power

Suppose $p$ does not divide $m$ and the attainable proper-divisor sums of $m$ include the band $[B,T(m)-B]$ with gaps at most 2. The small sums through $B$ are furnished by the corresponding starting prefix, as in the squarefree proof. To extend this band to $mp^a$, group its proper divisors into the proper divisors of $m$, the $p$-multiples of the proper divisors of $mp^{a-1}$, and the unused divisor $m$. These collections are pairwise disjoint and exhaust the proper divisors. In particular,

$$
T(mp^a)=T(m)+pT(mp^{a-1})+m.
$$

Induct on $a$. If $2p+2B\leq T(m)+1$, the intervals

$$
[py+B,py+T(m)-B]
$$

overlap or abut along the attainable proper-divisor sums $y$ of $mp^{a-1}$. They cover $[B,pT(mp^{a-1})+T(m)-B]$. If $m+2B\leq(p+1)T(m)+1$, adding the unused divisor $m$ gives the band for $mp^a$. Both overlap conditions use only $m,p,B$ because $T(mp^{a-1})\geq T(m)$. The original small sums and their complements preserve the gap bound at each step. This is the prime-power form of the overlapping-translates argument verified in Lean by @Pious1020. [Lean source and problem notes](https://github.com/Pious1020/open-math-agents/tree/erdos470-notes/notes/erdos470)

## Applying the finite checks

If the fourth prime is at least 59, the remaining five distinct primes are bounded below by $59,61,67,71,73$ in order. For the repeated prime $q$, increasing its exponent from one to two multiplies its ratio by $1+1/(q(q+1))$. This is less than $1+1/79$, the sixth factor in the verified squarefree bound. Thus the fourth prime is at most 53, and a fourth prime from 13 through 53 gives one of the checked four-prime starting bands. The same propagation inequalities apply when the fourth prime is 11 and the fifth is at most 1151, starting with the checked five-prime band. In each case the upper bound on the next base depends on the total remaining multiplicity, and the prime-power argument permits adjoining the square in one step.

The exceptional prefix $m=815634435$ still has three prime factors to come, counted with multiplicity. If the next prime exceeds $T(m)-5$, the first two distinct bases are at least 815634431 and 815634461. The repeated-prime multiplier is below $1+1/815634497$. The same exact three-factor bound as in the squarefree proof therefore excludes abundance. Otherwise use the explicit translated chain from that proof. Its unscaled interval comes from $m$, while its row indices run through the proper-divisor sums of $mp^{a-1}$ for $a=1$ or $2$. In the notation $T_0=T(m)$ and $T_1=T(mp^{a-1})$, the same overlaps reach $(T_1-3)p+T_0-3$, which is above the midpoint of $pT_1+T_0+m$ since $T_0=m-6$. Complementation completes the band for the new prefix, including when the next prime is adjoined squared.

In every excluded case the final excess is represented either by the propagated band or by the checked small starting sums congruent to 6 modulo 12. Its complement certifies pseudoperfectness. The finite inputs and the exact terminal abundance bound are those checked by [the standard-library verifier](Erdos470NinePrimeBandCheck.py).
