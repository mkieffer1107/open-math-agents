# Odd squarefree weird numbers and the number of prime factors

**Every odd squarefree abundant number with at most eight distinct prime factors is pseudoperfect.** Consequently, an odd squarefree weird number has at least nine distinct prime factors.

A number is pseudoperfect if a subset of its proper divisors sums to the number. A weird number is abundant and fails this test. Amato, Hasler, Melfi and Parton counted 3,475,496,953,795,289 odd squarefree primitive abundant numbers with eight prime factors. The calculation here certifies pseudoperfectness throughout that class by processing ranges of possible final prime factors. [Amato–Hasler–Melfi–Parton, Table 1](https://www.sci.unich.it/~amato/papers/jnt2019.pdf)

Fang excluded odd weird numbers through $10^{21}$, and through $10^{28}$ when the excess is at most $10^{14}$. The support bound applies without a size or excess limit. The existence of an odd weird number remains open. [Fang, *Searching on the boundary of abundance for odd weird numbers*](https://arxiv.org/abs/2207.12906)

## Why the search is finite

Write $\sigma(n)$ for the sum of the positive divisors of $n$. Any positive multiple of a pseudoperfect number is pseudoperfect, by scaling its divisor representation. A perfect number is itself pseudoperfect. Process the support sizes in increasing order. Each still-eligible candidate consequently has deficient prefixes when its distinct primes are ordered increasingly.

For a squarefree deficient prefix $m$, write $s=\sigma(m)$. If the next prime is $p$ and $r$ prime factors remain, the abundancy of every possible completion is at most

$$
\frac{s}{m}\left(\frac{p}{p-1}\right)^r.
$$

This bound decreases in $p$. Stop as soon as it is at most 2. When one prime $q$ remains, write $d=2m-s>0$. Strict abundance is equivalent to $q<s/d$.

## Covering final primes at once

Let $S(m)$ be the subset sums of the positive divisors of $m$. If $y,z\in S(m)$ and $q(d+y)=z$, then $mq$ is pseudoperfect. The complement of the subset representing $z$ has sum $s-z$. Add $q$ times the divisors representing $y$ to obtain $s-z+qy=s-dq$, the excess of $mq$. These two sets of divisors are disjoint because $q$ does not divide $m$. Complementing once more among the proper divisors gives a subset summing to $mq$. If $q$ ranges over an interval, a whole interval of values of $z$ may prove this criterion in a single step.

For two remaining primes $p<q$, require $mp$ deficient. Write $E=\sigma(mpq)-2mpq$. Then

$$
(dp-s)(dq-s)=s(s+d)-dE.
$$

Both factors on the left are positive. Hence $p$ lies between $s/d$ and $(s+\sqrt{s(s+d)})/d$. Once only a few small values of $E$ remain, factoring the right side recovers all possible ordered prime pairs.

## Why only small excesses need factoring

Let $t=s-m$ and let the subset sums of the **proper** divisors of $m$ contain the interval $[B,t-B]$. For each known interval of such sums $[u,v]$, choosing a scaled sum $py$ with $u\le y\le v$ and an unscaled sum in $[B,t-B]$ gives every integer in

$$
[pu+B,pv+t-B]
$$

when $p+2B\le t+1$. Adding the previously unused divisor $m$ gives a second interval shifted by $m$. Chains of these intervals cover the range between $B$ and $t(p+1)+m-B$. Every endpoint is affine in $p$, so inequalities at both endpoints of a prime range verify each link throughout that range.

Put $M=mp$, $D=dp-s$, and $T=M-D$. The covered range is $[B,T-B]$. Adding the unused divisor $M$ also gives $[M+B,M+T-B]$. Suppose $4D\le M$, $10B+4\le M$, $2(B+1)\le D$, $q\ge4$, $B\le qD$, and $E=M+T-qD\ge B$. If $qD$ is in either band, use $y=0$ in the final-prime criterion. Otherwise take

$$
y=\max\left(B,\left\lfloor\frac{M+B}{q}\right\rfloor+1-D\right).
$$

Then $B\le y\le T-B$ and $M+B\le q(D+y)\le M+T-B$. Thus every $E\ge B$ in these ranges gives a pseudoperfect number. For $E<B\le p<q$, a representation of $E$ can only use divisors of $m$. The checker factors the displayed integer for each remaining positive $E$ absent from these subset sums with the necessary residue $E\equiv2\pmod4$. Any range outside the interval proof is tested by the single-prime criterion.

## Reproduction

The mathematical lemmas on divisor sums, interval chains and the middle gap are checked by Lean in [Erdos470SubsetBands.lean](Erdos470SubsetBands.lean). The finite enumeration is independently executable arithmetic in [Erdos470SquarefreeCheck.py](Erdos470SquarefreeCheck.py). Install either python-flint or SymPy to suggest factorizations, then run the checker for each support size.

~~~sh
for r in 3 4 5 6 7 8; do
  python3 Erdos470SquarefreeCheck.py "$r" || exit 1
done
~~~

The checker verifies candidate factorizations by exact multiplication and recursive Lucas primality tests. Its candidate-base filter accepts every genuine prime. A completed exclusion requires an empty unresolved list. Odd numbers with at most two distinct prime factors are deficient since their abundancy is bounded by $(3/2)(5/4)<2$.

| Distinct prime factors | Prefixes reaching the two-prime check | Unresolved cases |
| ---: | ---: | ---: |
| 3 | 1 | 0 |
| 4 | 1 | 0 |
| 5 | 2 | 0 |
| 6 | 12 | 0 |
| 7 | 215 | 0 |
| 8 | 44,054 | 0 |
