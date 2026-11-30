# Four-prime completions of a deficiency-six core

**If $m=815634435$, $1291<u<v<r<q$ are primes, and $a\ge1$, then $muvrq^a$ cannot be odd weird.** In particular, this closes the squarefree ten-prime branch whose six smallest primes are $3,5,7,11,547,1291$.

Let $m\ge315$ satisfy $m\equiv3\pmod{12}$ and $s=\sigma(m)=2m-6$. Put $t=s-m=m-6$, and suppose the subset sums of the proper divisors of $m$ are

$$
P=[0,t]\setminus\{2,t-2\}.
$$

Consider numbers $n=muvrq^a$ with primes $m<u<v<r<q$ and $a\ge1$. Write $E=\sigma(n)-2n$. A positive $E$ is a sum of distinct proper divisors if and only if the complementary set of proper divisors sums to $n$. The proof below reduces an odd weird number in this family to four specific prime triplets and one prime quadruplet, each with an explicit required excess. The deficiency-six seed construction was proposed by Amato, Hasler, Melfi and Parton. The subset-sum bands use the overlapping-translates method checked in Lean by @Pious1020. [Seed construction](https://arxiv.org/abs/1803.00324) · [Interval method and credits](Erdos470DeficiencySixShell.md)

## Upper bounds and a central band

Each of the four fresh primes exceeds $m$. Their first $j$ distinct bases, even with arbitrary multiplicities, have abundancy product at most

$$
\frac{s}{m}\prod_{i=1}^j\frac{m+i}{m+i-1}
=\frac{(2m-6)(m+j)}{m^2}.
$$

For $j<3$ this is at most $2-2(3-j)/m$. If $p$ is the next prime and $4-j$ bases remain, abundance requires the prefix abundancy to exceed $2(1-1/p)^{4-j}\ge2-2(4-j)/p$. It follows that

$$
u<4m/3,\qquad v<3m/2,\qquad r<2m.
$$

At $j=3$, the core $M=muvr$ has deficiency $D=2M-\sigma(M)>18M/m^2$. An abundant continuation requires $q<2M/D<m^2/9$.

Let $A=P+\{0,m\}$ be the full-divisor subset sums of $m$. It has endpoints $0,s$ and maximum gap six. Put $d=v-u$, $h=6+\lceil11/d\rceil$, $B=hu+3d+3$, and $G=6$. Here $d\le m/2$, $h\le12$, and $B\le18m$. The first three groups of divisors, with tail factors $1,u,v$, have sumset $A+uA+vA$. This contains $[B,C-B]$, where $C=s(1+u+v)$, and its gaps are at most $G$. To see this, use the first-two-primes argument of the seven-prime proof. In that argument the required row bounds are $d\le t-5$, $h\le t-3$, and $(h-6)d\ge\max(11,u-s+5)$. These follow from $m\ge315$ and $u<4m/3$. The extra shifts by $mu$ and $mv$ overlap since $v<2u$ and

$$
s+tv-6u > m^2-12m-6 > 2B.
$$

The lower chain in that argument uses $3d\le v$, which follows from $v<3m/2$ and $u>m$. Its gap bound is $\max(6,v-s)=6$. [Row and translate proof](Erdos470DeficiencySixShell.md)

If an attainable sumset with total $X$ has this interval and gap bound, adjoining a group with maximum shift gap at most $X-2B+1$ preserves both. The shifted intervals overlap or abut, and the shifted carriers $[0,X]$ overlap or abut as well.

Apply this rule first to the group $rA$, with maximum shift gap $6r<12m$. The total is now $s(1+u+v+r)>6m^2-18m$. For each degree-two tail factor $w\in\{uv,ur,vr\}$, first append $wP$, which has gaps at most $2w$, and reserve the divisor $mw$. The first factor $uv<2m^2$ can be appended immediately. It adds more than $(m-6)m^2$ to the total, which allows both remaining groups, each with $w<3m^2$. After all three groups, the difference between the total and the largest reserved divisor $mvr$ exceeds

$$
t(uv+ur)-6vr>(2m-30)m^2>2B.
$$

Append the reserved divisors one at a time. Finally append $uvrP$ for the top group, omitting the largest divisor $muvr$. The previous total is more than $s(uv+ur+vr)>(3-9/m)uvr$. This exceeds $2uvr+2B$, enough for the maximum shift gap $2uvr$. This proves the band and gap bound for the proper-divisor sums of $M$.

For $Mq^a$, split proper divisors into the full divisors of $M$ and $q$ times the proper divisors of $Mq^{a-1}$. Let $L=\sigma(M)-M$. First use the proper divisors of $M$ and the scaled group, then add the reserved divisor $M$. The scaled group's gap is at most $6q$, and $6q+2B\le L$ follows from $D>48$, $q<2M/D$, $L\ge M/2$, and $2B\le L/2$. The resulting band width before adding $M$ is at least $(q+1)L-2B\ge M$. This proves propagation by induction. Since $E=(\sigma(n)-n)-n$ and $n>B$, any $E\ge B$ is a proper-divisor subset sum.

## The excess is below twice the first fresh prime

The holes of $A$ in $[0,s]$ are

$$
2,\ m-8,\ m-5,\ m-4,\ m-3,\ m-2,\ m-1,\ m+2,\ s-2.
$$

The odd holes have offsets $\{-8,-4,-2,2\}$ relative to $m$. The even holes below $u$ are $2$ and the holes at offsets $\{-5,-3,-1\}$. The excess satisfies $E\equiv6\pmod{12}$, because $s$ is divisible by $12$ and $n$ is an odd multiple of $3$. No hole of $A$ has this residue. It suffices to consider $s<E<B$. A shift of the form $a u+b v+c r$ is usable when each coefficient belongs to $A$. The three scaled sets of divisors are disjoint from one another and from the seed divisors.

Write $k=\lfloor E/u\rfloor$. This is at most $17$, and coefficients $0,1,3,\ldots,17$ all belong to $A$. If $k\ge3$, use the shift $ku$. A missing residual $E-ku$ is either 2 or of the form $m+j$ for one of the stated offsets. The residual 2 requires an even $k\ge4$ and is filled by using $(k-1)u$ instead, because $u+2$ belongs to $A$.

* **Even $k\ge4$.** If $d\ge12$, replace one copy of $u$ by $v$. The residual is between $3$ and $m-9$. For $d\le10$, use $(k-3)u+3v$. The residual's odd offset relative to $m$ has decreased by $3d\ge6$, so none of the three odd offsets of even holes remains possible.
* **Odd $k\ge5$.** For $d\ge12$, use the same one-copy replacement. For $d\le10$, use $(k-4)u+4v$. The residual's even offset has decreased by $4d$. The four even offsets have no difference 8, and for $d\ge4$ the difference $4d$ exceeds their span 10.
* **$k=3$.** Use $3v$ when $4\le d\le m/4+6$. The residual $m+j-3d$ lies between $3$ and $m-9$. When $d>m/4+6$, the bound $v<3m/2$ gives $d>u-m+12$. The shift $u+v$ then leaves $u+m+j-d$ between $m+3$ and $s-3$. For $d=2$, the shift $3v$ can leave a hole only if $j$ and $j-6$ are both in $\{-8,-4,-2,2\}$, giving $j=-2$ or $2$. In both cases $3u+m+j$ has residue different from 6 modulo 12.

For $k=2$, if $E<u+v$ then $E-u\in[u,v)$ is covered by $A$ except possibly at $m+2$. That exception would force $u=m+2$ and $E=2u\equiv10\pmod{12}$. If $E\ge u+v$, the residual $E-u-v$ is even and below $u$. A residual 2 is filled by using just the shift $u$, since $v+2$ belongs to $A$. A residual $m+j$ with $j\in\{-5,-3,-1\}$ can instead use the shift $u+r$, leaving $m+j-c$ where $c=r-v\ge2$. This residual is nonnegative since $c\le m-5$. If it is still a hole near $m$, then $c\le4$. The shift $v+r$ leaves $m+j-c-d>2$. For both to be holes near $m$ requires $c=d=2$ and $j=-1$, giving three consecutive odd numbers $u,u+2,u+4$ all prime above 3, which is impossible.

The final $k=2$ exception would be $m+j-c=2$. In that case $r=v+m+j-2\le2m-1$, so $v\le m-j+1$. For $j=-1$ this contradicts $v\ge m+4$. For $j=-3$ it forces $u=m+2$, $v=m+4$, $r=2m-1$, giving $E=u+r+2=3m+3\equiv0\pmod{12}$. For $j=-5$, either $v=m+4$ and $r=2m-3$, or $v=m+6$. The indicated value of $r$ in the first case and of $v$ in the second case is divisible by 3.

All compatible excesses at least $2u$ are therefore covered.

## The exact first-gap candidates

Suppose $s<E<2u$. If $r>E$, both $r$ and $q$ exceed $2m-6$. Even allowing infinite powers on all four primes, the abundancy divided by two is bounded by

$$
\frac{m-3}{m}\left(1+\frac1m\right)^2
\left(1+\frac1{2m-6}\right)^2
=\frac{(m+1)^2(2m-5)^2}{4m^3(m-3)}<1.
$$

The positive difference of denominator and numerator on the right is $11m^2-30m-25$. Thus abundance forces $u,v,r\le E$. A subset of divisors summing to $E$ may use at most one fresh prime. Every other divisor involving any fresh prime is at least $3u>E$. Since $E>s$, a subset must use one such prime $p$, then fill the difference $E-p$ from $A$. All these differences are odd. Below $E$ the only relevant holes of $A$ for them have offsets $\{-8,-4,-2,2\}$ relative to $m$.

It follows that an odd weird number requires one of the patterns below when $q>E$. Conversely, an abundant number of a listed form with its indicated excess has no subset realizing that excess.

| $(v-u,r-u)$ | Required $E$ | Required $u\bmod12$ |
| --- | --- | ---: |
| $(2,6)$ | $u+m-2$ | 5 |
| $(6,10)$ | $u+m+2$ | 1 |
| $(4,10)$ | $u+m+2$ | 1 |
| $(4,6)$ | $u+m+2$ | 1 |

When $q\le E$, all four distinct odd holes must occur as differences. This requires $(u,v,r,q)=(u,u+4,u+6,u+10)$ and $E=u+m+2$, with $u\equiv1\pmod{12}$ again.

## First fresh prime below the seed

Now let $m=815634435=3\cdot5\cdot7\cdot11\cdot547\cdot1291$ and allow any fresh first prime $1291<u<m$. The exact seed band is the same as above. When $u\le m-11$, the deficiency-six translated chain gives a proper-divisor band with lower endpoint 3 for $mu$. This is the previously proved chain using $11\le u\le t-5$. At any nondeficient prefix, the entire excess is covered by its band and the residue $6\bmod12$, or the prefix is perfect. Every multiple then inherits pseudoperfectness.

If $mu$ is deficient, its deficiency cannot be 6. That equality would require $u=(s+6)/6=m/3$, which divides $m$. Every positive deficiency is $6\bmod12$, so at this prefix it is at least 18. For a deficient prefix of size $X$ with at most three bases remaining, deficiency at least 18 gives next prime $p<X/3$. A deficiency of 6 gives that same bound when only one base remains. In both cases the ordinary band propagation conditions $2p+6\le T(X)+1$ and $X+6\le(p+1)T(X)+1$ follow from $T(X)/X\ge t/m$. When deficiency is 6 with two bases remaining, $p<2X/3\le T(X)-5$, so the translated chain applies again. This propagates the band through each remaining base, including every power of the final base by the ordinary recurrence. It rules out every $u\le m-11$. [Translated chain and prime-power propagation](Erdos470OmegaTenSeven.md)

In the strip $m-10\le u<m$, trial division leaves only $u=m-4=815634431$. The four other odd candidates $m-10,m-8,m-6,m-2$ have divisors $5,131,3,13421$, respectively. Bounds obtained by using $m-11$ in place of $m$ in the prime-factor telescope give

$$
v<\frac{3m(m-11)}{2(m-15)}<\frac{3m}{2}+7,\qquad
r<\frac{2m(m-11)}{m-27}<2m+35.
$$

Only deficient prefixes need these bounds. Nondeficient proper prefixes have at most nine prime factors counted with multiplicity, so they are pseudoperfect by the earlier exact exclusion, or perfect. At a deficient $M=muvr$ in this strip, suppose $0<D=2M-\sigma(M)\le48$. For $X=muv$, the same telescope gives

$$
\frac{2X-\sigma(X)}{X}\ge\frac{2(m-27)}{m(m-11)}.
$$

Then $r(2X-\sigma(X))=\sigma(X)+D<2X+48$ implies $r<m+19$. The same trial division shows that $u=m-4$ is the only prime in $[m-10,m+19)$, excluding this case. [Exclusion through nine factors](Erdos470OmegaNine.md)

The central band construction for $M$ still works in the strip with the same $h,B$ and $G=6$. Indeed $u\ge19m/20$, $v<31m/20$, $r<17m/8$, and $d\le m/2+17$. These bounds give $h\le12$, $B\le18m$, $d\le t-5$, and $v<2u$. The first two groups still join because $s+tv-6u>m^2-18m>2B$. In the lower chain both $v$ and $3d$ are below $s$, giving the same gap bound. For the pair groups, the smallest tail factor $uv$ is at most $31m^2/20$ and the largest below $4m^2$. After the three single-prime groups the total exceeds $(57m/20)(2m-6)$. Adding $uvP$ adds more than $(m-6)(19m/20)^2$, enough to append both other proper groups. The two smaller pair groups then contribute more than $2(m-6)(19m/20)^2$ beyond the largest pair's proper group. This is greater than $6\cdot4m^2+2B$, so all three reserved divisors can be appended. At the top group, the pair groups give more than $3s\cdot uvr/(17m/8)>(5/2)uvr$. This is enough for the top proper group. With the verified $D>48$, the final-prime propagation proof is unchanged and covers every $E\ge B$.

For $s<E<B$ in the strip, $E\ge2u$. Now $k=\lfloor E/u\rfloor$ is at most 18. The preceding arguments for $k\ge3$ and residuals $m+j$ still apply. In the one-copy shift the residual remains above 3 since $d\le m/2+17$. In the $k=3$ case with $d>m/4+6$, the needed $d>u-m+12$ is now automatic since $u<m$. If the residual for $ku$ is 2, the excess congruence $ku+2\equiv6\pmod{12}$ forces $k=8$. The shift $6u+v$ leaves $m-2-d$, which is covered except at $d=2$ or 6. For $d=2$ use $3u+4v$, leaving $m-10$. For $d=6$ use $4u+3v$, leaving $m-20$.

For $k=2$ and $E\ge u+v$, the only possible holes for $E-u-v<u$ are 2 and $m-5$. A residual $m-5$ would give $E=3u+d-1\ge3u+1$, contradicting $k=2$. For residual 2, use the shift $u$. A hole at $v+2$ would require $v\in\{m-10,m-6,m-4,m\}$, of which only the composite $m$ exceeds $u$.

For $k=2$ and $E<u+v$, the odd residual $E-u$ is greater than $m-2$ and below $v$. Its only possible hole is $m+2$, which would give $E=2m-2\equiv4\pmod{12}$. This completes the strip.

## Verification for the large seed

For $u>m$ and each listed prime triplet, put $S=\sigma(muvr)$ and $D=2muvr-S$. For exponent one the only possible closing integer is $q=(S-E)/D$. For a larger first nondeficient exponent, a deficient $Mq$ imposes $S/D<q<1+S/D$, leaving at most one integer. If $Mq$ is perfect or pseudoperfect, every higher power is pseudoperfect. At the possible repeated prime, the identity

$$
(q-1)E=\bigl(S-(q-1)D\bigr)q^a-S
$$

tests all $a\ge2$ by multiplying positive powers only until they reach or exceed the right target. The independent verifier uses successive excesses $E_{a+1}=qE_a+S$. Either verifier requires $q>E$ or the specified prime quadruplet and the exact excess.

The main run covered 64 disjoint intervals and the audit covered 32 disjoint arithmetic-progression slices. They found the same 220,361 prime triplets and zero integer closings, before any closing primality test. The counts by table row are 44,052, 66,065, 66,279, and 43,965. The audit also constructs the seed's exact proper-divisor subset-sum intervals. The handful of primes near $m$ is checked by trial division.

Run the [C++ sieve](Erdos470FourPrimeGapCheck.cpp), [Python audit](Erdos470FourPrimeGapAudit.py), and [boundary check](Erdos470FourPrimeGapBoundary.py) alongside the [source-hashed counts](Erdos470FourPrimeGapCounts.json). The first program uses unsigned 128-bit integers. The bounds $v,r\le4m$ and $q<m^2/9$ for an eligible closure, together with stopping multiplication at the exact target, bound every arithmetic value below $10^{38}$ for this seed.

    c++ -O3 -std=c++17 Erdos470FourPrimeGapCheck.cpp -o four-prime-check
    for i in $(seq 0 63); do ./four-prime-check 815634435 "$i" 64; done
    for i in $(seq 0 31); do python3 Erdos470FourPrimeGapAudit.py "$i" 32; done
    python3 Erdos470FourPrimeGapBoundary.py
