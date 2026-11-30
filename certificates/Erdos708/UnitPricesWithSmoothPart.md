# Coefficient two for unit rough prices with an arbitrary smooth score

Let $P=M^{o(1)}$. At each prime base at most $P$ take any nondecreasing profile starting at zero with values in $[0,1]$, and write $T(v)$ for the sum of these scores. At each other base use a score of zero until one activation power, and one thereafter. Write $N(v)$ for the number of these unit activations. For every positive interval $I$ of $M$ consecutive integers,

$$ \sum_{a=1}^M(T(a)+N(a)-2)_+\le\sum_{b\in I}(T(b)+N(b)-1)_++o(M). $$

The estimate is uniform over the profiles, the shift and cutoffs with $\log P/\log M\to0$. This is a comparison for specified profiles in the capped dual. [General large-price comparison](HeavyPricesAllLengths.md) · [Relative smooth interval estimates](ShiftedSmoothDownsets.md)

## Splitting off the smooth excess

Truncate increments above $M$. If the full reciprocal mass is at least $36/25$, the high-mass second-moment argument in the [large-price comparison](HeavyPricesAllLengths.md#preliminaries-and-the-two-polynomial-bounds) proves the assertion. That argument applies to all profiles with cap one. Assume henceforth the reciprocal mass is below $36/25$.

Put $E=(T-1)_+$ and $U=\min(T,1)$. Because $N$ takes integer values and $0\le U\le1$, pointwise

$$\begin{aligned}
(T+N-2)_+&\le E+(1-U)(N-2)_++U(N-1)_+,\\
(T+N-1)_+&=E+(1-U)(N-1)_++UN.
\end{aligned}$$

Indeed after capping the smooth score at one, both hinges interpolate exactly between their values at smooth offsets zero and one. The excess $E$ adds exactly to the target hinge and upper bounds the change in the source hinge.

For any fixed $\gamma>0$, remove unit activation powers above $M^{1-\gamma}$. Their total score on the initial interval is $O(\gamma M)+o(M)$ by Mertens' estimate and the negligible reciprocal sum of higher powers above this cutoff. This can only decrease the target penalty. We send $\gamma$ to zero after taking $M\to\infty$.

The initial and target sums of $E$ agree within $o(M)$. On a bounded threshold range use the complement of the divisor-closed test $T\le1+t$, and integrate in $t$. The remaining tails on both intervals are sufficiently small by the [weighted smooth tail bound](SmoothCoversAllLengths.md#weighted-tails-in-a-divisor-closed-cell), since the smooth reciprocal mass is below $3/2$. The same relative interval estimate, applied to the complement downsets defining $U$, compares the initial and target sums of $UN$ within $o(M)$. In fact divide by each retained unit activation $q$. This preserves the smooth score and leaves quotient length at least $M^\gamma+O(1)$. The mean of $U$ in either quotient agrees with its smooth-model mean to $o(1)$, uniformly. Sum the resulting errors $o(M/q)$ over any retained subfamily using its bounded reciprocal mass. Thus the source term $U(N-1)_+$ costs at most the target term $UN$ up to $o(M)$, also after the further narrow-band deletion below.

It remains to prove the unit-price comparison with multiplier $1-U$.

## Divisibility counts with a smooth multiplier

Let $W=1-U$, and let $\mu$ be its mean in the independent smooth exponent model with $\Pr(v_p\ge e)=p^{-e}$. For each product $d$ of unit activation powers on distinct bases and $d\le M^{1-\delta}$, with $\delta>0$ fixed, division by $d$ preserves the smooth score. The [two-sided smooth estimate](ShiftedSmoothDownsets.md) gives in either interval

$$ \sum_{v:\,d\mid v}W(v)=\frac{M}{d}\bigl(\mu+o(1)\bigr), \tag{1} $$

uniformly in $d$. To see this, integrate the counts of the downward events $W>t$ in quotient intervals of length at least $M^\delta+O(1)$. Since $\log P/\log M\to0$, their distributions agree with the smooth model to relative $o(1)$, and (1) follows. The same estimate would hold for weights with downward non-strict threshold tests.

Fix $0<\delta<\gamma/2$. Remove the unit activations with size in $(M^{(1-\delta)/3},M^{1/3}]$, at an additional initial score cost $O(\delta M)+o(M)$. Call the bases with smaller activations small and those with larger ones large. Thus three large activations cannot appear at an initial site. Let $m,\ell$ be the corresponding reciprocal masses and put $B=\sum_{q\,\mathrm{small}}q^{-2}$. They satisfy $m+\ell\le36/25$.

For the source we upper bound $(N-2)_+$ by the number of triples of distinct active bases. We may discard the triples whose modulus product exceeds $M^{1-\delta}$, paying $O(\delta M)+o(M)$. Indeed a contributing product is at most $M$. One of its moduli is at least $M^{(1-\delta)/3}$. After fixing the other two, that modulus is in a window of logarithmic exponent width at most $\delta$ bounded away from exponent zero. By Mertens' estimate its reciprocal mass is $O(\delta)+o(1)$ uniformly. The reciprocal sum of higher powers in this window is negligible. Sum over the other two moduli using their bounded reciprocal mass, and use the initial multiple upper bound. The multiplier $W\le1$ can be dropped in charging this error. For the remaining triples (1) applies, and the sum of its errors is $o(M)$ since the reciprocal triple sum is bounded.

## Comparing the small and large contributions

Write $P_2=(m^2-B)/2$ and $P_3$ for the reciprocal small pair and triple sums. Then $P_3\le mP_2/3$. At the target the small-only penalty at each site is at least the number of active small pairs minus the number of active small triples. Indeed $(j-1)_+\ge\binom j2-\binom j3$ for nonnegative integers $j$. Every modulus product in this count is at most $M^{1-\delta}$. By (1) the weighted small penalty is at least $\mu M(P_2-P_3)-o(M)$, whereas the all-small source triples cost at most $\mu M P_3+o(M)$. Thus their net reserve is at least $\mu M(1-2m/3)P_2-o(M)$.

For a large activation $p$ write $X=M/p$ and call small activations $q\le\sqrt{X M^{-\delta}}$ eligible for $p$. Let $s_p$ and $B_p$ denote their reciprocal sum and square sum, respectively. In the target count the weighted union of their multiples in the quotient by $p$. By Bonferroni and (1), this contributes at least

$$ \mu X\left(s_p-s_p^2/2+B_p/2\right)-o(Xs_p) $$

uniformly, since $p q q'\le M^{1-\delta}$ for eligible pairs. The errors are relative to $Xs_p$ because the pair main upper bound is $Xs_p^2/2$ and all reciprocal masses are bounded. A site with at least one small activation can pay one such unit credit for each large activation, in addition to its small-only penalty, and the large credits vanish on sites with none. This remains true after multiplying by $W$.

For source triples with one large activation $p$, the smaller of the two small activations is at most $\sqrt X$. With two large activations, give half the triple to each large anchor $p$. Its small activation is at most $\sqrt X$ for either anchor, since the other large activation exceeds $M^{1/3}$ and $X\le M^{2/3}$. In either type any omitted candidate in $(\sqrt{X M^{-\delta}},\sqrt X]$ has total reciprocal mass $O(\delta/\gamma)+o(1)$ uniformly in $p$, by the exponent window bound and $X\ge M^\gamma$. Thus the source triples without the needed eligible small witness cost only $O((\delta/\gamma)M)+o(M)$, by summing these moduli and the remaining bounded masses. For the two-large allocation this estimate applies to each orientation.

For the surviving source triples with one large activation $p$, the reciprocal sum of pairs of distinct small bases with at least one eligible is $s_p m-s_p^2/2-B_p/2$. Formula (1) therefore bounds their normalized source charge by $\mu X$ times that expression, up to the already bounded product errors. The two-large source charge per anchor is at most $\mu Xs_p\ell/2$ by counting all other large candidates. Subtracting the large target union estimate, the summed overdraw is at most

$$ \mu M\sum_{p\,\mathrm{large}}p^{-1}\left[(m+\ell/2-1)s_p-B_p\right]+o(M)+O((\delta/\gamma)M). $$

Every small modulus at most $M^{(\gamma-\delta)/2}$ is eligible for all anchors. The square sum of larger moduli is $o(1)$, so $B_p\ge B-o(1)$ uniformly. The main overdraw is at most $\mu M(d m\ell-\ell B)$, where $d=(m+\ell/2-1)_+$. If $d=0$, the small reserve suffices. Otherwise $m>1/2$ and $d\le1/2$. It suffices to show

$$ (1-2m/3)(m^2-B)/2+\ell B\ge d m\ell. \tag{2} $$

Put $a=1/2-m/3\ge0$. If $\ell\ge a$, drop the nonnegative square-sum term $(\ell-a)B$ on the left. Since $m+\ell\le3/2$, the difference of the remaining left side and the right side is at least $m(m-3/2)^2/6$, by maximizing $(m+\ell/2-1)\ell$ at $\ell=3/2-m$. If $\ell<a$, use $B\le m/2$ to bound the left side below by $a m(m-1/2)+\ell m/2\ge d m\ell$. This proves (2).

Adding the weighted source and target bounds gives

$$ \sum_{a\le M}W(a)(N(a)-2)_+\le\sum_{b\in I}W(b)(N(b)-1)_++O((\delta/\gamma)M)+o(M). $$

Combining with the smooth excess and the first-moment term, restoring the deleted source activations costs $O((\gamma+\delta)M)+o(M)$. Take first the limit in $M$, then choose $\delta/\gamma$ and $\gamma$ arbitrarily small. This proves the comparison.
