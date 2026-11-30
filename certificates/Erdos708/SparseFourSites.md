# Four sites per input when the input density tends to zero

Let $A$ consist of $n$ distinct positive integers at most $M$, with $n=o(M)$. Then every interval $I$ of $M$ consecutive integers has a product cover of size at most

$$ (4+o(1))n $$

as $n\to\infty$, uniformly in $A$ and the shift. This includes every fixed polynomial sparsity condition and also sequences where $M/n$ tends to infinity slower than every power of $n$. Tripodo's coefficient-six bound applies without a sparsity condition. [Tripodo's theorem](https://hexagonmath.org/pdf/2611.01306v1)

## A coefficient-three hinge for large activations

Fix $\alpha,\zeta>0$ and $0<\gamma<1/2$. Let $S(v)=\sum_p f_p(v_p(v))$, where each nonzero profile is nondecreasing from zero to at most one and all its positive activations are at powers at least $M^\alpha$. Write $K=\lfloor1/\alpha\rfloor$. If $K=0$, all source scores vanish. Designate any subset $A_2$ of the inputs such that the product of the full powers at its positively scored bases is at most $M^\gamma$ for each $a\in A_2$. Write $A_1=A\setminus A_2$. We prove, uniformly in such profiles and positive intervals, that

$$ \sum_{a\in A}S(a)-\sum_{b\in I}(S(b)-1)_+\le 3|A_1|+2|A_2|+(2\zeta+o(1))n. \tag{1} $$

Clip each profile at its highest exponent with power at most $M$. This preserves the source scores and can only decrease the target penalty. If the remaining target penalty exceeds $Kn$, the claim follows from $S(a)\le K$ on $[1,M]$. Otherwise apply the [support restriction for sparse profiles](SparseDualSupport.md). Round each prime score down to a grid with at most $\zeta/K$ loss per prime. Label every positive rounded score at an integer rare or common, using the activation power of its current rounded level. The classification can change as the exponent at a prime changes. Let $R(v)$ and $C(v)$ denote the sums of the rare and common rounded contributions at $v$, and write $S'=R+C$. The proof of the support restriction gives the following facts.

- The sum of reciprocals of all rare activation powers is $o(1)$, counting the finitely many grid levels separately.
- Common activation powers whose product times their maximum is at most $M$ have total rounded score at most $1+\zeta$.
- At every source $a\le M$, removing the largest full common power leaves common score at most $1+\zeta$. In particular $C(a)\le2+\zeta$.

Fix $t\ge0$ and take a source from $A_1$ with $S'(a)>3+\zeta+t$, or a source from $A_2$ with $S'(a)>2+\zeta+t$. In the former case $R(a)>1+t$ since $C(a)\le2+\zeta$. In the latter case the whole common product times its maximum is at most $M^{2\gamma}\le M$, so $C(a)\le1+\zeta$ and again $R(a)>1+t$. Order the full powers of the source's rare bases by increasing numerical value and take the first segment with score greater than $1+t$. Let $d$ be the product of the full powers in this segment, let $q$ be their maximum, and let $F$ be their set of prime bases. The label specifies these exact exponents.

For sources from $A_1$ there is a full power outside the segment greater than $q$. If $C(a)\le1+\zeta$, then $R(a)>2+t$. The segment has score at most $2+t$ since the final prime adds at most one. A later rare power is therefore present and exceeds $q$. If $C(a)>1+\zeta$, every rare full power is smaller than the largest common full power. Otherwise a rare power could be multiplied by the product of the common activation powers within $a$, and it would be at least the largest common activation. The second support fact would force the whole common score to be at most $1+\zeta$. Thus in this case the largest common full power supplies the required outside power. For sources from $A_2$ we have $d\le M^\gamma$ by hypothesis. In both classes, for large $M$, we get

$$ \ell=\lfloor M/d\rfloor>q\ge M^\alpha. \tag{2} $$

All initial sites assigned this label have exact exponents on $F$. After dividing them by $d$ their count is therefore at most

$$ \ell V_F+O_\alpha(1),\qquad V_F=\prod_{p\in F}(1-1/p). $$

The target interval contains a block of $\ell$ consecutive quotients after division by $d$. Require exact exponents on $F$, and exclude divisibility by any rare activation power at most $q$ of a base outside $F$. This ensures that a target site has the same first crossing. In fact, an outside base with rare current rounded level and full power at most $q$ would be divisible by the activation power for that level, which is among the excluded moduli. Exact exponents fix the labels and scores on $F$ even when a prime's label switches at a different exponent. Distinct labels give disjoint sets of target sites because each site has a unique first crossing by its actual full rare powers.

Before the exclusions there are $\ell V_F+O_\alpha(1)$ sites satisfying the exact exponents, by inclusion-exclusion over the at most $K$ bases in $F$. Each forbidden power $u$ removes at most $\ell V_F/u+O_\alpha(1)$ sites, by the same count since its base is outside $F$. The reciprocal sum of the tests is $o(1)$. Their number is $O_\alpha(\ell/\log\ell)$, with a constant also depending on the grid, by (2) and the bound on the number of prime powers up to $\ell$. Since $V_F\ge2^{-K}$, the surviving sites are $(1-o(1))\ell V_F$ or more, uniformly in the label and $t$.

The surviving sites have $S>1+t$. Summing over the disjoint labels gives

$$ |\{b\in I:S(b)>1+t\}|\ge(1-o(1))\big(|\{a\in A_1:S'(a)>3+\zeta+t\}|+|\{a\in A_2:S'(a)>2+\zeta+t\}|\big). $$

Integrate over $t$ and use the distinct inputs. The lost fraction costs $o(n)$ because $S'(a)\le K$ for each input. Restoring the rounding loss at most $\zeta n$ proves (1).

## Covering the large-prime projection of the inputs

For a fixed $\beta>0$ put $P=M^\beta$. The bound (1) pays all valuations on bases above $P$ with budget three per input, or two for inputs whose full part on bases above $P$ is at most $M^\gamma$. To verify the transfer, first put aside any input with a base above $8n$. On the remaining inputs minimize the mass of fractional sites of cap one, with one additive valuation demand for each prime base in $(P,8n]$. The full interval is feasible by multiple counts. A nonnegative prime price gives additive weight $W$ and its capped part $S$, with each prime contribution capped individually at one. The capped activations satisfy the hypothesis of (1) with $\alpha=\beta$. For the excess $E=W-S$, one has $(W-1)_+=(S-1)_++E$. The target sum of $E$ is at least its source sum because $E$ is a nonnegative combination of divisibility indicators. Thus (1) bounds the dual optimum, and rounding up adds at most $\pi(8n)=o(n)$ sites.

For each excluded input choose a full power on a base above $8n$. For each such prime the claims can be matched to distinct interval multiples, processing exponents in decreasing order and using the distinct source inputs to bound the number of claims at each level. These sites may be shared across primes and with the preceding sites, since the preceding cover makes no demands at these primes. Each remaining large-prime cofactor is less than $M/(8n)$ and can be placed on a fresh multiple. This costs at most two additional sites per excluded input. Take $\zeta$ arbitrarily small to obtain the asserted asymptotic bound. The same argument applies to any subset of $A$, using the original cutoff $8n$ and the same uniform error $o(n)$.

## Combining the two prime ranges

An interval containing zero has a one-site cover, and a negative interval can be reflected. The [near-quadratic bound](NearQuadratic.md) applies if $n\le\sqrt M$, so assume $n>\sqrt M$ and a positive interval. Fix a desired error $\varepsilon>0$. Let $s(a)$ be the full part on bases at most $P=M^\beta$, and let $r(a)=a/s(a)$. Choose the constants $\gamma,\beta$ as below. Call an input short if $s(a)\le M^{1-\gamma}$, and long otherwise. Denote the counts by $n_1,n_2$.

The smooth valuations have a fractional cover of mass at most $n_1+2n_2+\varepsilon n/3$ for sufficiently large $M$. Use the additive program and subadditive capped profiles from the [smooth cover theorem](SmoothCoversAllLengths.md). For reciprocal mass $h\ge3/2$, the source second moment is at most $M(h+h^2)$ and the target score is at least $Mh-\pi(P)$. By Cauchy–Schwarz the score on $A$ is at most $\sqrt{nM(h+h^2)}=o(Mh)$, while the target penalty is at least $M(h-1)-\pi(P)$. Thus the capped dual objective is nonpositive for sufficiently large $M$.

For $h<3/2$, take $B$ large and set $\gamma=1/(8(B+1))$. The high-score estimate of the smooth theorem pays the sum of all source scores above $B$ by a fraction $\rho\ll e^{-c_0B}+e^{-c_1/\beta}+o(1)$ of the target penalty $L$. For the remaining sources use the union of short smooth witnesses of score greater than $1+t$. A short input with $S(a)>1+t$ supplies its own smooth part. A long input with $S(a)>2+t$ supplies a short witness after removing a block of score at most one, since $S(a)\le B$. Distinct inputs give distinct original sites in the union. The first-divisor estimate thus gives $L\ge(1-\theta)T$, where $\theta=O(e^{-c\gamma/\beta})+o(1)$ and $T$ is the sum of the moderate excesses over one for short inputs and two for long inputs. As $T\le Bn$, the same calculation as in the smooth theorem gives capped dual objective at most $n_1+2n_2+(\theta+\rho)Bn$. Choose $B$ and then $\beta$ to make the last cost at most $\varepsilon n/3$. The additive excess transfers by multiple counts, and rounding adds at most $\pi(P)=o(n)$ sites.

For a long input, $r(a)<M^\gamma$. Use the large-prime projection result with the three-site budget for the short inputs and the two-site budget for the long inputs. This adds at most $3n_1+2n_2+\varepsilon n/3+o(n)$ sites by taking its rounding parameter sufficiently small. The prime supports of the two covers are disjoint, so the union pays all the valuations even when the same site appears in both.

The resulting cover has at most $4n+\varepsilon n+o(n)$ sites. The argument works for every fixed $\varepsilon>0$, uniformly in the inputs and shift. This proves the stated asymptotic bound.
