# Three sites per input when the input density tends to zero

Let $A$ consist of $n$ distinct positive integers at most $M$, with $n=o(M)$. Every interval of $M$ consecutive integers has a product cover of at most $(3+o(1))n$ sites, uniformly as $n\to\infty$. The proof extends the [four-site bound](SparseFourSites.md) by counting small and large prime prices in the same target sites. The argument leaves the coefficient-two question open.

## Bounded capped prices and a gap in their support

Let $S(v)=\sum_p f_p(v_p(v))$ for capped additive prices $f_p(e)=\min(1,z_p\min(e,K_p))$, with $z_p\ge0$ and $K_p=\lfloor\log M/\log p\rfloor$. Write $L=\sum_{b\in I}(S(b)-1)_+$ for the capped penalty on a positive target interval. Let $h$ be the reciprocal mass of the profiles, meaning the sum of the increments $f_p(k)-f_p(k-1)$ weighted by $p^{-k}$. If $h\ge3/2$, the initial second moment is at most $M(h+h^2)$ by the bound for individual squares and the multiple counts at coprime powers. The target first moment is at least $Mh-\pi(M)$ by multiple counts, since each prime's increments sum to at most one. Thus the source score on $A$ is at most $\sqrt{nM(h+h^2)}=o(Mh)$ by Cauchy–Schwarz, while $L\ge M(h-1)-\pi(M)$. The capped objective is nonpositive for large $M$ in this case.

Suppose $h<3/2$ and fix an accuracy $\varepsilon>0$. Take a small fixed $\xi>0$, put $K_0=\lceil1/\xi\rceil$ and $B=2K_0+10$. The part of the score from prime bases above $M^\xi$ is at most $K_0$ on every source at most $M$. Therefore a source with $S(a)>B$ has small-prime score above $B-K_0$, and its full score is at most twice its small-prime score. Apply the high-score bound of the [smooth cover theorem](SmoothCoversAllLengths.md) to those small-prime prices. Their reciprocal mass is below $3/2$ and their target penalty is at most $L$. The total full source score above $B$ is at most $\rho L$, where $\rho\ll e^{-c_0(B-K_0)}+e^{-c_1/\xi}+o(1)$. Take $\xi$ small enough that $\rho B<\varepsilon+o(1)$ and $\rho<1/2$. If $L>2Bn$, the capped objective is now nonpositive, since the remaining source scores total at most $Bn$.

Let $A^\circ=\{a\in A:S(a)\le B\}$ and put $\gamma=1/(8(B+1))$. Choose finitely many disjoint exponent bands $(\beta_i,\alpha_i]$, with $\alpha_{i+1}<\beta_i$ and each $\beta_i$ as small as needed in terms of $\alpha_i,\gamma,\varepsilon,B$. Take more than $B/\varepsilon$ bands. Some band contributes at most $\varepsilon n$ to the total capped score on $A^\circ$. Erase the profiles on the prime bases in that band. We compare the moderate sources at the retained prices, supported on bases at most $P=M^\beta$ or greater than $M^\alpha$. Their original labels stay distinct and may have arbitrary unpriced factors. The original penalty $L$ dominates the retained penalty, and the source scores above $B$ have already been bounded by $\rho L$.

## First rare crossing with a smooth starting score

For the retained prices write $S_s$ for the sum of the small-prime scores. Apply the [rare and common activation lemma](SparseDualSupport.md) to the large-prime profiles, whose target penalty is at most $L\le2Bn$. Fix $\zeta>0$. Round down their scores losing at most $\zeta$ per source, and write $R$ and $C$ for their rare and common sums at the current rounded levels. The total reciprocal mass of the rare activation powers is $o(1)$. The common score on each source is at most $2+\zeta$. Whenever $C(a)>1+\zeta$, the largest common full power is larger than every rare full power in $a$. These properties refer to the actual rounded label of each contribution, so a base can change its label at a different exponent.

For $t\ge0$ set $\lambda=1+t$. We count inputs from $A^\circ$ with

$$ S_s(a)+R(a)+C(a)>3+\zeta+t. \tag{1} $$

They have $S_s(a)+R(a)>\lambda$. Start with score $S_s(a)$ and add the rare contributions in increasing order of their full powers. Use the first prefix crossing $\lambda$. If the prefix is nonempty, let $D$ be the product of its full powers and $Q$ their maximum. There are two full powers on distinct large bases outside the prefix, one greater than $Q$ and the other greater than $M^\alpha$. If $C(a)>1+\zeta$, there are at least two common bases, and the largest common full power exceeds $Q$. Otherwise $S_s(a)+R(a)>2+t$. The score at the crossing is at most $2+t$, so a later rare power remains and exceeds $Q$. If it were the only positively scored large power outside the prefix, we would have $C(a)=0$ and the final score would be at most $3+t$, contrary to (1). Both outside powers are coprime to $D$ and to the entire small-prime part of $a$. The prefix is labeled by the exact exponents of its rare bases.

## Comparing a nonempty prefix

Fix an observed nonempty prefix and its label. Write $w$ for its rounded score and $w_-$ for its score before the last addition. The small-prime score in its initial cell satisfies

$$ \lambda-w<S_s(a)\le\lambda-w_-. $$

The small-prime part of each such source is at most $M/(D Q M^\alpha)$ by the two outside powers. Order all $P$-smooth moduli $d\le M/(D Q M^\alpha)$ with $S_s(d)>\lambda-w$, and assign every source in the prefix cell to the first such $d$ dividing it. If the threshold is negative, one qualifies as a modulus.

For the cell labeled by prefix $D$ and smooth witness $d$, divide by $D d$. The quotient interval length in the initial interval is $\ell=\lfloor M/(D d)\rfloor\ge Q M^\alpha/2$ for large $M$. The target contains a block of $\ell$ such quotients. In this quotient impose the upper bound $S_s(d v)\le\lambda-w_-$ and avoid the moduli $e/\gcd(d,e)$ for earlier smooth witnesses $e$. Both requirements form a divisor-closed condition on the quotient's $P$-smooth part. Let $\mu$ be its model measure in the [two-sided smooth estimate](ShiftedSmoothDownsets.md). This estimate bounds the original count above by $(1+\theta)\mu\ell$, with $\theta=O(e^{-c_0\alpha/\beta})+o(1)$.

In the target impose the same smooth condition. Also require exact exponents on the prefix's rare bases by excluding those bases from the quotient. Exclude any rare activation at most $Q$ at a base outside the prefix. These tests use only bases above $P$ and none of the test moduli exceeds $Q$. For a test $u$, the quotients after division by $u$ have length $\ell/u+O(1)\gg M^\alpha$. Their smooth parts are unaffected by division, so the two-sided estimate bounds the loss by $O(\mu\ell/u)$. The reciprocal sum of the forbidden rare activations is $o(1)$, and the reciprocals of the finitely many selected bases are $O(M^{-\alpha})$. The total loss is therefore $o(\mu\ell)$. This is where both outside powers are used. The target cell has size at least $(1-\theta-o(1))\mu\ell$.

The target conditions reconstruct the same first rare crossing. The prefix exponents are exact, so each gives the same rounded score and rare label. Any outside rare contribution with full power at most $Q$ would have an activation at most $Q$ at its current grid level and was excluded. The smooth witness gives the strict lower bound $S_s>\lambda-w$, while the imposed smooth upper bound gives $S_s\le\lambda-w_-$. Thus the crossing occurs at the last member of the label and is unique. The first smooth witness then determines the second part of the label. Target cells are disjoint and all have retained score greater than $\lambda$.

## Empty prefixes and the integrated bound

If the first rare prefix is empty, then $S_s(a)>\lambda$. If $a$ has any positively scored large factor, its entire smooth part is at most $M^{1-\alpha}$ and serves as a witness. Otherwise (1) says its smooth score exceeds $3+\zeta+t$. The [smooth shortening argument](SmoothCoversAllLengths.md), using its bound $B$ on the source score, leaves a smooth witness at most $M^{1-\gamma}$ with score still above $\lambda$. In both cases use the first smooth witness among moduli at most $M^{1-\min(\alpha,\gamma)}$ of score greater than $\lambda$. Relative smooth transfer compares these cells on the two intervals. Their target sites have $S_s>\lambda$, so are disjoint from every nonempty prefix cell.

Choose $\beta$ sufficiently small to make all relative losses at most $\varepsilon/B+o(1)$, uniformly in $t$. Summing the empty and nonempty cells gives

$$ |\{b\in I:S(b)>1+t\}|\ge(1-\varepsilon/B-o(1))|\{a\in A^\circ:S_s(a)+R(a)+C(a)>3+\zeta+t\}|, $$

where $S$ on the left is the retained capped profile before rounding. Integrate over $t\ge0$. Let $T$ be the source excess on the right integrated over $t$. It is at most $Bn$, and $L\ge(1-\varepsilon/B-o(1))T$ since the original penalty dominates the retained one. The original capped objective is at most

$$ (3+2\zeta)|A^\circ|+\varepsilon n+T-(1-\rho)L. $$

Here the source score above $B$ costs at most $\rho L$, and the erased band costs at most $\varepsilon n$. Since $\rho B<\varepsilon+o(1)$, the last two terms involving $T$ and $L$ contribute at most $2\varepsilon n+o(n)$. The original capped objective is therefore at most $(3+2\zeta+3\varepsilon+o(1))n$. The number of candidate bands is fixed in each such proof, so all asymptotic errors remain uniform. Take $\zeta,\varepsilon$ arbitrarily small.

## Paying the full products

A zero site covers every input, and wholly negative intervals reflect to positive intervals. For the positive case use the usual additive valuation program on the inputs with all prime bases at most $8n$, counting each target valuation at most $K_p$. The interval is feasible for the demands by multiple counts. For any nonnegative price vector its additive valuation weight decomposes as $W=S+E$, with each prime's score capped at one in $S$. The excess $E$ is a nonnegative combination of prime-power indicators and $(W-1)_+=(S-1)_++E$. The target excess dominates the source excess by multiple counts. The capped objective just proved therefore bounds the fractional optimum. For a smaller source set it uses its own size in the leading source budget and may retain the original $n$ in the uniform errors.

Round up an optimum vertex at cost at most $\pi(8n)=o(n)$ sites. For each excluded input match one full power on a base above $8n$ to a target multiple, distinctly for each prime and with at most one additional site per input. These matches exist by the nested level counts of distinct original inputs. The remaining cofactors are below $M/(8n)$ and can use fresh multiples, since fewer than $8n$ sites are needed. This uses at most two sites per excluded input. The total is $3n+o(n)$.
