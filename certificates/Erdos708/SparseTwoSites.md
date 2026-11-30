# Two sites per input when the input density tends to zero

Let $A\subseteq[1,M]$ consist of $n$ distinct positive integers with $n=o(M)$. Every interval of $M$ consecutive integers has a product cover of at most $(2+o(1))n$ sites, uniformly as $n\to\infty$. The proof separates a bounded smooth score at a suitable quantile and pays the sources on either side from disjoint parts of the target penalty. [Large-prime hinge](RoughPriceHinge.md) · [Relative interval sieve](ShiftedSmoothDownsets.md)

## Reductions for the capped scores

By reflection and the single-site cover at zero, work with a positive target interval $I$. For a nonnegative valuation price $z_p$ at every prime $p\le M$, let $K_p=\lfloor\log M/\log p\rfloor$ and

$$ f_p(e)=\min(1,z_p\min(e,K_p)),\qquad S(v)=\sum_p f_p(v_p(v)),\qquad L=\sum_{b\in I}(S(b)-1)_+. $$

We prove $\sum_A S-L\le(2+o(1))n$. All error bounds below are uniform in the prices and the inputs. We may prescribe a fixed accuracy $\varepsilon>0$ and take the other fixed parameters in order before taking $M\to\infty$.

The [reductions for the sparse three-site bound](SparseThreeSites.md#bounded-capped-prices-and-a-gap-in-their-support) give the following setup. If the reciprocal mass $h=\sum_{p,e}(f_p(e)-f_p(e-1))/p^e$ is at least $3/2$, the objective is nonpositive for large $M$. The initial second moment is at most $M(h+h^2)$, whereas $L\ge M(h-1)-\pi(M)$ by multiple counts, so the assertion follows from $n=o(M)$. Otherwise choose a small fixed preliminary exponent $\xi>0$. There are at most $\lceil1/\xi\rceil$ active bases above $M^\xi$ on any initial site. For $B=2\lceil1/\xi\rceil+10$, the sources with $S(a)>B$ have total score at most $\rho L$ by the [weighted smooth tail bound](SmoothCoversAllLengths.md#charging-very-high-scores-to-the-target-penalty), where $\rho B$ can be made arbitrarily small by choosing $\xi$ small. Indeed those sources have smooth score greater than $B-\lceil1/\xi\rceil$, and their full score is at most twice their smooth score. Taking $\rho<1/2$, we may assume $L\le2Bn$, since otherwise the bounded scores and the tail bound give a nonpositive objective.

Write $A^\circ=\{a\in A:S(a)\le B\}$. Choose more than $B/\varepsilon$ disjoint bands of prime exponents $(\beta_i,\alpha_i]$, listed with $\alpha_{i+1}<\beta_i$ and all endpoints positive. The lower endpoint $\beta_i$ will be chosen sufficiently small after fixing $\alpha_i$ and the other constants for that band. Some band has total score on $A^\circ$ at most $\varepsilon n$. Delete the profiles on that band and use $\beta,\alpha$ for its endpoints. The retained score is $T+F$, where $T$ is the score on primes at most $P=M^\beta$ and $F$ is the score on bases above $M^\alpha$. The target penalty after deletion can only decrease. Unpriced factors of an input remain part of its original integer, so distinctness and all initial multiple counts are preserved.

## Removing the smooth score above one

Put $E=(T-1)_+$ and $U_0=\min(T,1)$. Then pointwise

$$ (T+F-1)_+=E+(U_0+F-1)_+. \tag{1} $$

We first compare the smooth excess with arbitrarily small slack at the source. Fix a small constant $\sigma>0$. For an initial site of score at most $B$, its $P$-smooth part $s$ has a divisor $d\le M^{1-\sigma}$ with

$$ T(d)\ge T(s)-B\frac{\sigma+\beta}{1-\sigma}. \tag{2} $$

This is immediate when $s\le M^{1-\sigma}$. Otherwise at each prime with exponent $e$ in $s$, regard each of its $e$ copies as having logarithmic size $\log p$ and price $f_p(e)/e$. The loss from deleting $k$ copies is at most $kf_p(e)/e$, since $f_p$ is concave on the initial exponent range. Order the copies by price divided by logarithmic size, and delete them until their total logarithmic size is at least $\log s-(1-\sigma)\log M$. The total size deleted is at most $(\sigma+\beta)\log M$, and their average price per unit logarithmic size is at most the average over all copies. As $T(s)\le B$ and $\log s>(1-\sigma)\log M$, this proves (2).

For each $t\ge0$ order all $P$-smooth $d\le M^{1-\sigma}$ with $T(d)>1+t$. Compare the initial and shifted unions by assigning each multiple to its first dividing $d$. In its quotient, the requirement to avoid earlier moduli is a divisor-closed condition on the smooth part. Both quotient intervals have length $M/d+O(1)$, and the two-sided smooth estimate bounds the target count below by $1-\theta$ times the initial count, with $\theta$ as small as desired when $\beta$ is small in terms of $\sigma$. All these comparisons hold for every threshold with the same relative error. The initial union contains the sites of $A^\circ$ with $T>1+t+\varepsilon$ when $\sigma$ and then $\beta$ are small in terms of $B,\varepsilon$. Integrating in $t$ gives

$$ \sum_{a\in A^\circ}E(a)\le\sum_{b\in I}E(b)+\varepsilon n+O(\theta L). \tag{3} $$

It remains to compare the score $U_0+F$ with its own target penalty.

## A smooth-score quantile and the common powers

Choose a reciprocal-integer grid of step $\Delta$ with $\Delta(\lfloor1/\alpha\rfloor+1)\le\varepsilon$. Round the scalar $U_0$ and each rough profile down on this grid. Use $U,F$ for the rounded scores and $V=U+F$. Let $L_V=\sum_I(V-1)_+\le L$. This rounding loses at most $\varepsilon n$ on the source. All rounded rough profiles still have positive values at least $\Delta$ and at most one. A source has at most $K=\lfloor1/\alpha\rfloor$ positive rough contributions, so its score is at most $K+1$.

In the independent smooth model, the exponent at $p\le P$ has tail probability $p^{-e}$. Fix a small constant $\eta>0$ and let $u_0$ be the largest grid value with model probability at least $\eta$ for $U\ge u_0$. This exists because $U\ge0$. The event $U>u_0$ has probability less than $\eta$. Both complementary conditions $U<u_0$ and $U\le u_0$ are divisor-closed on the smooth part. By the relative interval sieve on quotients of length at least $M^\alpha+O(1)$, the true proportions of $U>u_0$ are at most $\eta+\theta$, while those of $U\ge u_0$ are at least $\eta-\theta$. Here and below we may enlarge $\theta$ to bound all errors from the smooth sieve on quotients of length at least $M^{\min(\alpha,\sigma)}+O(1)$. It tends to zero as $\beta\downarrow0$ followed by $M\to\infty$. Using rough divisors in a quotient preserves its smooth part. Call the sources and targets with $U\le u_0$ typical, and the others exceptional.

Use the [rare and common support construction](SparseDualSupport.md) on the rounded rough profiles. At each positive level, the initial segment of activations of reciprocal mass less than $v=\max(M^{-\alpha/2},(n/M)^{1/(2K)})$ is rare, and other entries are common. Promote every level after the first rare level at its base to rare. The first rare thresholds $a_p$ have reciprocal mass $\mu_R=o(1)$. Each common entry still has at least $v$ reciprocal mass of equal-level activations no larger than itself. Take $K\ge1$ for this construction. When $K=0$ the rounded sources have score at most one and the needed inequality is immediate.

We claim a list of common levels with activation powers satisfying $\prod_i q_i\max_i q_i\le M$ has total weight at most $1-u_0$. The proof is the support argument with the extra target condition $U\ge u_0$. If the claim fails, color the corresponding groups of lower activations by prime base as in the support proof, obtaining disjoint base groups of reciprocal mass at least $v/(2K)$ each. Every resulting tuple still obeys the product-times-maximum bound. Their union within $U\ge u_0$ has size at least $c_{\alpha,K,\eta}M v^k$, where $k$ is the length of the list. To see this, use the [induction for tuples](SeparatedPolynomialScales.md#a-union-estimate-for-prime-power-tuples) with the condition $U\ge u_0$. In each last quotient the condition has proportion at least $\eta/2$ when $\theta<\eta/2$, since the tuple's product leaves room for a largest power at least $M^\alpha$. The first moments in the induction retain this condition, and the second moment upper bounds may drop it. Indeed, the ordinary unconditioned pair bound for powers up to $\sqrt X$ is $O_\alpha(XH)$ with reciprocal mass $H$, by counting pairs in their coprime quotients and using $H=O_\alpha(1)$. The same induction therefore gives the stated union bound, with constants allowed to depend on $\eta$. Each accepted target has rounded score at least $1+\Delta$. Since $M v^k\ge\sqrt{Mn}$, this contradicts $L_V=O(n)$ for large $M$. The empty tuple needs no check because $u_0\le1$. It follows in particular that at any initial site with common rough score $C$, after removing its largest full common power of score $W$, one has

$$ u_0+C-W\le1. \tag{4} $$

## Paying the typical sources

We compare the excess $(V-2)_+$ on $A^\circ$ to its shifted penalty. For typical sources, use the [exact label proof for rough prices](RoughPriceHinge.md) with two changes. A carrier can use the constant score $u_0$ along with the sum of its labeled rough scores. In that case, require $U\ge u_0$ at the target carrier sites. The rough score alone will suffice for the first rare labels with a long quotient.

Here are the class counts and the effect of those changes. If the largest rough full power is rare, omit it, and use the other exact rough powers as a carrier. The initial score after dropping that power is at least $1+\Delta$ on the positive-excess sources, so the label's rough score plus $u_0$ is at least $1+\Delta$. If there are at least two rough rare powers and the largest rough power is common, omit that largest one and a rare power whenever the remaining score exceeds one, and use the other powers in a carrier with $u_0$. In both cases the omitted largest rough power is at least every retained power and the omitted rare threshold divides the quotient. For a carrier, the quotient length $X$ is at least $M^\alpha$. The condition $U\ge u_0$ selects at least $(\eta-\theta)X$ sites before the exact rough-power tests, which remove only $o(X)$. On the remaining sites the mean number of eligible rough bases for the random marking is $O_\alpha(1/\eta)$, by the unconditioned bound for the whole quotient. The carrier's expected count is at least $c_{\alpha,\eta}X$. Disjointness and the target penalty margin apply exactly as in the rough proof. The source load factor $\mu_R$ then pays both classes at cost $o(L_V)$.

For the remaining typical sources with at least two rough rare powers, write $r$ for their first rare full power with score $w$, and $W$ for the score of the largest full common power. Since deleting these two powers leaves score at most one, $w+W\ge1+\Delta$. The same first-rare label estimate as in the rough proof, using a common activation $q$ with score strictly above $1-w$, gives $(1-o(1))M/(rq)$ eligible targets. The other rare power ensures $M/(rq)\ge r$ and brings the initial factor $\mu_R$. Summing over the common witnesses uses at most a constant times $L_V$, because a site with $J$ such common predicates and first rare score $w$ has penalty at least $\Delta J$. This class costs $o(L_V)$ as well.

A positive-excess typical source must have a rough rare power, by (4), so the remaining sources each have just one such power, say $r$ of score $w$. Let $Q$ be their largest common full power of score $W$. Their excess is at most $(w+W-1)_+$ by (4). If $M/(rQ)<r$, omit the rare power and keep all common powers as a carrier, with $Q$ distinguished. The quotient is at least $r$, which is larger than all the nondistinguished carrier powers. The common score plus $u_0$ is at least $1+\Delta$. Thus the preceding conditional marking bound holds, as does the bound on multiplicities across distinguished powers. Each such power contributes a distinct positive rough base at an accepted target, whose penalty is at least $\Delta$. The omitted rare again gives the source factor $\mu_R$, so these sources cost $o(L_V)$.

For $M/(rQ)\ge r$, integrate the charge $(w+W-1)_+$ as in the rough proof, with one common activation witness per base and threshold. A witness $q$ has $M/(rq)\ge r$. In the target require also $U\le u_0$. This leaves at least $(1-\eta-\theta-o(1))M/(rq)$ sites after the first rare and common-base tests, since the condition alone loses a proportion at most $\eta+\theta$ in these quotients. Thus the source charge is at most a factor $1+O(\eta+\theta)+o(1)$ times the same target budget $\sum_p(w+f_p-1)_+$ over common bases. This uses only $U\le u_0$ targets. At each such target the sum is at most its penalty, and its first rare label is unique. Including the negligible classes, the typical sources use at most

$$ (1+O(\eta+\theta))\sum_{b\in I:\,U(b)\le u_0}(V(b)-1)_+ +o(L_V). \tag{5} $$

## Paying the exceptional sources

If an exceptional source has positive excess and the rough score after omitting its largest full rough power of value $W$ is greater than one, use the other rough full powers as a carrier. This time there is no smooth condition on its target cells and its rough score alone is at least $1+\Delta$. The omitted largest power ensures the carrier quotient $X$ is at least every carrier power and at least $M^\alpha$. All sources in that label require $U>u_0$ on the initial quotient. The smooth estimate shows this proportion is at most $\eta+\theta$. Thus these sources cost $O_{\alpha,\Delta}((\eta+\theta)L_V)$ by the unconditioned marking bound. The constant is independent of $\eta,\beta$.

The remaining positive-excess exceptional sources have $F-W\le1$ and at least two active rough powers, since $U\le1$. Their excess is at most $(U+W-1)_+$. For each such source charge this upper bound to its largest full rough base. For a fixed base $p$ and level $u\in(0,1]$, a source contributes to this charge at level $u$ if its score on $p$ is at least $u$ and $U>1-u$. Let $q$ be the first activation of $p$ at level $u$, when it exists. The other active rough factor is at least $M^\alpha$, so the complete smooth part of every charged source is at most $M/(qM^\alpha)$.

In the quotient by $q$, order the smooth witnesses $d\le M/(qM^\alpha)$ with $U(d)>\max(u_0,1-u)$. Assign each multiple to its first dividing witness. Every charged source is in this union by its complete smooth part. The quotient after division by $qd$ has length at least $M^\alpha+O(1)$, and avoidance of preceding witnesses is a divisor-closed condition. Relative smooth transfer compares each initial cell to its shifted cell with factor $1+O(\theta)$. The accepted targets have $U>u_0$, $U>1-u$ and their $p$-score is at least $u$. Exact valuation or common-status tests on $p$ are unnecessary, because the score on its base is nondecreasing. Summing over bases and integrating in $u$ uses at each exceptional target at most

$$ \sum_{p>M^\alpha}(U+f_p-1)_+\le (U+F-1)_+, $$

where the capped scalar $U\le1$ makes the last inequality hold. Consequently all exceptional sources use at most

$$ (1+O(\theta))\sum_{b\in I:\,U(b)>u_0}(V(b)-1)_+
 +O_{\alpha,\Delta}((\eta+\theta)L_V). \tag{6} $$

## Combining the bounds

The main target budgets of (5) and (6) are disjoint. For each fixed $\alpha$ and $\Delta$, choose $\eta$ so small that the contributions with the unconditioned marker constant times $\eta L_V$ are at most $\varepsilon n$, using $L_V\le2Bn$. Next choose $\beta$ small enough to make all required smooth estimates hold with $\theta$ sufficiently small in terms of $\alpha,\sigma,\eta,B,\varepsilon$. The first moment and relative estimates are uniform for these fixed constants. With finitely many bands the terms $o(L_V)$ are $o(n)$ for every choice of deleted band. The total bounded-score objective therefore satisfies

$$ \sum_{a\in A^\circ}(T(a)+F_{\rm original}(a))
 -\sum_{b\in I}(T(b)+F_{\rm original}(b)-1)_+
 \le 2|A^\circ|+O(\varepsilon n)+o(n), $$

where $F_{\rm original}$ is the retained rough score before grid rounding. This uses (1), (3) and the loss of at most $\varepsilon n$ from rounding $U_0$ and the rough scores. Restoring the erased band costs at most $\varepsilon n$ at the bounded sources, and its target penalty can only help. The removed high scores were at most $\rho L$, with $\rho B$ arbitrarily small and $L\le2Bn$. Taking $\varepsilon$ arbitrarily small proves the full capped inequality.

## Product covers

For the valuation linear program with site weights in $[0,1]$, the price on a site before capping is $W(v)=\sum_p z_p\min(v_p(v),K_p)$. The excess $W-S$ is a nonnegative linear combination of prime-power indicators. Also $(W-1)_+=(S-1)_++W-S$. Since the target interval has at least the initial multiple count for every prime power, the uncapped dual objective is at most the capped one. The fractional optimum is therefore bounded by $(2+o(1))n$. This reasoning also bounds the optimum for a subset of the inputs by twice its size plus $o(n)$, by using the original $n$ in the error estimates and its own size in the leading budget.

For $M\ge(n+1)^2$, use the [quadratic interval cover theorem](https://aixiv.science/abs/aixiv.261127.000002), adjoining $M$ if necessary to make the maximum equal to the interval length and omitting the input one if present. Below this threshold, first exclude the inputs with a prime above $8n$. Each has exactly one such prime, to exponent one. On the remaining inputs round a minimum-mass fractional vertex to integral weights. There are at most $\pi(8n)=o(n)$ fractional coordinates, by the valuation constraint count. For each excluded input pay its large prime with a target multiple, choosing distinct sites for repeated demands at the same prime. These assignments exist by the initial multiple counts and add at most one site per excluded input. Its remaining cofactor is less than $M/(8n)$ and can be assigned to a fresh multiple, since there are at least $8n$ choices and the total number of sites required is at most $2n+o(n)$. This costs at most two sites per excluded input and proves the product-cover bound.
