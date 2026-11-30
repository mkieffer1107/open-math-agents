# The unrestricted leading coefficient is strictly below three

There is an absolute $\eta>0$ such that $g(n)\le(3-\eta+o(1))n$. This argument uses the coefficient-three Buchstab comparison and its strict margin when the cutoff prime has a fixed positive exponent relative to the interval length. It gives an existence result for $\eta$. [Unrestricted three-site comparison](ThreeSitesAllLengths.md) · [Coefficient two at vanishing input density](SparseTwoSites.md)

## The strict part of the Buchstab comparison

Let $S$ be the usual capped additive valuation score, with each prime's score in $[0,1]$ and only increments at powers at most $M$. Its reciprocal mass is $h$. Write

$$ U=\sum_{a=1}^M(S(a)-3)_+,\qquad L=\sum_{b\in I}(S(b)-1)_+. $$

Recall the coefficient-three comparison $U\le L+o(M)$ for bounded $h$. At threshold $t\ge0$, a source with $S(a)>3+t$ chooses its first crossing of $1+t$, ordering active factors by prime base. The label specifies the full powers in the prefix. Write $Q$ for the last base of the label, $D$ for the product of the specified powers and $X=M/D$, and use $u=\log X/\log Q$. The initial quotient has at least two distinct active prime bases greater than $Q$, so $u\ge2$. The target cell specifies the same first-crossing label by exact valuations and by excluding all earlier activations on the other bases at most $Q$.

In the quotient let $V$ be the product of the local densities of those exclusion tests. Factoring the source quotient into its $Q$-smooth and $Q$-rough parts gives the upper coefficient

$$ \max_{2\le v\le u} e^\gamma\left(\omega(v)-\frac1v\right) $$

for its source count divided by $XV$, up to $o(1)$ for bounded $u$. Here $\omega$ is Buchstab's function and $\gamma$ is Euler's constant. The target lower coefficient is $f(u)$, the dimension-one lower sieve function. With $F$ its upper counterpart and $\varrho$ Dickman's function, one has $F(v)+f(v)=2e^\gamma\omega(v)$ and $F(v)-f(v)=2e^\gamma\varrho(v-1)/v$. Therefore

$$ e^\gamma(\omega(v)-1/v)=f(v)-e^\gamma(1-\varrho(v-1))/v. $$

For $v>2$ this is strictly below $f(v)\le f(u)$. It is zero at $v=2$, where it remains strictly below $f(u)$ for $u>2$. Consequently for fixed $\beta,\delta>0$ the source count on $Q\ge M^\beta$, $u\ge2+\delta$ is at most $(1-\zeta)$ times the target count, with some $\zeta=\zeta(\beta,\delta)>0$ and sufficiently large $M$. This follows by continuity and compactness on $2+\delta\le u\le1/\beta$.

Suppose along a sequence that $L-U=o(M)$. Then for each fixed $\beta>0$, the integrated source count from labels with $Q>M^\beta$ is $o(M)$. To justify this implication, first restrict the selected source counts to $t$ in a fixed bounded range. The strict margin above multiplies their counts when $u\ge2+\delta$. The rest of the proof of the coefficient-three comparison has errors that can be made arbitrarily small multiples of $M$, independently of $\beta,\delta$. In detail, large $u$ uses upper and lower sieve functions tending to one, whereas small $Q$ with bounded $u$ costs at most an arbitrarily small smooth-number density. Labels with $u$ arbitrarily close to two use the close-prime bound. The full comparison can integrate over an arbitrarily large fixed threshold range, since the source tail beyond it is exponentially small in that range when $h$ is bounded. Thus the global inequality includes the positive strict-margin term for the chosen labels. Since $L-U=o(M)$, their integrated count is $o(M)$.

The omitted $2\le u<2+\delta$ labels with $Q>M^\beta$ have two distinct prime factors greater than $M^\beta$ whose ratio is less than $M^\delta$. The number of such initial integers is $O_\beta(\delta M)+o(M)$, by summing their reciprocal products and using Mertens' estimate. Take $\delta$ arbitrarily small on the fixed threshold range, then enlarge the range. This proves the claim. Equivalently, with $G=S_{p\le M^\beta}$ the small-prime score,

$$ \sum_{a\le M}\big((S(a)-3)_+-(G(a)-1)_+\big)_+=o(M). \tag{1} $$

Indeed the summand measures the thresholds where $S(a)>3+t$ but $G(a)\le1+t$, for which the first crossing ends above $M^\beta$.

## Ruling out equality at positive input density

Suppose there are instances with cover size $(3-o(1))n$. The sparse theorem allows a subsequence on which $n/M$ is bounded below. The fractional valuation selection program has an optimum vertex with at most $\pi(M)=o(n)$ fractional coordinates. Its optimum must also be at least $(3-o(1))n$, since rounding up adds at most this many sites. As in the capped dual argument, the target total of the excess of an uncapped price over its capped value is at least its initial total. Hence capped additive profiles can be chosen with

$$ \sum_{a\in A}S(a)-L\ge(3-o(1))n. \tag{2} $$

We may assume reciprocal mass $h\le1.1$. If $h\ge1.1$, scale the profiles down to mass $1.1$. The initial mean of $\min(S,3)$ is then at least $1.1-1.1^4/4!-o(1)>1$, since the fourth elementary symmetric polynomial bounds the excess above three. This follows by separate concavity and the Boolean cases, and its initial mean is bounded by $1.1^4/4!$ by multiple counts. At the original profiles this yields $U\le L-cM$ for a fixed $c>0$, contrary to (2). For bounded $h$, the truncated increments give $L=O(M)$ and the coefficient-three comparison and (2) imply $L-U=o(M)$.

Pass to a further subsequence with $L/M\to\lambda$. We have $\lambda>0$. If $L=o(M)$, take the highest-scoring $m=\lceil\sqrt{M(L+1)}\rceil$ sources in $A$. Then $m=o(M)$, $m\to\infty$ and $L=o(m)$. Their average source score is at least $3-o(1)$ by (2), contradicting the sparse capped dual bound at $m$ inputs.

Write $R=S-G$. The relative smooth interval estimates imply

$$ \left|\sum_{b\in I}(G(b)-1)_+-\sum_{a\le M}(G(a)-1)_+\right|\le \theta_\beta M+o(M), $$

where $\theta_\beta\to0$ as $\beta\downarrow0$. At each bounded threshold use the complement of a divisor-closed test. Integrate up to a fixed cutoff, then use the [weighted smooth tail bound](SmoothCoversAllLengths.md#weighted-tails-in-a-divisor-closed-cell) on both intervals and enlarge the cutoff. It applies because the smooth reciprocal mass is at most $1.1$. Put $L_G=\sum_I(G-1)_+$. Since $L_G\le L$, equation (1) and $L=U+o(M)$ give

$$ L-L_G\le\theta_\beta M+o(M),\qquad
 \sum_{a\le M}\big((G(a)-1)_+-(S(a)-3)_+\big)_+\le\theta_\beta M+o(M). \tag{3} $$

On the initial interval, the score obeys an exponential upper tail uniformly at these masses. Indeed the affine secant bound for $e^{2x}$ on $[0,1]$, followed by expanding on distinct bases and counting initial multiples, gives $M^{-1}\sum_{a\le M}e^{2S(a)}\le\exp((e^2-1)1.1)$. Since $U/M\to\lambda>0$, it follows that a positive proportion of initial sites satisfy $S>3+d$ and $S\le B$ for some fixed $d>0$ and $B<\infty$. These constants and the positive proportion can be chosen independently of $\beta$. By (1), all but $o(M)$ of these have $G>1+d/2$. On such a site, if $R<1$, its smooth excess exceeds its full excess above three by $2-R>1$. The second bound in (3) then excludes all but $\theta_\beta M+o(M)$ such sites. For small enough fixed $\beta$ we obtain

$$ \sum_{a\le M:\,G(a)>1+d/2} R(a)\ge c_0 M \tag{4} $$

for a constant $c_0>0$ independent of $\beta$.

## Transferring the missing rough mass

Expand $R$ into its nonnegative increments $b_q$ on prime powers $q$ with bases above $M^\beta$. For fixed $\gamma_0>0$, the initial contribution of powers $q>M^{1-\gamma_0}$ is at most

$$ M\bigl(\log(1/(1-\gamma_0))+o(1)\bigr) $$

by Mertens' estimate and the negligible reciprocal sum of higher powers in that range. Choose $\gamma_0$ so small that this is at most $c_0 M/4$ for large $M$. For each remaining $q$, division by $q$ preserves $G$ and leaves quotient intervals of length $M/q+O(1)\ge M^{\gamma_0}+O(1)$. Comparing the complement of the downset $G\le1+d/2$ in these quotients gives an error at most $\theta_{\beta,\gamma_0}M/q+O(1)$ per $q$, with $\theta_{\beta,\gamma_0}\to0$ as $\beta\downarrow0$ for fixed $\gamma_0$. Sum against $b_q$, using the bounds $\sum_q b_q/q=h$ and $\sum_q b_q\le\pi(M)$. From (4), for small enough fixed $\beta$ the target total of $R$ on $G>1+d/2$ is at least $c_0 M/2$.

On these target sites the difference between the full penalty and the smooth penalty is exactly $R$. This contradicts the first inequality of (3) when $\beta$ is sufficiently small. Thus no sequence of cover ratios tends to three. Together with the unrestricted coefficient-three upper bound, this proves a strictly smaller leading coefficient.
