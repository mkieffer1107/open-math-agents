# Coefficient two for small prime factors at every interval length

For every $\varepsilon>0$ there is a fixed $\beta>0$ with the following property. For every set $A$ of $n$ distinct positive integers at most $M$, every interval of $M$ consecutive integers contains a set of at most $(2+\varepsilon+o(1))n$ sites whose product pays the valuations of $\prod_{a\in A}a$ at every prime at most $M^\beta$. The error is uniform in the interval and in $A$ as $n\to\infty$. In particular, for inputs with all prime factors at most $M^{o(1)}$ the full cover costs $2n+o(n)$, with no condition on $M/n$. This extends the polynomial cutoff in the [sparse smooth theorem](SmallPrimeDualTransfer.md) to every density.

## Weighted tails in a divisor-closed cell

Take $P\ge2$ with $P\le\ell^b$ for a sufficiently small absolute $b>0$. For each prime $p\le P$ let $f_p$ be a nondecreasing function of the exponent, with $f_p(0)=0$ and $0\le f_p\le1$, and let $a_{p,k}=f_p(k)-f_p(k-1)$. Assume the reciprocal mass $h=\sum_{p,k}a_{p,k}/p^k$ is at most $3/2$. Put $S(v)=\sum_{p\le P} f_p(v_p(v))$. For a divisor-closed set $D$ of $P$-smooth integers define $\mu=V(P)\sum_{d\in D}d^{-1}$ as in the [two-sided interval estimate](ShiftedSmoothDownsets.md). For every interval $J$ of $\ell$ positive integers and every $H\ge1$ we have

$$ \sum_{v\in J:\,s_P(v)\in D,\ S(v)>H} S(v)\ll\mu\ell\left(e^{-H}+e^{-c\log\ell/\log P}+o(1)\right). \tag{1} $$

The constants and the $o(1)$ are uniform in $J,D,H$ and the profile. An empty $D$ gives zero.

For $s_P(v)\le\ell^{1/4}$, count each exact smooth part by the interval sieve. Its count is at most a constant times its model probability multiplied by $\ell$. In the independent exponent model the mean of $S$ is $h$, and

$$ \mathbb E e^{2S}\le\prod_{p\le P}\big(1+(e^2-1)\mathbb E f_p\big)\le\exp((e^2-1)h). $$

This uses the secant bound for $e^{2x}$ on $[0,1]$. The factor $S\mathbf 1_{S>H}$ is bounded above by $e^{2S-H}$, an increasing function of the exponents. Harris's inequality bounds the model expectation on $D$ by $\mu$ times its unconditional expectation. This proves the first term of (1) on the exact small parts.

For $s_P(v)>\ell^{1/4}$ expand $S(v)$ into its nonnegative prime-power increments. For $q=p^k\le\ell^{1/8}$, divide the multiples of $q$ by $q$. Their interval has length $t=\ell/q+O(1)\gg\ell^{7/8}$, and their smooth parts must lie in the divisor-closed set $D_q=\{d:qd\in D\}$, with model measure at most $\mu$. The lower bound on the original smooth part gives $s_P(v/q)>\ell^{1/4}/q\ge\ell^{1/8}>t^{1/9}$ for large $\ell$, using $t\le\ell/q+1\le\ell+1$. The stopped-label bound in the [two-sided estimate](ShiftedSmoothDownsets.md) works with stop threshold $t^{1/9}$ and bounds this count by

$$ O\left(\mu\frac{\ell}{q}\left[e^{-c\log\ell/\log P}+o(1)\right]\right). $$

Sum this against $a_{p,k}$, using $h\le3/2$. For $q>\ell^{1/8}$, the count of its multiples is at most $\ell/q+1$. The weighted sum of these crude upper bounds is at most $(\ell^{7/8}+1)\pi(P)$, since the increments at each prime sum to at most one. This is $o(\mu\ell)$ for $b<1/8$, using $\mu\ge V(P)$. This also proves (1) on the large smooth parts.

## Charging very high scores to the target penalty

Take $P=M^\beta$ and assume the interval $I$ is positive. From now on use subadditive capped scores $f_p(e)=\min(1,z_p\min(e,K_p))$, where $z_p\ge0$ and $K_p=\lfloor\log M/\log p\rfloor$. They satisfy $S(uv)\le S(u)+S(v)$ for all positive $u,v$. Put $L=\sum_{v\in I}(S(v)-1)_+$.

If $h\ge3/2$, scale the capped profiles down to exactly this reciprocal mass. For the scaled profile $S_0$, the average over $[1,M]$ satisfies $\mathbb E_0 S_0\ge3/2-o(1)$ because the total floor loss is at most $\pi(P)/M$. Pairwise coprimality gives $\mathbb E_0 S_0^2\le3/2+(3/2)^2$: the squares of the individual contributions are at most their first powers, and the cross terms are bounded by multiplying the reciprocal masses. The inequality $(x-2)_+\le x^2/8$ now gives

$$ \mathbb E_0\min(S,2)\ge\mathbb E_0\min(S_0,2)\ge\frac32-\frac{15}{32}-o(1)>1. $$

The interval has at least the initial number of multiples of every prime power, so $L\ge\sum_{a\le M}S(a)-M\ge\sum_{a\le M}(S(a)-2)_+$. Hence $\sum_{a\in A}S(a)-L\le2n$ in this case.

Assume now $h<3/2$. Fix $\zeta=1/4$ and consider the family of all divisibility-minimal $P$-smooth integers $d\le M^{3/4}$ with $S(d)>1+\zeta$. Every integer $a\le M$ with $S(a)>B$, for $B\ge4$, has a divisor in this family. Indeed, start with its smooth part. If a full prime power exceeds $M^{3/4}$, delete it. Its complement is less than $M^{1/4}$ and has score greater than $B-1\ge3$. Otherwise merge full prime-power parts while their product is at most $M^{3/4}$. Three remaining parts would have product greater than $M$, so there are at most two. At least one of them has score greater than $1+\zeta$. Any qualifying divisor has a divisibility-minimal qualifying divisor. For each member $d$ of the family, deleting a full power shows that $S(d)\le2+\zeta$.

Order the family, and assign a site in its union to the first dividing $d$. In the cell for $d$, the quotient by $d$ avoids the smooth moduli $e/\gcd(d,e)$ of preceding $e$. Its smooth part thus lies in a divisor-closed set $D_d$ of model measure $\mu_d$. The initial quotient interval has length $\ell_d=\lfloor M/d\rfloor\ge M^{1/4}/2$. The shifted quotients contain an interval of that length. The two-sided interval estimate counts at least $(1-o_\beta(1)-o(1))\mu_d\ell_d$ target sites in the cell, where $o_\beta(1)$ tends to zero as $\beta\downarrow0$. Each target site contributes at least $\zeta$ to $L$.

For an initial site $a$ in this cell with $S(a)>B$, subadditivity gives $S(a/d)>B-(2+\zeta)$ and $S(a)\le S(a/d)+2+\zeta$. Since $B\ge4$, the latter is bounded by a constant times $S(a/d)$. Apply (1) in the initial quotient cell and sum the disjoint cells. It follows that

$$ \sum_{a\le M:S(a)>B} S(a)\le\rho L,
\qquad \rho\ll e^{-c_0B}+e^{-c_1/\beta}+o(1), \tag{2} $$

for absolute positive $c_0,c_1$, after taking $\beta$ sufficiently small. This estimate uses the target penalty and is independent of the density of $A$.

## Charging the remaining scores

Choose $\gamma=1/(8(B+1))$. If $S(a)\le B$, the smooth part of $a$ has a divisor at most $M^{1-\gamma}$ with score at least $S(a)-1$. This is the shortening argument of the [sparse smooth proof](SmallPrimeDualTransfer.md). If the smooth part is too large, either remove one full power of size at least $M^\gamma$, or form disjoint blocks of sizes from $M^\gamma$ to $M^{2\gamma}$ and remove one of score at most one. The latter exists since there are more than $B$ blocks and their scores sum to at most $B$.

For each $t\ge0$ compare the union of multiples of smooth divisors at most $M^{1-\gamma}$ with score greater than $1+t$. In each first-divisor cell the downward-set estimate gives the shifted count at least $1-\theta$ times the initial count, where $\theta=O(e^{-c\gamma/\beta})+o(1)$. The initial union contains all $a\in A$ with $2+t<S(a)\le B$, and the shifted union only contains sites with $S>1+t$. Integrating the counts therefore gives

$$ L\ge(1-\theta)T,\qquad T=\sum_{a\in A:S(a)\le B}(S(a)-2)_+. $$

Together with (2), this yields

$$ \sum_{a\in A}S(a)-L\le2n+T-(1-\rho)L\le2n+(\theta+\rho)Bn. $$

First take $B$ large enough that $B e^{-c_0B}$ is small, then take $\beta$ small enough in terms of $B$. The last term is at most $(\varepsilon+o(1))n$.

## Transferring and rounding the prices

A zero site covers every demand, and a negative interval can be reflected. If $n\le\sqrt M$, use the [near-quadratic bound](NearQuadratic.md) for the entire products. Otherwise $P<\sqrt M<n$ for small $\beta$.

For each $p\le P$ impose the aggregate valuation demand of $A$ on fractional sites of cap one, counting each target valuation at most $K_p$. The whole interval is feasible by its prime-power multiple counts. The dual prices have weight $W(v)=\sum_{p\le P}z_p\min(v_p(v),K_p)$, with $z_p\ge0$. For the capped score $S$ above set $E=W-S$. The identity $(W-1)_+=(S-1)_++E$ holds, and $\sum_{v\in I}E(v)\ge\sum_{a\in A}E(a)$ because $E$ is a nonnegative linear combination of prime-power indicators. The dual optimum is therefore at most $(2+\varepsilon+o(1))n$ by the capped argument. Rounding up an optimum vertex costs at most $\pi(P)=o(n)$, since there is one valuation row per prime. This pays all requested prime valuations and proves the theorem.
