# Comparing unions of multiples below quadratic length

Let $A\subseteq\{2,\ldots,M\}$ have $n$ elements, and let $I$ be an interval of $M$ consecutive integers. Put $L=\sqrt M$, $R=\max(1,n/L)$, $V=\log n$ and $S=\sqrt{V\log V}$. Along every sequence with $n\to\infty$ and $\log R=o(S)$,

$$
\tau(A,I)\le2n+o(n),
$$

uniformly in $A$ and the interval shift. In particular the bound holds for $M\ge n^2\exp(-\sqrt{\log n})$. The [divisor matching proof](SubquadraticCovers.md) gives this extension once its inclusion-exclusion estimate on the union of multiples of the bounded factors is replaced by the estimate below.

## Smooth parts in quotient intervals

For $P\ge2$ let $s_P(x)$ be the largest divisor of the positive integer $x$ whose prime divisors are at most $P$. Suppose $P=P(n)$ satisfies $U=\log P=o(S)$. For some absolute $c>0$ the bound $\varepsilon_n=\exp(-cS)$ has the following property for all sufficiently large $n$. For any two intervals $J,J'$ of $\ell$ consecutive positive integers with $\sqrt n\le\ell\le2n$ and any function $\Phi$ on the $P$-smooth integers with values in $[0,1]$,

$$
\left|\sum_{x\in J}\Phi(s_P(x))-\sum_{x\in J'}\Phi(s_P(x))\right|\le\ell\varepsilon_n.
$$

The size threshold for $n$ can depend on the sequence $P(n)$ and is uniform in $\ell,J,J',\Phi$.

Put $Y=\lfloor\ell^{1/4}\rfloor$. For large $n$ we have $P<Y$. If $s_P(x)>Y$, some divisor $d$ of $s_P(x)$ lies in $(Y/P,Y]$. This follows by multiplying its prime factors one at a time and stopping as soon as the running product exceeds $Y$. Thus in any interval of length $\ell$ the number of such $x$ is at most

$$
Y+\ell\sum_{\substack{d>Y/P\\ d\text{ is }P\text{-smooth}}}\frac1d.
$$

For the prime harmonic sum, put $t=1+1/U$. Since $p^{-t}\ge e^{-1}/p$ for $p\le P$, the Euler product and integral estimate for $\zeta(t)$ give

$$
\sum_{p\le P}\frac1p\le e\sum_{p\le P}p^{-t}\le e\log\zeta(t)\le e\log(1+U).
$$

Put $\delta=\min(1/4,\log V/(4U))$. Then

$$
\sum_{\substack{d>Y/P\\ d\text{ is }P\text{-smooth}}}\frac1d
\le (Y/P)^{-\delta}\prod_{p\le P}(1-p^{-1+\delta})^{-1}
\le \exp\bigl(-\delta\log(Y/P)+O(V^{1/4}\log(1+U))\bigr).
$$

The last bound uses $p^\delta\le V^{1/4}$ and $p^{-1+\delta}\le2^{-3/4}$. Its positive exponent term is $o(S)$. Since $\log(Y/P)\gg V$, the ratio $\delta\log(Y/P)/S$ tends to infinity, using $V/S\to\infty$ and $V\log V/(US)=S/U\to\infty$. This bounds the tail by $\exp(-cS)$ for every fixed $c>0$ and large $n$, uniformly in $\ell$.

For a $P$-smooth $d\le Y$, the count $N_d(J)$ of $x\in J$ with $s_P(x)=d$ is the count with $d\mid x$ and no prime at most $P$ dividing $x/d$. Choose an even integer $k=\sqrt{V/\log V}+O(1)$. Bonferroni with orders $k$ and $k+1$ bounds this count above and below by sums of counts of multiples of $d\prod_{p\in Q}p$, where $Q$ ranges over sets of at most $k+1$ small primes. Each count differs from $\ell/(d\prod_{p\in Q}p)$ by at most one. The analogous two sums in independent Bernoulli probabilities with means $1/p$ bound $\prod_{p\le P}(1-1/p)$, and they differ by the elementary symmetric sum of order $k+1$. Put $C=e\log(1+U)$. The prime harmonic bound gives

$$
\left|N_d(J)-\frac\ell d\prod_{p\le P}(1-1/p)\right|
\le (P+1)^{k+1}+\frac\ell d\frac{C^{k+1}}{(k+1)!}.
$$

We have $(k+1)\log(P+1)=o(V)$, so the sum of the first term over $d\le Y$ is $Y\exp(o(V))$. Dividing this by $\ell$ gives at most $n^{-3/8+o(1)}$. The sum of the second terms divided by $\ell$ is at most

$$
(1+\log Y)\left(\frac{eC}{k+1}\right)^{k+1}
\le\exp\bigl(- (1/2+o(1))S\bigr),
$$

using $\log C=O(\log\log V)$ as an upper bound and $\log(k+1)=(1/2+o(1))\log V$. Use these estimates in $J$ and $J'$, and add the counts for $s_P(x)>Y$. This proves the claimed bound for every $\Phi$.

## Applying the comparison to the matching proof

Use the decomposition, multiplicities $m_d$, and Hall witness $T$ of the [divisor matching proof](SubquadraticCovers.md). In particular $d>M/(2n)$ for every $d\in T$. Choose $s\to\infty$ slowly enough that

$$
21\cdot7^s\log(10^8R)=o(S).
$$

Use the same $K_0,\ldots,K_s$ and $B(K,R)$ as in that proof. Put $B_*=B(K_s,R)$ and $P=B_*^3\lceil(1+\log n)^2\rceil$. The recurrence bound in the matching proof gives $\log B_*=o(S)$, so the smooth-part estimate applies. The same size conditions for the bound $|E|\le B(K,R)$ and for matching the far factors outside $U_I(E)$ continue to hold. Indeed $L\ge n/R$, and $K_s,B_*,R$ are all $n^{o(1)}$.

Fix an order on the set $E$ of factors at most $KL$ in the selected band argument. The union of multiples can be counted by assigning each site to its first divisor $d\in E$. On the multiples of $d$ this means counting quotients $x$ that avoid the preceding moduli

$$
q_{e,d}=e/\gcd(e,d),\qquad e\text{ preceding }d.
$$

The initial quotient interval is $[1,\ell_d]$, where $\ell_d=\lfloor M/d\rfloor$. The quotient interval for $I$ contains an interval of length $\ell_d$. The factor bounds give $\sqrt n\le\ell_d\le 2n$ for large $n$, since $d\le KL$ and $d>M/(2n)$.

Temporarily omit the avoidance conditions with $q_{e,d}>P$. The remaining conditions depend only on $s_P(x)$, so their count in an interval of length $\ell_d$ differs from the initial count by at most $\ell_d\varepsilon_n$. Reinstating an omitted condition loses at most $2n/P+1$ sites from the quotient interval of length $\ell_d$. The initial count with the omitted conditions is an upper bound for the original initial count. Summing over $d$ therefore gives

$$
|U_I(E)|\ge |U_{[1,M]}(E)|-2n B_*\varepsilon_n-B_*^2(2n/P+1)
= |U_{[1,M]}(E)|-o(n).
$$

By the distinctness argument in the matching proof, $m(E)\le |U_{[1,M]}(E)|+B_*(B_*+1)/2$. Consequently $|U_I(E)|\ge m(E)-o(n)$. The middle band still has total multiplicity at most $2n/s=o(n)$, and the far factors have an injection outside $U_I(E)$. The largest Hall deficit is therefore $o(n)$. The same omitted-factor repair applies because $L^{1/6}/(4R)^{3/2}\to\infty$. This proves the stated cover bound.
