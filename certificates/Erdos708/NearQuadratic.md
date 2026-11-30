# Interval-product covers at every length of quadratic exponent

Let $A$ be a set of $n$ distinct integers in $[2,M]$. Write $\tau(A,I)$ for the least number of elements of an interval $I$ of $M$ consecutive integers whose product is divisible by $\prod_{a\in A}a$. Put $R=\max(1,n/\sqrt M)$. If $n\to\infty$ and $\log R=o(\log n)$, then

$$\tau(A,I)\le (2+o(1))n$$

uniformly in $A$ and in the starting point of $I$. This applies whenever $M\ge n^{2-\eta_n}$ with $\eta_n\to0$. For example, $M\ge n^2\exp(-\log n/\log\log n)$ suffices. A fixed power such as $M=n^{3/2}$ remains outside the theorem.

We use the factorization, packing estimate and matching of [Interval covers below quadratic length](SubquadraticCovers.md), which build on work of Wang and Hu. The additional argument compares the proportion of quotients avoiding a set of small divisors in an initial interval with the proportion in an arbitrary shifted interval. Its error is relative to the proportion being compared. [Wang, Appendix A](https://github.com/science-prince/erdos-708-interval-divisor-covers/blob/main/papers/main-paper/main.pdf) · [Hu, Section 2](https://aixiv.science/abs/aixiv.261127.000002)

## Comparing sets closed under taking divisors

Let $\ell\to\infty$, $P\ge2$, and $\log P=o(\log\ell)$. For a positive integer $v$, let $s_P(v)$ be its largest divisor supported on primes at most $P$. Let $\mathcal D$ be any set of such smooth integers closed under taking divisors. Define

$$V=\prod_{p\le P}(1-1/p),\qquad \mu=V\sum_{d\in\mathcal D}\frac1d,\qquad S=\{v:s_P(v)\in\mathcal D\}.$$

For every interval $J$ of $\ell$ positive integers,

$$ |S\cap J|\ge(1-o(1))\mu\ell,\qquad |S\cap[1,\ell]|\le(1+o(1))\mu\ell. \tag{1} $$

The errors are uniform in $J$ and $\mathcal D$. An empty $\mathcal D$ gives equality. Otherwise $1\in\mathcal D$ and $1\ge\mu\ge V\asymp 1/\log(2P)$ by Mertens' theorem.

First consider smooth $d\le Y=\ell^{1/4}$. The condition $s_P(v)=d$ asks that $d\mid v$ and that $v/d$ be coprime to the product of the primes at most $P$. Its count in $J$ is

$$ (1+o(1))\frac{\ell V}{d}, \tag{2} $$

uniformly in this range of $d$ and in $J$. Indeed the interval of quotients has length $X=\ell/d+O(1)\gg\ell^{3/4}$. The fundamental lemma of sieve theory bounds the relative sieve error by $O(u^{-u/2})$ and the absolute remainder by $O(X^{3/4+o(1)})$, with $u=\log X/\log P\to\infty$. The remainder is $o(XV)$ since $V\gg 1/\log(2P)$. The same estimate holds in the initial interval. [Fundamental lemma for intervals, Theorem 1.4.2](https://dms.umontreal.ca/~andrew/PDF/Book.To1.4.pdf)

The Euler-product distribution puts mass $V/d$ on each $P$-smooth $d$. In this distribution the contribution from $d\in\mathcal D$ with $d>Y$ is $o(\mu)$. In fact downward closure gives

$$V\sum_{d\in\mathcal D}\frac{\log d}{d}
\le \mu \sum_{p\le P}\frac{\log p}{p-1}\ll \mu\log(2P).$$

For each prime power $p^k\mid d$ use $d/p^k\in\mathcal D$, then sum the geometric series. The prime sum bound follows by partial summation from Chebyshev's estimate. Division by $\log Y$ bounds the tail. Summing (2) over $d\le Y$ in $\mathcal D$ proves the lower bound in (1).

For the upper bound we also need the tail on $[1,\ell]$. Write $N(t)=|S\cap[1,t]|$. For all $t\ge P$ one has the uniform bound

$$ N(t)\ll t\mu. \tag{3} $$

To see this, $S$ itself is closed under divisors, so

$$\sum_{v\le t,\ v\in S}\log v
\le \sum_{w\le t,\ w\in S}\sum_{p^k\le t/w}\log p
\ll t\sum_{w\le t,\ w\in S}\frac1w.$$

The last step uses Chebyshev's bound for the sum of the von Mangoldt function. Splitting $w$ into its smooth and rough parts bounds the last reciprocal sum by

$$\Big(\sum_{d\in\mathcal D}\frac1d\Big)\prod_{P<p\le t}(1-1/p)^{-1}
=\mu\prod_{p\le t}(1-1/p)^{-1}\ll\mu\log(2t).$$

Each term with $v>\sqrt t$ has $\log v\ge(\log t)/2$. The at most $\sqrt t$ smaller terms are $O(t\mu)$ since $\mu\gg 1/\log(2P)$ and $P\le t$. This proves (3).

Now apply downward closure to the smooth part alone:

$$\sum_{v\le\ell,\ v\in S}\log s_P(v)
\le\sum_{p\le P}\log p\sum_{k\ge1,\ p^k\le\ell} N(\ell/p^k)
\ll \ell\mu\log(2P)+\sqrt\ell\sum_{p\le P}2\log p.$$

For $p^k\le\sqrt\ell$ use (3), since $P\le\sqrt\ell$ for large $\ell$. For larger powers use $N(t)\le t$ and sum the geometric tail. The last term is $O(\sqrt\ell\,P)=o(\ell\mu)$. After division by $\log Y$, the number of $v\in S\cap[1,\ell]$ with $s_P(v)>Y$ is $o(\ell\mu)$. Summing (2) for the other $v$ proves the upper bound in (1).

## Application to the interval-product problem

An interval containing zero has a one-element cover, and a negative interval can be reflected. Assume henceforth that $I$ is positive. Use $L=\sqrt M$, $R$, the factor multiplicities $m_d$ and the Hall witness $T$ of the [divisor matching proof](SubquadraticCovers.md). Choose $s\to\infty$ sufficiently slowly that $7^s\log(10^8R)=o(\log n)$. The bounds on the band endpoints $K_i$ and cardinalities $B(K_i,R)$ in that proof give $K_s=n^{o(1)}$ and $B_*=B(K_s,R)=n^{o(1)}$. Set $P=B_*^3\lceil(1+\log n)^2\rceil$. Thus $P=n^{o(1)}$. Since $L\ge n/R$, all size conditions for the packing bound, far-factor matching and final repair hold.

Consider any $T$ with positive Hall deficit. In the selected band construction write $E$ for its near factor values, $|E|\le B_*$. Order $E$ arbitrarily. For each $d\in E$, count the multiples of $d$ assigned to it as the first factor value dividing the site. The corresponding quotients avoid the integers $q=e/\gcd(d,e)$ for all preceding $e$. In $[1,M]$ the quotient interval is $[1,\ell_d]$, with $\ell_d=\lfloor M/d\rfloor$. In $I$ we can restrict to $\ell_d$ consecutive quotients. The positive deficit and near-factor bound give $\sqrt n\le\ell_d\le2n$ for large $n$.

Temporarily retain just the tests $q\le P$. Avoiding them is a divisor-closed condition on $s_P(v)$, including the empty set if a test is $q=1$. By (1) its count in the shifted quotient interval is at least $1-o(1)$ times its count in the initial interval, uniformly over all cells. Imposing the larger $q$ again costs at most $B_*(2n/P+1)$ sites per shifted cell. The initial cell passing all tests is contained in its relaxed cell. Summing the disjoint first-divisor counts therefore gives

$$|U_I(E)|\ge(1-o(1))|U_{[1,M]}(E)|-B_*^2(2n/P+1)
\ge(1-o(1))m(E)-o(n).$$

Here $U$ denotes the union of multiples. The second inequality uses $m(E)\le |U_{[1,M]}(E)|+B_*(B_*+1)/2$ from distinctness of the inputs. Since $m(E)\le2n$, we have lost $o(n)$ sites. The band between the near and far values has multiplicity at most $2n/s=o(n)$. The far values admit a matching outside $U_I(E)$ by the weighted row estimates. Thus every Hall deficit is $o(n)$, uniformly in the instance. The repair of the missing factors and the final assignment of the reserved primes in the divisor matching proof give $\tau(A,I)\le2n+o(n)$.
