# Interval covers for inputs with few prime factors

Write $\Omega(a)$ for the number of prime factors of $a$, counted with multiplicity. Let $A\subseteq\{2,\ldots,M\}$ have $n$ elements and $I$ be an interval of $M$ consecutive integers. If $\Omega(a)$ is bounded by a fixed constant for every $a\in A$, then

$$
\tau(A,I)\le2n+o(n)
$$

uniformly as $n\to\infty$. The result also holds for the growing bound $\Omega(a)\le c\log\log M$ for any fixed $c<1/(3\log 2)$. The prime factors can occur at arbitrary scales. The proof uses the square-root scale of Hu's decomposition and counts only overlaps that share a prime. [Hu, Section 2](https://aixiv.science/pdf/aixiv.261127.000002v1.0.pdf)

## Factor pairs and overlapping multiples

It suffices to work with positive intervals. If an input has a prime factor $p>\sqrt M$, reserve $p$ and keep its cofactor as a single factor. The cofactor is below $\sqrt M$, and the exponent of $p$ is one. For all other inputs, write $a=de$ with $d\ge e$ and choose the pair minimizing $d$. In particular $d\le M^{2/3}$. To see this, merge prime factors two at a time whenever their product is at most $M^{2/3}$. All starting prime factors fit. Three remaining factors would have their three pairwise products exceeding $M^{2/3}$, forcing their product above $M$. So a factorization with both factors at most $M^{2/3}$ exists.

For every prime $p\mid d$, the minimality of $d$ implies $ep\ge d$. Otherwise replacing $(d,e)$ by $(d/p,ep)$ decreases the largest factor. Hence $d^2\le Mp$. The smaller factor satisfies $e^2\le M$. Including the retained cofactors of inputs with a reserved prime, every retained factor $d$ therefore obeys

$$
d\le M^{2/3},\qquad d^2\le Mp\quad\text{for every prime }p\mid d.
$$

Ignore factor one and let $m_d$ be the multiplicity of each retained value $d$. There are at most $2n$ retained factors, and the retained factors plus the reserved prime occurrences number at most $2n$. All retained factors have prime support at most $\sqrt M$.

Let $C_d$ be the set of multiples of $d$ in $I$ and $N_d=|C_d|$. For distinct $d,e$ with $\gcd(d,e)>1$, a shared prime $p$ gives $de\le Mp\le M\gcd(d,e)$. Thus

$$
N_d\ge(1-M^{-1/3})M/d,
\qquad
|C_d\cap C_e|\le M\gcd(d,e)/(de)+1\le2M\gcd(d,e)/(de).
$$

This last bound is needed only when the factors share a prime. Two coprime factors assigned to the same site both divide that site in product.

## A small expected number of shared-prime overlaps

Let $F_K(X)$ count positive integers at most $X$ with $\Omega\le K$, where $K$ bounds the input values of $\Omega$. For a positive integer $g$ set $m(g)=\sum_{d:g\mid d}m_d$. A retained factor divisible by $g$ comes from an input divisible by $g$, and an input contributes at most two factors. Distinctness therefore gives

$$
m(g)\le 2F_{K-\Omega(g)}(M/g).
$$

For fixed $K$, $F_K(X)=o(X)$. One elementary proof counts the number of the first $r$ primes that divide a uniformly chosen integer in $[1,X]$. As $X\to\infty$ for fixed $r$, this count has mean $S_r=\sum_{p\text{ among first }r}1/p$ and variance at most $S_r+o(1)$. This follows by counting multiples of primes and of pairs of distinct primes. By Chebyshev's inequality the limiting proportion with count at most $K$ is at most $S_r/(S_r-K)^2$ when $S_r>K$. Letting $r$ grow proves zero density, since the prime harmonic sum diverges.

For every retained $d$ its divisors $g$ satisfy $M/g\ge M^{1/3}$, and $d$ has at most $2^K$ divisors. Expanding the greatest common divisor by $v=\sum_{g\mid v}\varphi(g)$ gives

$$
\sum_e\frac{m_e\gcd(d,e)}{M}
=\sum_{g\mid d}\frac{\varphi(g)m(g)}{M}=o(1)
$$

uniformly in $d$ for fixed $K$. In particular $m_dd/M=o(1)$, so there are at least $m_d$ multiples of $d$ in the interval for large $M$.

Within each group of equal factors $d$, assign its members to distinct elements of $C_d$ uniformly at random, independently across factor values. For distinct factor values $d,e$, a specified pair of occurrences goes to the same site with probability $|C_d\cap C_e|/(N_dN_e)$. The expected number of pairs assigned to the same site and sharing a prime is at most

$$
O\left(\sum_d m_d\sum_e\frac{m_e\gcd(d,e)}M\right)=o(n),
$$

by the previous bounds. There is thus an assignment with $o(n)$ such pairs. Delete one endpoint for each of the pairs. The remaining factors assigned to a common site are pairwise coprime, so their product divides the site. The union of these sites pays all the surviving factors, and at most $o(n)$ factors have been deleted.

For each reserved prime use distinct multiples for its occurrences, which exist because the corresponding inputs are distinct. Different reserved primes can share sites, and they can share the sites already selected because their supports are disjoint from the retained-factor demands. For a remaining deficient prime, a fresh multiple exists because $M!$ divides the product of the whole interval. At most $K$ missing valuation units come from each deleted factor. The selected sites, the reserved-prime sites and the final repair sites therefore total at most $2n+o(n)$ for fixed $K$. Intervals containing zero have a one-site cover. Negative intervals reflect to positive ones.

## A growing bound on the number of factors

Fix $0<z<1$. The relative smooth-part estimate used in the [near-quadratic proof](NearQuadratic.md) gives, uniformly for $X\in[M^{1/3},M]$ and $l\ge0$,

$$
F_l(X)/X\ll_z z^{-l}(\log M)^{z-1+o(1)}.
$$

For clarity, take $P=X^{1/(\log\log X)^2}$ and consider the downward-closed set of $P$-smooth parts with at most $l$ prime factors. The estimate bounds its initial proportion by $1+o(1)$ times its Euler-product probability. Under that model the expectation of $z^{\Omega}$ is $\prod_{p\le P}(1-1/p)/(1-z/p)\ll_z(\log P)^{z-1}$ by Mertens' theorem. Markov's inequality gives the claimed bound, since the event $\Omega(a)\le l$ implies the same bound for its smooth part. The errors are uniform in $l$ and $X$ in the given range.

Use this estimate in $m(g)$ before summing over divisors of a retained factor. The row bound becomes

$$
\sum_e\frac{m_e\gcd(d,e)}M
\ll_z (\log M)^{z-1+o(1)}z^{-K}\sum_{g\mid d}z^{\Omega(g)}
\le (\log M)^{z-1+o(1)}O_z\left((1+1/z)^K\right).
$$

Here $\sum_{g\mid d}z^{\Omega(g)}\le(1+z)^{\Omega(d)}$, by applying the binomial formula at each prime. At $z=1/3$ and $K\le c\log\log M$ with $c<1/(3\log 2)$ the row is bounded by a negative power of $\log M$. The same averaging argument has a correspondingly small relative deletion count, so even the factor $K=O(\log\log M)$ in the repairs costs $o(n)$ sites.
