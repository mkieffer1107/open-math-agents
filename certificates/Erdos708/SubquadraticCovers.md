# Interval covers below quadratic length

Let $A\subseteq\{2,\ldots,M\}$ have $n$ elements and let $I$ be an interval of $M$ consecutive integers. Put $L=\sqrt M$ and $R=\max(1,n/L)$. Along every sequence with $n\to\infty$ and $\log R=o(\log\log n)$,

$$
\tau(A,I)\le 2n+o(n).
$$

The error is uniform in $A$ and the starting point of $I$. This includes $M\ge c n^2$ for any fixed $c>0$, and $M\ge n^2/\log\log n$. Wang introduced the divisor decomposition and weighted Hall argument for $M\ge16n^2$. Hu sharpened the threshold to $M\ge n^2$ with an additive constant. Here a single matching handles the two kinds of factors together. [Wang's paper, Appendix A](https://github.com/science-prince/erdos-708-interval-divisor-covers/blob/main/papers/main-paper/main.pdf) · [Hu's paper, Section 2](https://aixiv.science/pdf/aixiv.261127.000002v1.0.pdf)

## Factorization

An interval containing zero has a one-site cover. An entirely negative interval reflects to a positive interval, so assume $I$ is positive. Write $D=M^{2/3}$. Each input contributes at most two factors, using the following cases.

1. If $a$ has a prime divisor $p>L$, reserve $p$ for the end and include the cofactor $a/p<L$ in the matching. The exponent of $p$ in $a$ is one.
2. If all prime factors of $a$ are at most $L$ and $a=vw$ with $v,w\le L$, include $v,w$ in the matching.
3. Otherwise let $d$ be the least divisor of $a$ exceeding $L$, and include $d$ and $c=a/d<L$. In this case $L<d\le D$. To see the upper bound, start with the prime factors of $a$ and merge any two parts whose product is at most $D$. Three remaining parts would have product greater than $D^{3/2}=M$. Hence there are at most two parts, both at most $D$, and at least one exceeds $L$.

Ignore factors equal to one. Write $m_d$ for the multiplicity of factor $d$ in the matching. Each factor $d>L$ is composite, and its largest proper divisor $u_d=d/p_d$ is at most $L$, where $p_d$ is its smallest prime divisor. The cofactor $c$ of any input contributing this $d$ satisfies $c\ge u_d$. Indeed $a=u_d(p_dc)$, so $p_dc>L$ by case 3, and minimality of $d$ then gives $p_dc\ge d$. As the input integers are distinct, these cofactors are distinct for fixed $d$. Thus every active $d>L$ satisfies

$$
m_d\le \lfloor M/d\rfloor-u_d+1,
\qquad
\sqrt d\le u_d\le\lfloor M/d\rfloor.
$$

For every other active factor $e\ne d$ one has $\gcd(d,e)\le u_d$. This follows if $e\le L$. If $e>L$ it follows from the bound $L$ on the proper divisors of $e$. All matching factors have prime support at most $L$.

## A bound on matching deficits

For a set $T$ of distinct factor values, let $m(T)=\sum_{d\in T}m_d$ and let $U_I(T)$ be the union of their multiples in $I$. We bound the largest positive Hall deficit $m(T)-|U_I(T)|$. Whenever this is positive, $|U_I(T)|<2n$, and every $d\in T$ exceeds $M/(2n)\ge L/(2R)$, since a factor at most $M/(2n)$ already has $2n$ multiples.

For real $K\ge1$ let

$$
B(K,R)=\left\lceil 10^5(KR)^7\right\rceil.
$$

If $L\ge100K^2R$, any $T$ with positive deficit contains at most $B(K,R)$ factors at most $KL$. In fact, set $r=\lceil4KR\rceil$ and $G=100K^2R^3$. For each fixed $d\le KL$, there are at most $(KG)^2$ other $e\le KL$ having $\gcd(d,e)>L/G$, because both entries of the reduced ratio $e/d$ are at most $KG$. From more than $B(K,R)$ values we can therefore select $r$ whose pairwise GCDs are at most $L/G$. Each has at least $L/K-1$ multiples. By the lower bound $L/(2R)$ on the selected factors, each pair intersects in at most $L/(25K^2R)+1$ multiples. Bonferroni gives a union of size at least

$$
r(L/K-1)-\frac{r^2}{2}\left(\frac{L}{25K^2R}+1\right)
\ge 4RL-5KR-\frac{RL}{2}-\frac{25K^2R^2}{2}>2n.
$$

This contradicts the positive deficit.

Fix a positive integer $s$, set $K_0=1$, and for $0\le i<s$ set $K_{i+1}=\lceil128 B(K_i,R) R\rceil$. Fix a set $T$ with positive deficit. The $s$ bands $(K_iL,K_{i+1}L]$ are disjoint, so one band contributes multiplicity at most $2n/s$. For its index $i$, put $K=K_i$, $J=K_{i+1}$, $B=B(K,R)$ and

$$
E=T\cap[1,KL],\qquad F=T\cap(JL,\infty).
$$

Assume $L\ge100 K^2R$, $\sqrt L\ge8(B+1)$ and $M\ge64$. The bound just proved gives $|E|\le B$. On the initial interval $[1,M]$, each input contributing to $m(E)$ is in $U_{[1,M]}(E)$. Any input counted twice is the product of its two factors in $E$, so there are at most $B(B+1)/2$ such inputs. Inclusion-exclusion over $E$ shows that shifting the interval changes the size of this union by at most $2^B$, since the count of multiples of any positive integer changes by at most one. Consequently

$$
|U_I(E)|\ge m(E)-2^B-B(B+1)/2.
$$

We next match every occurrence of the factors in $F$ outside $U_I(E)$. For each $d\in F$ let $C'_d$ be its set of multiples in $I\setminus U_I(E)$ and $N'_d=|C'_d|$. Put $u=u_d$ and $q_d=\lfloor M/d\rfloor$. Every $e\in E$ has $e>L/(2R)$, and $\gcd(d,e)\le u$. Therefore the number of $d$-multiples removed by $U_I(E)$ is at most

$$
B\left(\frac{2Ru}{J}+1\right)\le u/64+B,
$$

using $d>JL$ and $J\ge128BR$. As $u\ge\sqrt L\ge8(B+1)$ and $u\le q_d$, this gives

$$
N'_d-m_d\ge 3u/4,\qquad
N'_d\ge q_d-u/4\ge M/(2d),\qquad N'_d\le 2M/d.
$$

For the middle inequality use $q_d\ge 3M/(4d)$, which follows from $M/d\ge M^{1/3}\ge4$. For distinct $d,e\in F$ the intersection of their remaining candidate sets has size at most $M\gcd(d,e)/(de)+1$. Furthermore $de\le uM$, since $d/u=p_d\le M^{1/3}$ and $e\le M^{2/3}$. Thus the weighted off-diagonal sum obeys

$$
\sum_{e\in F\setminus\{d\}}
\frac{m_e|C'_d\cap C'_e|}{N'_dN'_e}
\le 4\sum_{e\in F\setminus\{d\}}m_e\left(\frac{\gcd(d,e)}M+\frac{de}{M^2}\right)
\le\frac{8nu}{M}.
$$

Here $\sum_{e\in F}m_e\le n$ because each input contributes at most one factor exceeding $L$. The diagonal gap is $1-m_d/N'_d\ge 3ud/(8M)$, strictly larger than $8nu/M$ since $d>JL\ge128n$. For any nonempty subset $S\subseteq F$, define $f(b)=\sum_{d\in S}(m_d/N'_d)\mathbf 1_{C'_d}(b)$. The row bounds give $\sum_b f(b)^2\le\sum_{d\in S}m_d$, while $\sum_b f(b)=\sum_{d\in S}m_d$. Cauchy–Schwarz gives $|\bigcup_{d\in S}C'_d|\ge\sum_{d\in S}m_d$. Hall therefore matches all copies in $F$ to distinct sites outside $U_I(E)$.

Combining the disjoint site counts for $E$ and $F$ yields

$$
m(T)-|U_I(T)|\le 2n/s+2^B+B(B+1)/2.
$$

With $W=10^8 R$, the recurrence for $K_i$ gives $K_{i+1}\le W^8K_i^7$, so $K_i\le W^{2\cdot7^i}$ and $B(K_i,R)\le W^{21\cdot7^i}$. The hypothesis on $R$ lets us choose $s\to\infty$ slowly enough that $21\cdot7^s\log W\le\tfrac14\log\log n$. Every relevant $B$ is then at most $(\log n)^{1/4}$. As $L\ge n/R$, the size conditions used above hold for large $n$. The bound on the largest Hall deficit is $o(n)$.

## Paying omitted factors and reserved primes

Let $h$ be the largest nonnegative Hall deficit, $f$ the number of factor occurrences in the matching, and $t$ the number of reserved prime occurrences. We have $f+t\le2n$. Adding $h$ dummy neighbors adjacent to every factor occurrence gives an injection via Hall. A set attaining the deficit forces at least $h$ omissions, so exactly $h$ factor occurrences lack a real site. The $f-h$ chosen real sites pay every matched factor, with one distinct site per occurrence.

Put $H=\lfloor M/(3n)\rfloor$. For large $n$, $H\ge L/(4R)$ and $H^{3/2}>D$ because $L^{1/6}/(4R)^{3/2}\to\infty$. Each omitted factor $d\le D$ can be paid using at most two new sites. If its prime factors are all at most $H$, merge pairs with product at most $H$ until at most two parts remain. If it has a prime $p>H$, then it has only one such prime occurrence because $H^2>D$, and the cofactor is at most $H$. First pay every part at most $H$ on a distinct fresh multiple. There are at least $3n$ multiples of each such part and fewer than $3n$ sites used throughout this step, since the matching has at most $2n-h$ real sites and this step adds at most $2h=o(n)$. Among the primes at most $L$, any remaining unmet valuation is supported on the isolated prime occurrences. The product of $I$ is a multiple of $M!$ and thus of the target, so any such deficient prime has a fresh multiple. Each new site increases that valuation by at least one and at most one new site per isolated occurrence is needed. The still-reserved primes $p>L$ are excluded from this step.

For each reserved prime $p>L$, choose as many distinct $p$-multiples as its demand. There are sufficiently many because the distinct inputs divisible by $p$ lie in $[1,M]$. These sites can overlap each other across different primes and can overlap earlier choices, since every reserved prime is outside the support of the matched and repaired factors. Counting matching, repair and reserved sites gives at most $2n+h$, which proves the claim.
