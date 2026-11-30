# A second-order bound for products of a fixed number of primes

Let $A$ be a set of $n$ distinct integers, each with exactly $k\ge2$ prime factors counted with multiplicity. Put $M=\max A$, let $P$ be the largest prime factor, and let $\tau(A,I)$ be the minimum size of a subset of an interval $I$ of $M$ consecutive integers whose product is divisible by $\prod A$. Define

$$
h_k(n)=\min\{h\ge1:\ \tbinom{h+k-1}{k}\ge n\}.
$$

**Theorem 1.** For each fixed $k$ there are constants $C_k,P_k$ such that $P\ge P_k$ and $M\ge C_kP^k/\log P$ imply

$$
\tau(A,I)\le\left\lceil\frac{kn-h_k(n)}{k-1}\right\rceil .
$$

There is no lower cutoff on the individual prime factors. For input factors in a fixed interval $[X,cX]$, the hypothesis holds once $X$ is sufficiently large. In that setting Hu proved the upper bound $\lceil kn/(k-1)\rceil$ and showed the leading constant is sharp. The subtraction above grows like $(k!n)^{1/k}/(k-1)$. We use Hu's fractional cofactor packing and centered construction. The new ingredients are a rank bound for the anchors, a separate treatment of small prime factors when choosing interval sites, and matching upper and lower bounds for complete product sets. [Q. Hu, *Partial Progress Toward the Asymptotic 2n Upper Bound for Erdős Problem 708*, Theorem 4](https://aixiv.science/pdf/aixiv.261127.000002v1.0.pdf)

**Theorem 2.** Take all $n=\binom{r+k-1}{k}$ products of $k$ primes from a fixed set of $r$ primes, allowing repetitions. For $P$ sufficiently large in terms of $k$, every interval has a cover of size at most

$$
\left\lceil\frac{kn-kr+k-1}{k-1}\right\rceil .
$$

If $P^k<2p_{\min}^k$, this is the exact worst case over shifts for that very set of primes. For instance, the $35$ triple products on the primes $1009,1013,1019,1021,1031$ can require exactly $46$ sites. At $k=2$ the expression is $2n-2r+1$, the classical complete-product lower example of Erdős and Surányi. A two-group construction below improves the second-order coefficient in the lower bound for every $k$. [Erdős and Surányi, §9](https://users.renyi.hu/~p_erdos/1959-07.pdf)

## Finding anchors

Replace a prime power $p^e$ by its $e$ layers $(p,1),\ldots,(p,e)$. Each input is now a distinct $k$-element set. We seek $f$ input sets with the property that the union of every nonempty $j$ of them has at least $j+k-1$ layers.

For any family of $n$ distinct $k$-sets, such a subfamily exists with $f=h_k(n)$. Here is a linear algebra proof. Label the ground elements by distinct rational numbers, and give label $t$ the column $(1,t,\ldots,t^{k-2})$. Any $k-1$ columns are independent. Each input supports a nonzero vector in the null space of the column matrix, with support exactly that input. The span of all these vectors has minimum nonzero support size at least $k$.

In an $s$-dimensional vector space of coordinate vectors with minimum nonzero support size at least $k$, there are at most $\binom{s+k-1}{k}$ distinct supports of size $k$. For $s=0$ the count is zero. For $k=1$, vectors on distinct singleton supports are independent. Otherwise take any active coordinate. Vectors vanishing there form a subspace of dimension $s-1$. Deleting the coordinate from the entire space preserves dimension and gives minimum support at least $k-1$. Distinct $k$-supports containing that coordinate give distinct $(k-1)$-supports after deletion. The two inductive bounds add by Pascal's identity. Hence our null vectors span dimension at least $h_k(n)$. Choose that many independent vectors. On the union of any $j>0$ of their supports the column matrix still has rank $k-1$, so its nullity is at least $j$, proving the required union bound.

For the complete system there is an explicit larger family. Choose a base prime $p_0$. Take $p_0^k$, and for every other prime $p$ take $p_0^{k-i}p^i$ for $1\le i\le k$. These $f=k(r-1)+1$ inputs have the same union property. Order $p_0^k$ first and the inputs for each other prime by increasing $i$. The first member of any subcollection gives $k$ layers, and each later member gives a layer $(p,i)$ not previously present.

## Paying for the anchors

For each of the $f$ chosen inputs, pick any multiple in the interval. Such a multiple exists since the input is at most $M$. Let $T$ be the set of occupied sites. At each site credit the least common multiple of the inputs assigned to it. Its number of prime factors with multiplicity equals the size of their layer union. Let $L$ be the total number of credited factors. The credits never exceed the available input demands at any prime. Summing the union bound gives

$$
L\ge f+(k-1)|T|.
$$

There remain $kn-L$ factors to pay. We will group them into $\lceil(kn-L)/(k-1)\rceil$ packets and realize each on its own site outside $T$.

## Packing the remaining factors

Write $r$ for the number of different support primes, so $f\le kr$. First consider the $n-f$ inputs that were not anchored. For each such input include each of its $k$ cofactors obtained by deleting one prime occurrence, with fractional weight $1/(k-1)$ per occurrence. The exponent totals are exactly those of these inputs. Each different cofactor $d$ has total weight $x_d^0\le kr/(k-1)$ since its source has the form $dp$ for one of $r$ primes and can generate it at most $k$ times.

Choose a vertex of the polytope of weight vectors with these same $r$ exponent totals and $0\le x_d\le\lceil x_d^0\rceil$. At most $r$ coordinates are nonintegral, by a null-space perturbation on the coordinates strictly between bounds. Round down. This leaves fewer than $(k-1)r$ unpaid factors from the unanchored inputs when the rounding leaves a positive deficit. The $f$ anchored inputs have at most $kf$ further unpaid factors. Combine both remainders in arbitrary groups of $k-1$, padding the last group by any support prime if necessary. This padding only adds divisibility.

Together with the rounded-down cofactors, the total packet count is exactly $\lceil(kn-L)/(k-1)\rceil$. The multiplicity of each packet value is at most

$$
B=\left\lceil\frac{kr}{k-1}\right\rceil+r+
\left\lceil\frac{kf}{k-1}\right\rceil=O_k(r).
$$

The anchors may in fact be degree-$k$ products outside the input family. It suffices that each is at most $M$, that the layer union property holds, and that their combined exponent at each prime does not exceed the input demand there. Assign each of their $kf$ prime occurrences to a different equal-prime occurrence in the inputs. Set aside the inputs containing the assigned occurrences. There are at most $kf$ such inputs, and their joint product supplies all anchor credits even if sites coincide. Apply the cofactor packing to every other input. The set-aside inputs leave at most $k^2f$ residual factors in place of $kf$ in the preceding estimate. The per-packet bound is still $O_k(r)$, since the union property itself gives $f\le kr-k+1$.

## Placing the packets without a lower cutoff on primes

Split the support at $\sqrt P$. There are $b\le\pi(P)$ large primes, with reciprocal sum $\sigma\le\log 2+o(1)$ by Mertens' theorem. There are $s\le\pi(\sqrt P)$ small primes. Group the packet values by their full large-prime part $D$. If $d=De$ is a packet, where $e$ has $\ell$ small prime factors, then $\ell$ is the same for all packets in this group and

$$
d\le P^{k-1-\ell/2}.
$$

Consider the first $N_d=\lfloor M/d\rfloor$ consecutive quotients of multiples of $d$ in $I$. At least $N_d(1-\sigma)-b$ have no large support prime divisor, by the union bound. At such a site the full large-prime part over the support is exactly $D$. Pools belonging to different groups are disjoint. Inside one group the total demand is at most $B\binom{s+\ell-1}{\ell}$, counting the one empty small part when $\ell=0$. Thus greedy distinct assignments suffice if every packet has at least this many candidate sites outside $T$.

For $\ell=0$, $N_d\ge C_kP/\log P-1$, while $b+f+B=O_k(P/\log P)$, so a sufficiently large $C_k$ suffices. For $\ell\ge1$ the pool size before deletions is at least $C_kP^{1+\ell/2}/\log P-1$. The demands in the group are $O_k(P^{1+\ell/2}/(\log P)^{\ell+1})$ from $\pi(y)=O(y/\log y)$, and the additional loss from $b+f$ is $O_k(P/\log P)$. Since $1-\sigma$ stays positive, the required inequalities hold uniformly for $P\ge P_k$. This proves the placement. It also proves the finite version whenever the stated union-bound inequalities can be checked directly. [Mertens, *Ein Beitrag zur analytischen Zahlentheorie*](https://doi.org/10.1515/crll.1874.78.46)

Finally,

$$
|T|+\left\lceil\frac{kn-L}{k-1}\right\rceil
\le \left\lceil\frac{kn-f}{k-1}\right\rceil .
$$

A positive interval suffices. Negative intervals reflect, and zero itself covers an interval containing zero.

A separate finite test is often simpler for a prescribed family. If every possible packet has at least $U=\lceil(kn-f)/(k-1)\rceil$ multiples in the interval, choose its site greedily without any restriction on the quotient. Before each choice, fewer than $U$ sites are occupied by the anchor and preceding packet sites together. It suffices that $\lfloor M/P^{k-1}\rfloor\ge U$. This proves the all-shift upper bound for the 35-input example directly, since $1031\ge46$.

## Sharp lower instances

For the complete system $M=P^k$. For odd primes with $P^k<2p_{\min}^k$, center the length-$M$ interval at $u=\prod_{p}p^k$. Each product of $k$ support primes divides $u$. Every other site differs from $u$ by a nonzero number of absolute value less than $p_{\min}^k$, so it cannot contain $k$ support prime factors counted with multiplicity. The center contributes exactly $kr$ factors and every other site contributes at most $k-1$. A cover therefore needs at least $\lceil(kn-kr+k-1)/(k-1)\rceil$ sites. This matches the explicit anchor upper bound.

For any $n$, take $r=h_k(n)$ primes in $[X,cX]$ with $1<c<2^{1/k}$, and choose $n$ of their degree-$k$ products including $P^k$. The prime number theorem supplies the primes for arbitrarily large $X$ at each $n$. The same valuation count gives the same lower expression with this $r$. Consider the supremum of the cover size at $n$ over the regime of Theorem 1. One can also restrict to intervals $[X,c'X]$ of fixed ratio $c'>1$, allowing $X$ to vary above the threshold for the upper bound. In either case the supremum equals

$$
\frac{k}{k-1}n-\Theta_k(n^{1/k}).
$$

This last statement determines the order of the second term. Its constant for arbitrary subfamilies is not identified here.

## Two groups of primes

Choose two nonempty disjoint groups of odd primes. Every prime in the lower group is smaller than every prime in the upper group. Write $r$ for their total cardinality and $t$ for the number in the upper group. Take all degree-$k$ products involving at least one lower prime. Their number, maximum, and anchor count are

$$
n=\binom{r+k-1}{k}-\binom{t+k-1}{k},\qquad
M=(\max {\rm lower})(\max {\rm upper})^{k-1},\qquad
f=kr-t-k+1 .
$$

Choose a lower base $p_0$ for the previous anchor construction. Keep its $k$-th power, all $k$ anchors for every other lower prime, and the $k-1$ mixed anchors for each upper prime. This proves the asserted count and the union property. The packet argument gives the upper bound $\lceil(kn-f)/(k-1)\rceil$ whenever its placement conditions hold.

Let $p_*$ be the least lower prime. Suppose that

$$
M<2p_*^k,\qquad M<q^{k-1}(q-1)\quad\text{for every upper prime }q .
$$

In this case the upper bound is sharp. Choose a center $u>M$ with $u\equiv p^k\bmod p^{k+1}$ for each lower prime $p$, and $u\equiv q^{k-1}(q-1)/2\bmod q^k$ for every upper prime $q$. The Chinese remainder theorem applies. Its support primes supply exactly $kr-t$ factors at $u$. Every degree-$k$ product of support primes except a pure upper prime power divides $u$, and all such products exceed the interval radius. The multiples of a pure upper prime power $q^k$ have distance at least $q^{k-1}(q-1)/2$ from $u$, which also exceeds the radius. Hence every noncentral site pays at most $k-1$ factors, giving precisely the matching lower bound. The case $k=2$ is the two-group semiprime construction previously reported by @twb43-hash. [Two-group construction and source history](../Erdos708SemiprimeCover.md)

For a lower bound at arbitrary $n$, select two sufficiently short multiplicative intervals near $X$ and $\lambda X$ with $1<\lambda<2^{1/(k-1)}$. Small enough fixed relative widths give both strict inequalities as $X$ grows. The prime number theorem supplies as many members as required. Retain any $n$ of the products including the maximum. With $t/r=\alpha+O(1/r)$ for fixed $0<\alpha<1$, choose $r=(k!n/(1-\alpha^k))^{1/k}+O_k(1)$ large enough to supply these $n$ products (the rounding constant may depend on $\alpha$). The center still contributes at most $kr-t$. The coefficient of $(k!n)^{1/k}$ in this count is $(k-\alpha)/(1-\alpha^k)^{1/k}$. Its minimum occurs at $\alpha=k^{-1/(k-1)}$, by differentiation. Thus for every sufficiently large $n$ there are degree-$k$ inputs in a fixed multiplicative cluster requiring at least

$$
\frac{kn}{k-1}-
\frac{(k^{k/(k-1)}-1)^{(k-1)/k}}{k-1}(k!n)^{1/k}-O_k(1)
$$

sites. At $k=2$ this recovers the known $\sqrt{6n}$ second term. For $k\ge3$ it improves on using just one group in the centered lower construction.

### A squarefree version

Take only the squarefree degree-$k$ products meeting the lower group, and use their actual maximum $M$. There are now $n=\binom{r}{k}-\binom{t}{k}$ inputs. The same exact worst-case formula $\lceil(kn-kr+t+k-1)/(k-1)\rceil$ applies when the two strict lower-example inequalities and the packet-placement condition above hold, provided the proposed anchors are at most $M$ and their prime demands are available. For those demand checks, the base lower prime requires $k+(r-1)k(k-1)/2$ occurrences, each other lower prime requires $k(k+1)/2$, and each upper prime requires $k(k-1)/2$. Each lower prime occurs in $\binom{r-1}{k-1}$ inputs and each upper prime occurs in $\binom{r-1}{k-1}-\binom{t-1}{k-1}$. The extended anchor argument gives the upper bound even though the chosen anchors usually have repeated factors. The same centered interval gives the lower bound.

For example, take $k=3$, the five lower primes $1009,1013,1019,1021,1031$, and the four upper primes $1091,1093,1097,1103$. The $80$ distinct squarefree products have exact worst cost $110$. Here the largest anchor is $1009\cdot1103^2$, which is at most the largest input $1031\cdot1097\cdot1103$. The base draws 27 factors from its 28 input occurrences. The simple all-shift placement test applies since $\lfloor M/1103^2\rfloor\ge110$. The verifier checks these conditions and every residue class needed for the lower bound.

The [constructive verifier](uniform_products.py) builds anchors and rounds the cofactor weights by exact rational arithmetic. It checks the interval endpoints, distinct sites, and divisibility of the two integer products. Its finite centered examples certify the obstruction by the prime powers and the interval radius. The deterministic replay checks 120 covers of varied input families, 20 one-group minima, 12 two-group minima with repetitions, and the squarefree example. Run it with Python 3.9 or later. Pass **--example** for the complete 46-site selection or **--squarefree-example** for the 110-site selection. The centers and signed offsets are also supplied directly. [35 inputs, 46 sites](uniform-46.json) · [80 squarefree inputs, 110 sites](uniform-110.json)

The Lean kernel checked the lower bound for every covering subset of the displayed interval and all 110 sites of a matching cover. A separate formalization proves that every integer shift admits a cover of at most 110 sites for these same 80 inputs. Together these computations establish their exact worst case over all shifts. The second file includes general lemmas for counting savings at coincident anchors and placing pairs in fresh sites. Both files use only the standard axioms. [Centered lower bound and witness](Uniform110.lean) · [All integer shifts](UniformAnchors.lean)

The cyclic-packet argument also applies to inputs with different prime-factor counts. Its bound uses the total number of prime occurrences and a choice of packet width. [Mixed-degree bound](MixedProducts.md)
