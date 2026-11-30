# Interval covers for inputs of different prime-factor counts

Let $A$ be a nonempty finite set of distinct integers at least two, put $M=\max A$, and let $P$ be the largest prime dividing an input. Write $\Omega(a)$ for the number of prime factors counted with multiplicity, and $W=\sum_{a\in A}\Omega(a)$. Fix integers $1\le g<T$ and suppose $\Omega(a)\le T$ for all inputs. For $m>0$, put $h_j(m)=\min\{h\in\mathbb Z_{\ge1}:\binom{h+j-1}{j}\ge m\}$, and set $h_j(0)=0$.

**Theorem.** There are constants $C_{T,g},P_{T,g}$ such that for $P\ge P_{T,g}$ and

$$
M\ge C_{T,g}\frac{P^T}{(\log P)^{T-g}},
$$

every $M$ consecutive integers admit a product cover of size at most

$$
\left\lceil\frac{W-h_{g+1}(m)}{g}\right\rceil,\qquad
m=|\{a\in A:\Omega(a)=g+1\}|.
$$

In particular one can take $g=T-1$ under $M\ge C_T P^T/\log P$. Each input then costs in proportion to its actual factor count, even if some inputs consist of a single prime. For fixed-width prime clusters containing an input of degree $T$, this length condition holds for sufficiently large primes.

### Fractional packets for different degrees

Use the [anchor and distinct-site lemmas](UniformProducts.md) with anchor degree $g+1$. From the $m$ inputs of that degree choose $f=h_{g+1}(m)$ anchors. The anchor sites $S$ credit $L\ge f+g|S|$ factors. Their credits at each prime do not exceed the factors supplied by the anchored inputs. Put $r$ for the number of support primes.

For an unanchored input of degree $j$, arrange its $j$ prime occurrences in a cycle. At each of its $j$ starting positions, form the product of the next $g$ occurrences, going around the cycle repeatedly if $j<g$. Give each of these $g$-factor packets weight $1/g$. Every occurrence is counted exactly $g$ times across the starts, so all prime-exponent demands are met.

Fix a packet value $d$. For $j\le g$, the source input divides $d$ because the packet has made at least one full turn. The $g$ prime positions of $d$ supply at most $2^g$ different divisors, independently of $r$. For $j>g$, the source is $d$ times a product of $j-g$ support primes. Summing over $j\le T$ gives $O_{T,g}(r^{T-g})$ possible sources. Every source contributes total weight at most $T/g$ to $d$. Thus each packet has fractional multiplicity $O_{T,g}(r^{T-g})$.

As in the linked argument, preserve the exponent totals at a vertex of the box-constrained weight polytope and take the integer parts. There are at most $r$ fractional parts, leaving fewer than $gr$ prime occurrences from this rounding if the deficit is positive. There are also at most $(g+1)f$ remaining factors from the anchors. Repack these remainders in groups of $g$, padding the last one if necessary. The multiplicity of every packet remains $O_{T,g}(r^{T-g})$, since $f=O_g(r)$ and $T-g\ge1$. The total packet count is $\lceil(W-L)/g\rceil$.

### Placing the packets

Group packets by their complete prime part above $\sqrt P$. A packet $d$ with $\ell$ small prime occurrences satisfies $d\le P^{g-\ell/2}$. Among the first $\lfloor M/d\rfloor$ quotients of multiples of $d$, a positive absolute fraction survives the exclusion of the large support primes, up to an additive $O(P/\log P)$. This is the same union bound and Mertens estimate as in the uniform case. The number of quotients before these exclusions is at least

$$
C_{T,g}\frac{P^{T-g+\ell/2}}{(\log P)^{T-g}}-1.
$$

For $\ell=0$ the group demand is $O_{T,g}((P/\log P)^{T-g})$. For $\ell\ge1$, the number of possible small parts is $O_g((\sqrt P/\log P)^\ell)$, so demand in the group is at most $O_{T,g}(P^{T-g+\ell/2}/(\log P)^{T-g+\ell})$. The $O_g(r)$ anchor sites can be removed from each pool. A sufficiently large $C_{T,g}$ and then a sufficiently large $P$ suffice for every group; the case $\ell=0$, $T-g=1$ is included. Different groups have disjoint pools. Greedily assign one unused site to each packet within its group. The complete cost is at most $|S|+\lceil(W-L)/g\rceil\le\lceil(W-f)/g\rceil$.

An interval containing zero has a one-site cover. The bound on the number of sites is at least one since $A$ is nonempty and the anchor saving is less than $W$. An entirely negative interval can be reflected. The same argument permits degree-$(g+1)$ anchors assembled from the available input demands, provided they satisfy the union and size conditions in the linked proof. At most $(g+1)f$ donor inputs need be set aside, contributing at most $T(g+1)f$ residual factors.

The [constructive replay](uniform_products.py) checks 120 mixed-degree covers with packet widths from one to four, including support sets with both small and large primes. It verifies the exact fractional demand at each prime, the rounded packet count, distinct interval sites, and divisibility of the final integer products.
