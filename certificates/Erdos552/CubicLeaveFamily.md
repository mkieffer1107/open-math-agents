# An infinite obstruction at cubic deficiency

**Theorem.** There is no $k$-regular four-cycle-free graph on $n=k^2-k+4$ vertices in either of the following cases.

* The degree $k$ is even, with
$$
4t^2+12\le k\le(2t+1)^2-7
$$
  for some integer $t\ge5$, or $k=4t^2+2t$ for an integer $t\ge3$.
* The degree $k\ge1000$ is odd and is outside the two sequences $4m^2-5$ for positive odd $m$ and $4m^2-7$ for positive odd $m$ divisible by three.

Consequently, in all these degrees,
$$
R(C_4,K_{1,(k-1)^2+3})\le k^2-k+4 .
$$
Indeed, minimum degree at least $k$ at this order already forces regularity, since a degree at least $k+1$ would give at least $(k+1)(k-1)>n-1$ other endpoints of two-edge paths. The elementary general upper bound for these star sizes is $n+1$. The theorem sharpens it by one on a set of lower density at least three quarters among all degrees.

## The exceptional vertices

Write $A$ for the adjacency matrix and $D$ for the cubic graph joining pairs without a common neighbor, so $A^2=(k-1)I+J-D$. An edge not lying in a triangle is called bare. First suppose $k$ is even. The number of bare edges at each vertex is even, and at most three because the bare edges belong to $D$. Call a vertex low if it meets two bare edges and high otherwise. Let $L$ be the number of low vertices.

Two adjacent low vertices must be joined by a bare edge. Here is the counting argument in general degree. A low vertex $v$ has exactly one vertex $f$ at distance greater than two. Its distance-two sphere splits into the disjoint blocks $U_u=N(u)\setminus N[v]$ indexed by its $k$ neighbors. If two of these neighbors $u,u'$ are adjacent, their blocks have no edges between them. A neighbor $x$ of $u$ on a bare edge belongs to $U_u$ and has no neighbor within $U_u$. It has only the neighbor $u$ in $N(v)$ and at most one in each of the other $k-2$ available blocks. Thus $x$ must be adjacent to $f$. Two such bare neighbors of $u$ would give $u,f$ two common neighbors. This proves that a triangle-neighbor of a low vertex is high. [The order-136 case](CubicLeave136.md)

The low vertices therefore induce a union of cycles. For each high vertex $h$ let $b_h$ count its low neighbors. Let $P$ be the number of low vertices whose unique far vertex is low. There are $(k-2)L$ low-high incidences. Among the $L(L-1)$ ordered pairs of distinct low vertices, $2L+P$ have no common neighbor and $2L$ have their common neighbor among the low vertices. Counting the rest via high vertices gives
$$
\sum_h b_h=(k-2)L,\qquad
\sum_h b_h^2=L(L+k-7)-P .
$$
When $L>0$, Cauchy's inequality, followed by division by $L$, yields
$$
(k-2)^2L\le(n-L)(L+k-7),\qquad
L^2-(2k+7)L-n(k-7)\le0 .
$$
It follows, also when $L=0$, that $L\le k^{3/2}+k+4$. In fact the larger quadratic root is
$k+7/2+\sqrt{(k+7/2)^2+n(k-7)}$, and the radicand is less than $k^3$.

## An integer between consecutive odd integers

Set $q=k-1$. The sum $s$ of the signs of the $n-1$ nonprincipal eigenvalues of $A$ is an odd integer. Those eigenvalues are nonzero because their squares lie in $[q-3,q+3]$. The inverse-square-root trace expansion gives
$$
s=-\frac{k}{\sqrt{k-4}}+\frac{L}{q^{3/2}}+R,\qquad
0\le R\le\frac{27n}{8q^{3/2}(q-3)} .
$$
Indeed, expand $A(qI-D)^{-1/2}$ as a power series on all eigenspaces and subtract its principal eigenvalue $k/\sqrt{q-3}$. The constant trace vanishes and $\operatorname{tr}(AD)=2L$. For $j\ge2$ we have $0\le\operatorname{tr}(AD^j)\le n3^j$, using nonnegativity and the row sums of $D^j$. The coefficients $\binom{2j}{j}/4^j$ decrease with $j$ and are at most $3/8$ there.

For $k\ge100$ these inequalities imply
$$
-\sqrt{k}-\frac3{\sqrt{k}}\le s\le-\sqrt{k}+1+\frac6{\sqrt{k}}.
$$
For the lower estimate, square the inequality $k/\sqrt{k-4}\le\sqrt{k}+3/\sqrt{k}$. For the upper estimate, $n\le k^2$ and $(100/99)^2(100/96)\cdot27/8<4$ give $R\le4/\sqrt k$. Also $(1-1/k)^{-3/2}\le1+2/k$ for $k\ge16$, by squaring. Using the bound on $L$ gives $L/q^{3/2}\le1+2/\sqrt k$ for $k\ge100$.

For the interval in the theorem, $k\ge112$ and
$$
(\sqrt k-2t)\sqrt k
=(k-4t^2)\frac{\sqrt k}{\sqrt k+2t}>6,
\qquad
(2t+1-\sqrt k)\sqrt k
\ge7\frac{2t}{4t+1}>3 .
$$
The displayed inertia interval consequently lies strictly between the consecutive odd integers $-2t-1$ and $-2t+1$, a contradiction. Between $4t^2$ and $4(t+1)^2$ the stated interval contains $2t+O(1)$ of the $4t+O(1)$ even integers. Summing these counts through $t\le T$ and bounding the final partial interval by $O(T)$ proves the density assertion.

For the simpler sequence $k=4t^2+2t$ and $t\ge7$, we have $2t<\sqrt{k}<2t+1/2$ and
$$
\sqrt{k}-2t=\frac{2t}{\sqrt{k}+2t}>\frac{2t}{4t+1/2}>\frac{6}{\sqrt{k}}.
$$
Thus $-2t-1<s<-2t+1$, which contains no odd integer. The four remaining cases $3\le t\le6$ follow from the unrounded bounds above. The following rational enclosures, in thousandths, use $L\le k^{3/2}+k+4$ and outward rounding. The [short checker](verify_cubic_family.py) reproduces them using integer square roots.

| $t$ | $k$ | lower bound on $s$ | upper bound on $s$ |
| ---: | ---: | ---: | ---: |
| 3 | 42 | $-6.814$ | $-5.017$ |
| 4 | 72 | $-8.732$ | $-7.158$ |
| 5 | 110 | $-10.685$ | $-9.234$ |
| 6 | 156 | $-12.654$ | $-11.282$ |

## Odd degrees

Let $k\ge5$ be odd. Each vertex lies on one or three bare edges. A vertex $v$ with three bare edges would have no far vertex at distance greater than two. It would also have a neighbor $u$ in a triangle with $v$. Since $k$ is odd, $u$ has a bare neighbor. The same block argument forces this neighbor to meet a far vertex of $v$, a contradiction. This argument appears in Boza's proof of Theorem 4. Thus the bare edges form a perfect matching, and each vertex has exactly two far vertices. In particular $\operatorname{tr}(AD)=n$. The triangle count is $n(k-1)/6$, which is not integral when $3\mid k$. [Boza, Theorem 4](https://arxiv.org/pdf/2409.12770)

Let $T=\operatorname{tr}(AD^2)$. By commutation, $T=\operatorname{tr}(DAD)$ counts twice the number of edges spanned by the three $D$-neighbors of each vertex, summed over vertices. A bare neighbor cannot be adjacent to a far vertex, since this would exhibit a common neighbor of the original vertex and its far vertex. Hence the only possible edge is between the two far vertices, and $0\le T\le2n$.

For $k\ge1000$, write $w=1/k$ and $z=\sqrt{k}(s+\sqrt{k}/2)$. The constant and linear terms of the inverse-square-root trace expansion, including the principal correction, contribute
$$
z_0=k\big[-(1-4w)^{-1/2}+\tfrac12+\tfrac12(1-w)^{-1/2}\big]
      +2w(1-w)^{-3/2}.
$$
For $0\le x\le1/10$ we have $1+x/2\le(1-x)^{-1/2}\le1+x/2+x^2$, by the binomial series. Since $(1-w)^{-3/2}<3/2$, these bounds give
$$
-7/4-16/k\le z_0\le-7/4+7/(2k).
$$
The quadratic term lies between zero and $3n\sqrt k/[4(k-1)^{5/2}]<0.76$, using $T\le2n$ and $n\le k^2$. For all higher terms, use $\binom{2j}{j}/4^j\le5/16$ and $\operatorname{tr}(AD^j)\le n3^j$ to bound the sum by
$$
\frac{135}{16}\frac{n\sqrt k}{(k-1)^{7/2}(1-3/(k-1))}<\frac{10}{k}.
$$
The two numerical bounds follow at $k=1000$ after replacing $n$ by $k^2$ and bounding each factor $1/(1-1/k)$ or $1/(1-3/(k-1))$ at its largest allowed value. Consequently $-9/5<z<-19/20$. The integer $m=-s$ is positive and odd, and
$$
k-4m^2=4z-4z^2/k .
$$
The right side lies strictly between $-8$ and $-3$, so the odd integer on the left is $-7$ or $-5$. In the former case $3\nmid m$ would give $3\mid k$, which the triangle count excludes. There are only $O(\sqrt K)$ potentially exceptional odd degrees up to $K$. Together with the even-degree count this proves the density bound.

## The finite star sizes 103 and 147

The same bounds before taking asymptotics give **$R(C_4,K_{1,103})=114$** and **$R(C_4,K_{1,147})=160$**. For odd $k$ write $q=k-1$ and $h=-k/\sqrt{q-3}+n/(2q^{3/2})$. The quadratic and higher terms of the trace expansion give
$$
h\le s\le h+\frac{3n}{4q^{5/2}}+\frac{135n}{16q^{5/2}(q-3)}.
$$
For $k=13$ this gives $h=-13/3+20/(3\sqrt{12})$. Using $3<\sqrt{12}<4$ yields $h>-8/3$ and $s<-19/9+5/18+25/72<-1$. For $k=11$ the same display with $q=10$, $n=114$ gives $-3<s<-1$, for instance using $13/5<\sqrt7<27/10$ and $3<\sqrt{10}<16/5$. Neither interval contains an odd integer. The [rational checker](verify_cubic_family.py) reproduces both exclusions.

J. Leguina's 113-vertex witness has minimum degree ten, giving the lower bound 114 at 103 leaves. Its edges are stored as unordered pairs of zero-based vertex indices. [Edge list](lower_bound_103.edges) · [Leguina's original certificate](https://github.com/jleguina/open-math-agents/blob/20aac5653aec618e7112b72413fc40564d75a44b/notes/Erdos552/certs/cert_n103_N113.txt)

At 147 leaves the existing 159-vertex witness has 982 edges and minimum degree 12, and every pair has at most one common neighbor. Its complement has maximum degree 146. This gives the matching lower bound 160. [Witness collection](graphs.json.gz) · [Witness format and checker](README.md) · [Verification table](verified.tsv)

A separate bit-mask check counted 779 pairs with zero common red neighbors and 5,549 with one in the 113-vertex coloring. In the 159-vertex coloring those counts are 1,395 and 11,166. They account for all pairs in both graphs. Run `python3 verify_star103_147.py` alongside the edge certificates to reproduce the counts. [Independent checker](verify_star103_147.py)

Lean verified both lower-bound colorings directly from their adjacency masks. The theorems `Erdos552.StarPairs.coloring103` and `Erdos552.StarPairs.coloring147` exclude a red four-cycle and the corresponding blue star in the same graph. The kernel checked the finite tables and both proofs with the standard axioms of propositional extensionality, choice and quotients. [Lean proofs](StarPairs.lean)

The obstruction concerns the orders $k^2-k+4$. The asymptotic part of Erdős Problem 552 asks for unbounded deficits, which would require control beyond these orders.

## An infinite family of exact values

Let $k=2^{2j+1}\ge512$. Whenever $\lfloor2^j\sqrt2\rfloor$ is even,
$$
\boxed{R(C_4,K_{1,(k-1)^2+3})=k^2-k+4.}
$$
There are infinitely many such $j$. In fact $\lfloor2^j\sqrt2\rfloor\bmod2$ gives successive binary digits of $\sqrt2$. If all but finitely many were one, the expansion would represent a dyadic rational.

Write $2t=\lfloor\sqrt k\rfloor$. The positive difference $k-(2t)^2$ is congruent to zero or twelve modulo sixteen, hence is at least twelve. The positive difference $(2t+1)^2-k$ is one modulo eight. If it equaled one, $t(t+1)=k/4$ would be a power of two, so the consecutive positive integers $t,t+1$ would be $1,2$, contrary to $k\ge512$. The difference is therefore at least nine, and the even-degree theorem gives the upper bound above.

For the lower bound use the standard characteristic-two polarity graph on the $k^2-1$ nonzero vectors of $\mathbb F_k^2$, joining $x$ and $y$ if $\det(x,y)=1$. It is simple, $k$-regular and four-cycle-free. Independent vectors give two independent linear equations for a common neighbor. Distinct proportional vectors give inconsistent equations. Each vertex has at most one neighbor in each one-dimensional subspace. Thus deleting $k-4$ points from one such subspace leaves $k^2-k+3$ vertices of minimum degree at least $k-1$. The complement has maximum degree at most $(k-1)^2+2$, as required. This uses the same host as the exact family at two above squares. [Host and prior sources](CyclotomicDefectTwo.md)

At $j=4$ this gives $R(C_4,K_{1,261124})=261636$ since $22^2<512<23^2$.

Lean verifies the lower coloring over any given finite field of characteristic two with the required order. More generally, `witnessAfterRayDeletion` permits an arbitrary set on one nonzero coordinate ray, and `cubicColoringPowTwo` specializes the result to a field of order $2^e\ge4$. [Field-parametric Lean proofs](TrimmedAffine.lean)

## Relation to published bounds

Boza's Theorem 4 proves $R(C_4,K_{1,m^2+3})\le m^2+m+4$ for $m\ge8$ congruent to two modulo six. This accounts for $k\equiv3\pmod6$ in the odd-degree case. The even degrees in the theorem and the other odd residues require the spectral estimate. [Boza, *Exact Values and Bounds for Ramsey Numbers of $C_4$ Versus a Star Graph*](https://arxiv.org/pdf/2409.12770)

The cubic leave and the fifth adjacency moment have also been used in the exact degree-seven analysis at 39 leaves. In that case the two far vertices of each vertex control the fifth moment. The inverse-square-root expansion here bounds the inertia uniformly in the degree. [Zach, *The Ramsey number $R(C_4,K_{1,39})=46*](https://github.com/zach7036/c4-star-ramsey/blob/main/R_C4_K1_39.md)

For all sufficiently large $k$ covered by the theorem, the extremal number also satisfies
$$
\operatorname{ex}(k^2-k+4,C_4)\le \tfrac12 k(k^2-k+4)-1.
$$
Indeed, take $q=k-1$ and $r=3$ in Section 5 of Ma and Yang. Their proof of inequality (14), through inequalities (15)–(17), shows that a four-cycle-free graph of order $q^2+q+1+r$ with at least $(q+1)(q^2+q+1+r)/2$ edges must be $(q+1)$-regular for sufficiently large $q$ and $1\le r\le0.3q$. The regular graph has just been excluded. [Ma and Yang, *Upper bounds on the extremal number of the 4-cycle*](https://arxiv.org/pdf/2107.11601)
