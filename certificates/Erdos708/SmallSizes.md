# Exact semiprime interval-product covers from 20 inputs

For every $n\ge20$, the worst minimum cover of an interval of $\max A$ consecutive integers for $n$ distinct semiprimes is

$$
g_2(n)=2n-\left\lceil\sqrt{6n}-\tfrac12\right\rceil+1.
$$

The same formula holds for products of two elements of a pairwise coprime integer basis, with squares allowed. The proof below improves the threshold in the [original argument](../Erdos708SemiprimeCover.md). Its lower examples and interval-cover construction apply unchanged. The unrestricted Erdős–Surányi problem remains open.

## Savings and packed pieces

The ordinary edges of a simple graph are the products of distinct basis elements. A basis element is small if its square is at most the maximum input. Only small vertices can carry loops, and every ordinary edge meets a small vertex. A forest earns one saving per edge. It earns another for every small loop vertex and every other small vertex with at least two unused incident ordinary edges. The interval argument in the original proof converts $S$ such savings into a cover of at most $2n-S$ sites. Write $S$ for the largest saving by this rule, and $f(u)=(u+3/2)^2/6$. It suffices to show $n\le f(S)$.

Call a nonsingleton block $k$-packed if its induced ordinary graph contains $k$ edge-disjoint spanning trees. In the current quotient multigraph, merge any set of at least two blocks that has $k$ edge-disjoint spanning trees. Start with singleton blocks and retain distinct crossing edge labels. A merge produces a $k$-packed original block. For each quotient tree take its own copy of a previously reserved spanning tree in every constituent block. This gives a spanning tree of the union, and the $k$ resulting trees are edge-disjoint.

Continue until no further merge is possible. In a quotient on $q$ vertices with $c$ components, at most $k(q-c)$ ordinary edges remain. To see this, repeatedly apply the Nash-Williams–Tutte partition criterion to every nonsingleton connected part. Each split into $j$ parts deletes fewer than $k(j-1)$ edges. Summation over the splits gives the claim. A forest chosen within the blocks can be joined by $q-c$ crossing edges chosen from a spanning forest of the quotient. All unused internal edges remain unused. [Nash-Williams](https://doi.org/10.1112/jlms/s1-36.1.445) · [Tutte](https://doi.org/10.1112/jlms/s1-36.1.221)

First take $k=3$. If there is any nonsingleton final block, its $v$ vertices include at least four small vertices. Indeed $v\ge6$ by simplicity, and a graph on $v$ vertices all of whose edges meet three fixed vertices has at most $3v-6$ edges, short of the required $3(v-1)$. Thus its saving $a_i=v+s-1$, where $s$ counts small vertices, is at least nine. With $A_0=\sum_i a_i$, the original capacity argument gives $A_0\le S$ and $n\le f(A_0)+3(S-A_0)$. Since $A_0+S\ge18$, the identity

$$
f(S)-f(A_0)=(S-A_0)(S+A_0+3)/6
$$

implies $n\le f(S)$. The same implication holds for any $A_0\ge0$ when $S\ge15$. It remains to handle $S\le14$ when there is no three-packed block.

In that case every vertex set $X$ of size at least two induces fewer than $3(|X|-1)$ ordinary edges. Otherwise choose a smallest violating set. For every partition of $X$ into $j\ge2$ parts, subtracting the internal edge bounds for the proper parts leaves at least $3(j-1)$ crossing edges. The tree-packing theorem would give three spanning trees on $X$. The arboricity theorem now partitions all ordinary edges into three forests. [Nash-Williams, *Decomposition of Finite Graphs Into Forests*](https://doi.org/10.1112/jlms/s1-39.1.12)

## Two spanning trees and three forests

Repeat the block merging with $k=2$. In each nonsingleton final piece let $v$ be the vertex count, $s$ the small-vertex count, $t=v-s$, $L$ the loop count, $e$ the ordinary edge count and $m=e+L$. Let $h$ count the small loopless vertices of internal degree at least three, and set $a=h+L$. Two disjoint spanning trees ensure that every vertex has internal degree at least two. The $s-a$ other small vertices therefore have internal degree exactly two.

Let $u$ be the largest saving using only edges and loops of this piece. A loop scores a square regardless of the forest. For a loopless vertex of degree $d\ge3$, at most one of two edge-disjoint trees can use at least $d-1$ incident edges. Taking the better of the two trees gives

$$
2(v-1+L)+h\le2u.
$$

Partition the $e$ edges into three forests. A small loopless vertex of degree two earns a square in at least one forest. Each of the $h$ higher-degree vertices earns a square in at least two. Summing the three savings gives

$$
m+s+a=e+3L+(s-a)+2h\le3u.
$$

The edges avoiding the $s-a$ degree-two vertices comprise at most $at+\binom{a}{2}$ edges, since the large vertices are independent. Every removed vertex accounts for at most two additional edges. Altogether

$$
2(v-1)\le e\le\min\left(3(v-1)-1,\ \binom v2,\ at+\binom a2+2(s-a),\ 3u-L-s-a\right).
$$

The following upper bounds on $m$ follow by enumerating $4\le v\le u+1$, $0\le s\le v$, $0\le L\le s$, $0\le h\le s-L$ and using the two displayed inequalities. For each tuple take the largest allowed $e$. A zero denotes that no piece is feasible. [Lean arithmetic check](SmallPieces.lean)

| $u$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Upper bound on $m$ | 0 | 0 | 6 | 8 | 10 | 12 | 14 | 16 | 19 | 22 | 25 | 28 | 31 | 34 |

## Combining the pieces

Let $b$ be the number of edges in a spanning forest of the quotient, plus the number of looped singletons. At most $2b$ inputs lie outside the nonsingleton pieces. Choosing an optimal forest in each piece, then joining them and counting the singleton loops gives $S\ge b+\sum_i u_i$.

* For $S\le9$, all pieces with $u_i\le8$ contribute at most $2u_i$. If there is a piece with $u_i=9$, it is the only piece and $b=0$. Hence $n\le19$.
* For $10\le S\le14$, at most one piece can have $u_i\ge9$. If there is none, $n\le2S\le f(S)$. If it has $u_i=9$, then $n\le19+2(S-9)\le f(S)$. If $u_i\ge10$, the table gives $m_i\le f(u_i)$, and $f(S)-f(u_i)\ge2(S-u_i)$.

This proves $n\le f(S)$ whenever $n\ge20$. The lower construction attains the resulting upper bound using primes, so the same extremum holds throughout the pairwise coprime basis class.
