# Exact interval-product covering numbers for semiprimes

Let $A$ range over all $n$-element sets of semiprimes, including prime squares. On an interval $I$ of $\max A$ consecutive integers, let the cost be the least size of a subset $B\subseteq I$ with $\prod A\mid\prod B$. Write $g_2(n)$ for the largest possible cost.

**Theorem.** For $n=1,2,\ldots,10$ in order, the values of $g_2(n)$ are

$$
1,\;2,\;4,\;5,\;6,\;8,\;9,\;11,\;12,\;14.
$$

For every $n\ge11$,

$$
\boxed{g_2(n)=2n-\left\lceil\sqrt{6n}-\tfrac12\right\rceil+1.}
$$

The same extremum holds when the inputs are products of two elements of a pairwise coprime integer basis, with repetitions within a product allowed. This settles the two-factor restriction of Erdős–Surányi. The unrestricted problem asks for an asymptotic upper bound for arbitrary input integers. [Erdős problem 708](https://www.erdosproblems.com/708)

An independent elementary proof and explicit matching intervals and covers are available for the first ten values. The larger construction supplies, for example, an 11-input instance of cost 15 and a 20-input instance of cost 30. [First ten examples](Small/SmallSizes.md) · [11 inputs](example-11.json) · [20 inputs](example-20.json) · [Construction and verifier](witness.py)

The unrestricted values at three, four and five inputs were already known. Erdős and Surányi obtained the three-input value, and Tripodo proved the matching unrestricted upper bounds at four and five. The explicit small examples here attain those values with semiprimes. [Tripodo, *Sharp finite cases of the Erdős–Surányi interval-product problem*](https://hexagonmath.org/pdf/2611.00694v1)

The exact formula extends to inputs with [arbitrary private factors and one shared base](PrivateFactors.md). For completely arbitrary input integers, the [incidence-graph theorem](IncidenceRank.md) bounds each individual instance by its number of inputs plus the cycle rank of its prime incidence graph. The [Lean proof packet](Lean/README.md) verifies the interval-cover construction and an explicit 43-input lower bound.

## Why forests bound the cost

The [interval argument and two-group construction](../Erdos708SemiprimeCover.md) contain the details needed here. Represent each product of distinct basis elements by an edge. Place a loop for each input square. A vertex is small if its square is at most $\max A$. Large vertices form an independent set. Take any forest of ordinary edges. It saves one interval site per edge, plus one per loop vertex, plus one for each other small vertex for which at least two incident ordinary edges lie outside the forest. The argument works even if different edges choose the same interval multiple. Let $S$ denote the largest saving from this rule. The interval cost is at most $2n-S$. Put $f(x)=(x+3/2)^2/6$.

The [tree decomposition and finite piece bounds](SmallSizes.md) prove $n\le f(S)$ whenever the ordinary graph contains a subgraph with three edge-disjoint spanning trees on at least two vertices, or when $S\ge15$. It remains to consider $S\le14$ with no such subgraph.

## Pieces with two edge-disjoint spanning trees

Apply the two-tree decomposition in the linked proof. For one nonsingleton piece write $v,s,L,h$ for its vertex count, small-vertex count, loop count, and number of loopless small vertices of degree at least three. Let $u$ be its maximum internal saving, $e$ its ordinary edge count and $m=e+L$. The degree sum gives the additional inequality

$$
2e\le (h+L)(v-1)+2(s-h-L)+(v-s)s.
$$

Indeed the first $h+L$ small vertices have degree at most $v-1$, the remaining small vertices have degree exactly two, and each large vertex has degree at most $s$. The [kernel-checked finite capacity table](SmallPieces.lean) already implies $m\le f(u)$ for $10\le u\le14$.

For $u\le9$, combine the degree-sum inequality with all bounds in [the piece calculation](SmallSizes.md). The following are the only integer tuples still allowing $m>f(u)$. In the last column, relabel the small vertices with looped vertices first, followed by the $h$ higher-degree vertices. List all allowed edge sets of size $e$ and impose the stated degree bounds.

| $u$ | $v$ | $s$ | $L$ | $h$ | $e$ | Labelled graphs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 5 | 3 | 1 | 2 | 9 | 1 |
| 6 | 5 | 4 | 0 | 4 | 10 | 1 |
| 7 | 6 | 3 | 1 | 2 | 12 | 1 |
| 7 | 6 | 4 | 0 | 4 | 13 | 14 |
| 8 | 6 | 4 | 2 | 2 | 14 | 1 |
| 8 | 7 | 3 | 1 | 2 | 15 | 1 |
| 8 | 7 | 4 | 0 | 4 | 16 | 153 |
| 9 | 7 | 4 | 2 | 2 | 17 | 18 |
| 9 | 8 | 3 | 1 | 2 | 18 | 1 |
| 9 | 8 | 4 | 0 | 4 | 19 | 1,524 |

In every one of these 1,715 graphs a forest achieves a saving strictly greater than the putative maximum $u$. Run the [standalone verifier](small_graphs.py) with Python 3. It derives the tuples by integer inequalities, enumerates each compatible graph, and constructs each forest by joining distinct components. The prescribed edge orders only help find a witness. A valid forest and its own unused edge degrees certify every exclusion.

We have proved $m\le f(u)$ in every nonsingleton piece. Such a piece has at least four vertices and six edges, so $f(4)<6$ implies $u\ge5$. If any piece exists, set $U=\sum_i u_i$. The function $f$ is superadditive on arguments at least two, and $f(U+b)-f(U)\ge2b$ for $U\ge5$ and $b\ge0$. The linked decomposition bounds the other inputs by $2b$ and earns $S\ge U+b$. Thus $n\le f(S)$.

## Graphs without a two-tree piece

Write $r$ for the rank of the ordinary graph (the number of edges in a spanning forest), $L$ for the total loop count and $c$ for the number of components containing an ordinary edge. Taking a spanning forest gives $S\ge r+L$. Every nonsingleton induced subgraph on $v$ vertices has at most $2(v-1)-1$ edges, by the minimal dense set argument in [the tree decomposition](SmallSizes.md), with two in place of three. Summing over the components gives $e\le2r-c$.

When $S\ge3$, we claim $n\le2S-2$. With no ordinary edge one has $n=L\le S$. Otherwise $n=e+L\le2S-c-L$, so only $c=1,L=0,r=S$ and $e=2r-1$ need attention. The ordinary graph then has $v=r+1\ge4$ vertices and $2v-3$ edges. It has no cut vertex. A cut would split it into two induced subgraphs on $v_1,v_2\ge2$ vertices meeting only at that vertex. Their combined edge bound is $2(v_1+v_2)-6=2v-4$.

Some small vertex must have degree at least three. Otherwise $e\le2s$, where $s$ is the number of small vertices, giving $e\le2v-4$ if at least two vertices are large. With no large vertices the degree sum is at most $2v$. With one large vertex it is at most $3(v-1)$. Both are smaller than $2e=4v-6$ for $v\ge4$. Remove a small vertex of degree at least three, take a spanning tree of the connected remainder, then reattach the vertex as a leaf. Its two unused incident edges earn an extra saving, contrary to $r=S$. This proves the claim. For $S=1,2$ the component bound directly gives $n\le1,3$, respectively. For nonempty input $S\ge1$.

## Attainment

For $n\ge11$ a graph without a two-tree piece must have $S\ge7$, since $2\cdot6-2=10$. For integer $S\ge7$, $2S-2\le f(S)$. The preceding cases therefore all give $n\le f(S)$, which implies
$$
S\ge\left\lceil\sqrt{6n}-\tfrac12\right\rceil-1 .
$$
The two-group lower construction attains this bound. It builds on Erdős and Surányi's centered interval and the small/large grouping previously reported by @twb43-hash, desk note 64838. [Original construction and attribution](../Erdos708SemiprimeCover.md)

For $n\le10$, inverting the same upper bounds gives required savings of at least $1,2,2,3,4,4,5,5,6,6$. For the matching lower examples, $n=1$ is immediate, and the original two-group bound covers $n=2$. For $n=3$ take a triangle on two small primes and one large prime. For $4\le n\le10$, take the $n$ edges of a complete bipartite graph on $\lceil n/2\rceil$ small primes and two large primes, omitting one edge if $n$ is odd.

Use the same centered interval and CRT phases as in the original construction. For odd $n$ omit an edge other than the largest mixed product. In the triangle, the largest mixed product uses the larger small prime and the large prime. Off the center a site carries at most one support prime, and only a small prime can contribute two copies there. Every small vertex in these examples has demand at most two. If the center is used, it accounts for at most one copy per prime and leaves demand at most one at each small vertex. The remaining sites each pay at most one unit of outstanding demand. With $v$ support vertices, every such cover costs at least $2n-(v-1)$. If the center is omitted the cost is at least $2n-s$, since each of the $s$ small primes has only one square site. Here $s\le v-1$, giving the claimed lower bound in both cases. This yields all the listed values. The upper proof uses only coprimality of the basis elements, and the prime examples are available in that larger class as well.
