# A cubic graph of missing pairs at 124 leaves

A four-cycle-free graph on 136 vertices with minimum degree at least twelve must be 12-regular. A vertex of degree thirteen would have at least $13\cdot11>135$ distinct other vertices reached in two steps. Such a graph would give $R(C_4,K_{1,124})=137$. The unpunctured 135-point polarity construction gives the lower bound 136. [Polarity construction](PolarityPuncture.md)

Suppose the 136-vertex graph exists. Write $A$ for its adjacency matrix and let $D$ join pairs of distinct vertices having no common neighbor. Each vertex reaches $12\cdot11=132$ distinct others in two steps, so $D$ is cubic and
$$
A^2=11I+J-D,\qquad AD=DA.
$$

## Bare edges and far vertices

The neighbors of any vertex induce a matching. An edge lies in both graphs precisely when it belongs to no triangle. Call it bare. The number of bare edges at a vertex is even, since each triangle uses two incident edges, and is at most three by cubicity of $D$. Let $L$ be the number of vertices with two bare edges, and call those vertices low. Call the other vertices high. The low vertices each lie in five triangles, the high vertices in six. Counting vertex-triangle incidences shows $3\mid L$.

Write $F_v$ for the vertices at distance greater than two from $v$. It has size one at a low vertex and three at a high vertex. At a low $v$, let $f$ be its sole far vertex. For each neighbor $u$, form its block $U_u=N(u)\setminus N[v]$. Distinct blocks are disjoint and, together, they contain all vertices at distance two from $v$. Suppose that $u$ is matched to $u'$ within $N(v)$. There are no edges from $U_u$ to $U_{u'}$, since such an edge would form a four-cycle through $u,u'$. A vertex of $U_u$ can have at most one neighbor in each block because two would have two common neighbors.

If $u$ were low, both its bare neighbors would belong to $U_u$ and would have no neighbor in their own block. Each has just one neighbor in $N(v)$, namely $u$. Its other eleven neighbors would have to lie in the ten available other blocks or at $f$, so both bare neighbors would be adjacent to $f$. This gives $u$ and $f$ two common neighbors. Thus every triangle-neighbor of a low vertex is high. In particular the induced graph on low vertices consists of disjoint bare cycles of length at least five. Every low vertex has ten high neighbors, and a high vertex has at most one low neighbor in each of its six triangles. Hence
$$
10L\le6(136-L).
$$

## Inertia from nonbacktracking walks

On the orthogonal complement of the constant vector, all adjacency eigenvalues $\theta$ satisfy $8\le\theta^2\le14$. Let $s$ be the sum of their signs. There are 135 such eigenvalues, so $s$ is odd. The principal eigenspace of $A$ contributes $12/\sqrt8$ to $\operatorname{tr}(A(11I-D)^{-1/2})$. Expanding the inverse square root on the other eigenspaces gives
$$
s\sqrt{11}+12\sqrt{11/8}
=\sum_{j\ge0}\frac{\binom{2j}{j}}{44^j}\operatorname{tr}(AD^j).
$$
The series converges absolutely since $D$ has spectral radius three.

The first two nonconstant traces admit local counts. We have $\operatorname{tr}(AD)=2L$. For an edge $uv$ of the original graph, a common $D$-neighbor of $u,v$ must be far from both. Indeed, if it were adjacent to either, the other would have a common neighbor with it. Thus
$$
T=\operatorname{tr}(AD^2)=2\sum_v e_A(F_v),\qquad
0\le T\le6(136-L).
$$
Also $T+L\equiv1\pmod5$. In fact $A^4=(11I-D)^2+152J$, so $\operatorname{tr}(A^5)=-44L+T+152\cdot12\cdot136$. Cyclic rotation in groups of five shows $5\mid\operatorname{tr}(A^5)$, since a simple loopless graph has no constant closed walk.

Let $B_i$ count walks of length $i$ in $D$ that never immediately reverse an edge. Then $B_0=I$, $B_1=D$, $DB_1=B_2+3B_0$ and $DB_i=B_{i+1}+2B_{i-1}$ for $i\ge2$. Thus any $D^j$ is a nonnegative combination of the $B_i$. In particular $\operatorname{tr}(AB_0)=0$, $\operatorname{tr}(AB_1)=2L$, $\operatorname{tr}(AB_2)=T$, and for $i\ge3$ the trace is between zero and $136\cdot3\cdot2^{i-1}$. The tail of the power series for $j>18$ is between zero and $136(3/11)^{19}/(1-3/11)$.

Using these rational enclosures for all the possible $s,L,T$ leaves $s=-3$ with $L\in\{15,18,\ldots,42\}$, or $s=-1$ with $L\in\{105,108,111,114\}$. The low-high incidence inequality eliminates the latter branch. Thus $A$ has exactly **67 positive and 69 negative eigenvalues**, and the bare cycles cover **between 15 and 42 vertices**, in multiples of three. The [rational verifier](verify_cubic_inertia.py) reproduces the bounds, including outward rounding of the two square roots using integer square roots.

## A nonquadratic leave eigenvalue is necessary

If $\mu$ is a nonprincipal eigenvalue of $D$ and $11-\mu$ is nonsquare in $\mathbb Q(\mu)$, conjugation pairs the two roots $\theta=\pm\sqrt{11-\mu}$ in the spectrum of $A$. Their contributions to both the trace and $s$ cancel. For integral $\mu\in[-3,3]$, only $\mu=2$ can contribute, through $\theta=\pm3$. Nor can an irrational quadratic $\mu$ contribute. Its two square-root conjugates in its quadratic field would lie in $[-\sqrt{14},-\sqrt8]\cup[\sqrt8,\sqrt{14}]$. Two genuinely quadratic conjugates in the same interval cannot differ by less than one, since their squared difference is the positive integer discriminant. Opposite signs make the absolute value of their trace less than one, hence zero, which would make their squares equal and $\mu$ rational.

Consequently the eigenvalue $2$ and all eigenvalues of algebraic degree at most two cannot account for the observed inertia and trace on their own. Trace zero would require imbalance $-4$ between $+3$ and $-3$, whereas the nonprincipal sign sum is odd. The leave must have an eigenvalue of degree at least three for which $11-\mu$ is square in its real number field and the two square-root multiplicities differ.

There is exactly one possible irreducible cubic factor of $A$, up to replacing each root by its negative. Its polynomial is
$$
p(x)=x^3-4x^2-8x+34,
$$
and $\mu=11-x^2$ then has polynomial $y^3-y^2-5y+1$. To see this, first observe that three distinct conjugates in a single one of the two allowed intervals would have a positive integral discriminant strictly less than one. Choose the sign giving two positive roots $x,y$ and one negative root $-z$. Their magnitudes lie between $\sqrt8$ and $\sqrt{14}$. For the monic polynomial $X^3-tX^2+uX+v$ this gives $2\le t\le4$, $-20\le u\le-2$, and $23\le v\le52$. The [exact enumeration](verify_cubic_factors.py) uses rational outer enclosures of both intervals, the signs of the polynomial and derivative at their endpoints, and the discriminant. It excludes the reducible cases with roots $\pm3$. Only $p$ survives. Its three roots lie in the required intervals, as can also be seen by evaluating it at $-3,-57/20,31/10,33/10,37/10$. It is irreducible since its only possible integral roots in those intervals are $\pm3$.

In particular, if all leave factors of degree four and above have balanced square-root multiplicities, let $a$ be the multiplicity of $+3$ minus that of $-3$, and $b$ the multiplicity of $p$ minus that of its sign reversal. The adjacency trace and sign sum give $3a+4b=-12$ and $a+b=-3$. Thus $a=0$ and $b=-3$. Over the three roots of $p$, Newton's identities yield $\sum x\mu=-14$ and $\sum x\mu^2=-8$. Including the principal eigenpair gives $2L=36-14b=78$ and $T=108-8b=132$. Every candidate with $(L,T)\ne(39,132)$ must therefore have an unbalanced leave factor of degree at least four.

## Automorphisms

The graph is connected, since the 132 distinct other vertices at the ends of two-step paths from each vertex could not fit in two different components. An automorphism of prime order 17 fixing one vertex fixes its twelve neighbors, since its orbits there have size one or seventeen. Induction along paths gives the identity. A nonidentity automorphism of order 17 would therefore act freely, forcing $17\mid L$ on the invariant set of low vertices. The permitted values of $L$ exclude this. In particular the graph cannot be vertex-transitive, since transitivity on 136 vertices would make 17 divide the group order.

If the cubic graph $D$ is connected, the same fixed-point argument on its three-element neighborhoods shows that every automorphism of $A$ of prime order greater than three would have to act freely. That prime would divide 136, leaving only 17, already excluded. Under this additional connectedness assumption the automorphism group of $A$ therefore has order divisible only by 2 and 3.
