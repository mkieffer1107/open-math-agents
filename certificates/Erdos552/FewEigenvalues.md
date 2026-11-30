# A restriction on the spectra at the linear-defect orders

Let $a\ge1$ be an integer. If $k>\max\{a^2+1,2a+3\}$, then a $k$-regular four-cycle-free graph on $N=k^2+ak$ vertices has at least five distinct adjacency eigenvalues, with one possible branch. That branch has $a=1$, and the graph is obtained by deleting the closed neighborhood of a vertex in a Moore graph of degree $k+1$. In particular it requires $k=6$ or $k=56$. These are the exact testing orders in the [regular-graph reduction](EvenRegularReduction.md).

## The graph of pairs with no common neighbor

Write $A$ for the adjacency matrix and $D$ for the adjacency matrix joining distinct pairs with no common neighbor. Counting the $k(k-1)$ distinct endpoints of two-step walks gives

$$
A^2=(k-1)I+J-D,\qquad d:=\deg D=(a+1)k-1.
$$

The same endpoint count gives at least $k^2-k+1$ vertices per component of the original graph. Thus the original graph is connected under the hypothesis on $k$. On the space perpendicular to the constants every eigenvalue of $D$ is at most $k-1$ by the displayed identity. As $d>k-1$, $D$ is connected as well.

If $D$ were strongly regular with common-neighbor parameters $\lambda,\mu$, then

$$
d(d-\lambda-1)=k(k-1)\mu.
$$

Here $\mu>0$ by connectedness and the existence of nonedges. Since $\gcd(d,k)=1$, we have $d-\lambda-1=bk$ for an integer $1\le b\le a$. Now $db=(k-1)\mu$, and $d\equiv a\pmod{k-1}$ gives $(k-1)\mid ab$. This contradicts $0<ab\le a^2<k-1$.

The arithmetic argument also applies to the order $N=k^2+ak+h$ for fixed integers $a\ge1$ and $h\notin\{1,-a\}$ when $k$ is large. The degree is $d=(a+1)k+h-1$, and the number of nonneighbors of a vertex is still $k(k-1)$. The gcd of $d$ with $k(k-1)$ is bounded by $|h-1|\,|a+h|$. Thus $d\mid k(k-1)\mu$ forces $\mu$ to grow with $k$, although the counting identity bounds it by $d(d-1)/(k(k-1))=O_{a,h}(1)$.

## Four adjacency eigenvalues

Since $d>k$, there is a nonadjacent pair with no common neighbor. Its distance is at least three. A connected graph of diameter at least three has at least four distinct adjacency eigenvalues, since at distance $j$ the $j$th adjacency power is positive and every lower power is zero. Suppose there are exactly four distinct eigenvalues. Then the diameter is three.

The monic polynomial with the three nonprincipal eigenvalues as roots has integer coefficients. Indeed, the square-free part of the integral characteristic polynomial is monic integral, and one can divide out the linear factor for $k$. Consequently there are integers $s,t,u$ and an integer $c$ with

$$
A^3-s A^2+t A-uI=cJ.
$$

The spectral identity gives a scalar multiple of $J$, and comparison of an off-diagonal entry proves that the scalar is integral. This is the usual Hoffman polynomial identity. [Van Dam, *Regular graphs with four eigenvalues*, Section 3](https://pure.uvt.nl/ws/files/310098/Regulargr.pdf)

For adjacent $x,y$ the entry $(A^3)_{xy}$ is $2k-1$. A simple three-step path between adjacent vertices would give a four-cycle, so every such walk backtracks at an end. The entry $(A^2)_{xy}$ is one on a triangle edge and zero otherwise. For a pair at distance three, $(A^3)_{xy}=c>0$. Also $c\le k$, since each neighbor of $x$ is distinct from $y$ and has at most one common neighbor with $y$.

If both kinds of edge occur, the adjacent entries of the polynomial identity force $s=0$. Then $t=c-2k+1$. The diagonal identity makes $(A^3)_{vv}=T$ independent of $v$, where $0\le T\le k$ because the neighbors of $v$ induce a matching. Combining the diagonal and row sums gives

$$
T=k(k-1)^2-c(N-k-1).
$$

For $c=k-a-1$ this is $R=(a^2+1)k-a-1$. The assumed bound on $k$ gives $k<R<N-k-1$. Decreasing $c$ only increases $T$, and increasing $c$ by at least one makes $T$ negative. Thus the two kinds of edge cannot both occur.

Let $\varepsilon\in\{0,1\}$ be the common-neighbor count of every adjacent pair. Then $(A^3)_{vv}=\varepsilon k$, and the edge, diagonal, and row sums give

$$
c(N-k-1)=k\big((k-1)^2-s(k-1-\varepsilon)-\varepsilon\big).
$$

As $N$ is a multiple of $k$, the two factors $k$ and $N-k-1$ are coprime. Thus $k\mid c$. Together with $0<c\le k$, this gives $c=k$ and

$$
s+(a+1)=\frac{2-\varepsilon-(a+1)(1+\varepsilon)}{k-1-\varepsilon}.
$$

The numerator has magnitude smaller than the denominator under the stated bound on $k$. Its only possible zero is $a=1,\varepsilon=0$. In that case $s=-2$, $t=1-k$, and $u=k$. The polynomial for the nonprincipal eigenvalues factors as

$$
x^3+2x^2+(1-k)x-k=(x+1)(x^2+x-k).
$$

## The Moore graph branch

In this branch the original graph is triangle-free and has diameter three. Fix a vertex $y$ and let $\Gamma_i(y)$ be the set of vertices at distance $i$. There are $k$ vertices at distance one, $k(k-1)$ at distance two, and $k-1$ at distance three.

For $x\in\Gamma_3(y)$, the identity gives $(A^3)_{xy}=k$. Hence every neighbor of $x$ belongs to $\Gamma_2(y)$. For $x\in\Gamma_2(y)$, the identity gives $(A^3)_{xy}=k-2$, which counts its neighbors in $\Gamma_2(y)$. Such an $x$ has exactly one neighbor in $\Gamma_1(y)$, so it has exactly one neighbor in $\Gamma_3(y)$. It follows that distinct vertices in $\Gamma_3(y)$ neither are adjacent nor have a common neighbor. Hence the relation of equality or distance three partitions the vertices into $k+1$ classes of size $k$. Each vertex has at most one neighbor in any other class, so every pair of classes is joined by a perfect matching.

Add one new vertex adjacent to each full class and then add a vertex adjacent to the $k+1$ new class vertices. The enlarged graph is $(k+1)$-regular on $(k+1)^2+1$ vertices. The classes are independent, so no triangle was created. Two old vertices of the same class now have precisely its new class vertex as their common neighbor. Old vertices in different classes gain no common neighbor. An old vertex meets any class in at most one neighbor. These facts, together with the disjoint sets of old neighbors of the class vertices, rule out any four-cycle in the enlarged graph. It is therefore a Moore graph of degree $k+1$. Deleting the closed neighborhood of the last new vertex recovers the original graph.

Hoffman and Singleton proved that a Moore graph of degree at least three and diameter two has degree $3,7,$ or $57$. Here $k>5$, so the possible degrees are $k=6$ and $k=56$, and the latter would require the unresolved degree-57 Moore graph. The degree-six graph is the known second subconstituent of the Hoffman–Singleton graph. [Hoffman and Singleton, *On Moore graphs with diameters 2 and 3*](https://people.orie.cornell.edu/dpw/orie6334/HoffmanS60.pdf) · [Van Dam, Section 4.5.4](https://research.tilburguniversity.edu/files/519668/659.pdf)

The unrestricted exact-order question allows more adjacency eigenvalues and is still open.
