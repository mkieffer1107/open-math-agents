# The square-degree exception in the four-cycle versus star bound

For each integer $k\ge5$ there is no simple four-cycle-free $k$-regular graph on $k(k-1)+3$ vertices. Consequently, for every integer $q\ge4$,

$$R(C_4,K_{1,q^2+2})\le q^2+q+3.$$

For $r=2^j$, $j\ge3$, the matching construction with $q=r-1$ gives equality. In particular the Ramsey numbers at 227, 3,971 and 65,027 leaves are 243, 4,035 and 65,283. The argument below closes the case where $k=q+1$ is an even square at least 16. The prior cyclotomic proof handles the other degrees, using the separate deficiency-cycle classification and lift certificates at $k=12$. The Ramsey lower bound follows from Parsons and Boza and also from the explicit graph construction. [Cyclotomic obstruction, lower bound and credits](CyclotomicDefectTwo.md) · [Degree-twelve certificates](HexagonLift.md)

## An involution on even cycles

Suppose $A$ is the adjacency matrix of a simple four-cycle-free $k$-regular graph on $N=k(k-1)+3$ vertices. Let $D$ join pairs of different vertices with no common neighbor. Every pair has at most one common neighbor. From each vertex the $k(k-1)$ endpoints of two-edge walks that do not return are distinct, so $D$ consists of disjoint cycles. With $J$ the all-ones matrix,

$$A^2=(k-1)I+J-D,\qquad AD=DA.$$

The second identity follows because $A$ has constant row and column sums. Orient each cycle of $D$ and let $T$ advance each vertex one step. Define $C_h=T^h+T^{-h}$. Then $C_0=2I$, $C_1=D$, and $C_{h+1}=D C_h-C_{h-1}$. Thus each $C_h$ is a polynomial in $D$.

Suppose at least one cycle is even, and let $L$ be the least common multiple of all cycle lengths. The permutation $P=T^{L/2}=C_{L/2}/2$ commutes with $A$, so it is an automorphism. It fixes whole cycles and interchanges opposite points on every other cycle. At least one cycle moves, by the definition of $L$. Since $N$ is odd, at least one odd cycle exists and is fixed. Write $F$ for the fixed vertices.

For any moved vertex $x$, its mate $Px$ is at distance half the length of its even cycle in $D$. That distance is at least two. Hence $x$ and $Px$ have exactly one common neighbor in the original graph. Their common neighbor is fixed, since $P$ interchanges the two vertices. Conversely every fixed neighbor of $x$ is also a neighbor of $Px$. Thus **each moved vertex has exactly one fixed neighbor**.

## The induced graph on the fixed points

Write $B=A[F,F]$, let $D_F=D[F,F]$, and let $d_i$ be the degree of $i$ in $B$. For a pair of distinct fixed vertices, its unique common neighbor, when it has one, is itself fixed. Also $D$ has no edge between $F$ and its complement. It follows that

$$B^2=\operatorname{diag}(d_i-1)+J_F-D_F,\qquad BD_F=D_FB.$$

Commuting $B$ with its square gives $(d_i-d_j)(1-B_{ij})=0$. The complement of the graph on $F$ is connected. Indeed, if the complement has two components of size at least two, all edges between them in $B$ give a four-cycle. A singleton component would give a universal vertex in $B$. Some edge of $D_F$ avoids that vertex because $D_F$ is a nonempty union of cycles. The endpoints of this edge would have the universal vertex as a common neighbor. These contradictions also apply when the complement has more than two components.

Consequently all $d_i$ equal some $s$. Row sums in the identity for $B^2$ yield $|F|=s(s-1)+3$. Counting edges between fixed and moved vertices yields

$$N-|F|=(k-s)|F|.$$

There are moved vertices, so $s<k$. Substitution gives

$$0=k(k-1)+3-(s(s-1)+3)(k-s+1)
  =(k-s)(k-s^2+2s-4).$$

In particular any such graph with an even deficiency cycle satisfies $k=(s-1)^2+3$. If $k=d^2\ge16$, then $d^2-(s-1)^2=3$ is impossible: the two positive factors $d-|s-1|$ and $d+|s-1|$ of three would have sum $2d=4$.

## At least one cycle is even in square degree

Let $k=d^2$ be even with $d\ge4$, so $q=k-1\equiv3\pmod4$. We recall the precise spectral consequence of the cyclotomic calculation. Apart from the principal eigenvector of $A$ with eigenvalue $k$, the trace of $A$ on each $D$-eigenspace vanishes unless the $D$-eigenvalue is $-1$. Indeed the only candidates from the local square tests are the rational squares among $q-2,q+1,q+2$. Only $q+1=d^2$ is a square here, and it corresponds to the cycle roots of unity of order three. The eigenvalues at all other cycle roots occur in opposite pairs with equal multiplicity. Since $A$ has trace zero, the trace left over on the $-1$ eigenspace is $-k$. In particular some cycle has length divisible by three. [Local square tests and conjugate multiplicities](CyclotomicDefectTwo.md)

The polynomial $C_h$ has value two on the constant vector, and on the $D$-eigenspace of eigenvalue $-1$ has value $2\cos(2\pi h/3)$. Hence $\operatorname{tr}(A C_h)=3k$ whenever $3\nmid h$.

If all cycle lengths were odd, $L$ would be odd and divisible by three. Taking $h=(L-1)/2$ gives $3\nmid h$. On an odd cycle the diagonal block $U$ of $A$ is invariant under simultaneous cyclic translation of its two indices. On this cycle the identity $AD=DA$ gives

$$U_{i+1,j+1}-U_{ij}=U_{i,j+2}-U_{i-1,j+1}.$$

The left difference depends only on $i+j$ modulo the cycle length. It vanishes for $i=j$ because loops are absent. Since the length is odd, every residue is $2i$ for some $i$, proving the invariance.

Positive trace now requires an $A$-edge from some cycle vertex $i$ to $i+h$, with orientation reversible because $A$ is symmetric. Simultaneous translation supplies the edge from $i+h$ to $i+2h=i-1$. This gives the $D$-adjacent pair $i,i-1$ a common neighbor, a contradiction. An even cycle must therefore exist, and the fixed-point argument rules it out. This proves the square-degree case. The degree-four exception is genuine: the known Ramsey number at eleven leaves is 16. [Boza, exact values and bounds](https://arxiv.org/html/2409.12770v2)
