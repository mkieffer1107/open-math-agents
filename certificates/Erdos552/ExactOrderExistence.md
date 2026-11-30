# Even-regular witnesses at every exact coefficient

For every integer $a\ge1$, there are infinitely many even integers $k$ for which a $k$-regular four-cycle-free graph exists on exactly $k^2+ak$ vertices. The explicit characteristic-two constructions work at every power of two $q>a$, with $k=q-a$ for even $a$ and $k=q-a+1$ for odd $a$. Projective polarity graphs give additional subsequences for odd $a\ge3$.

| Coefficient | Field order $q$ | Valency $k$ |
| --- | --- | --- |
| Even $a$ | Power of two | $q-a$ |
| Odd $a$ | Power of two | $q-a+1$ |
| $a=3$, additional | Prime power congruent to $3$ modulo $4$ | $q-1$ |
| $a=5$, additional | Power of two | $q-2$ |
| $a=2b+1\ge7$, additional | Prime power of the same parity as $b$ | $q-b$ |

These existence subsequences hold for the arbitrary-graph exact testing orders in part (ii). That part asks, for each fixed $a$, for infinitely many **other** even $k$ at which these graphs do not exist. [Exact-order reduction](EvenRegularReduction.md)

The Lean theorem `Erdos552.AffineHubs.intervalWitness` constructs the entire interval of affine witnesses on labeled vertex sets. For a finite field of characteristic two with $q$ elements, every even $k\le q$ and $0\le t\le k$ give a $k$-regular graph on $kq+t$ vertices without a four-cycle, requiring $t>0$ when $k=q$. The proof constructs the required pairs within columns as well as the graph. [Checked Lean construction](AffineHubs.lean)

## Even coefficients

Let $a\ge2$ be even and choose $q>a$ a power of two. Put $k=q-a$ and choose $U\subseteq\mathbb F_q^\times$ of size $k$. On $U\times\mathbb F_q$, join $(x,y)$ to $(z,w)$ when $y+w=xz$. The relation is symmetric and has no loops, since $x^2\ne0$ for $x\in U$. Every vertex has one neighbor in each column $z\in U$, so the degree is $k$.

A common neighbor of $(x,y)$ and $(x',y')$ has column $z$ satisfying $(x-x')z=y-y'$. Distinct $x,x'$ determine at most one $z$, and $w$ is then forced. For equal $x,x'$ with $y\ne y'$, there are none. Thus the graph is four-cycle-free, and its order is $kq=k^2+ak$. This is the affine construction used in the [linear deficiency examples](GeneralDeficiencyTrace.md).

## Odd coefficients

Put $k=q-a+1$, where $q>a$ is a power of two. Use $k$ affine columns $x\in U\subseteq\mathbb F_q$, with $q$ vertices $(x,y)$ in each column. Choose each $x$ nonzero when $a>1$. When $a=1$ use all $q$ columns. For each $x$ add one vertex $h_x$.

Between distinct affine columns, use $y+w=xz$ as before. In each column $x\ne0$ choose $a-1$ vertices that form a union of pairs $(x,y),(x,y+x^2)$. This is possible because adding $x^2$ partitions the column into pairs and $a-1$ is even. Keep the edge of each chosen pair. Join $h_x$ to every affine vertex of its column outside the chosen pairs. At $a=1$ there are no chosen pairs, including in column zero, and each $h_x$ is joined to its entire column.

Every affine vertex has $k-1$ neighbors in other columns and one neighbor from its pairing or from $h_x$. The degree of $h_x$ is $q-(a-1)=k$. The order is $k(q+1)=k^2+ak$.

Two affine vertices in different columns have at most one common affine neighbor, by the earlier equation, and cannot share any $h_x$. Two different affine vertices in the same column have no common affine neighbor and can share only their $h_x$. Vertices $h_x$ have pairwise disjoint neighborhoods. The common neighbors of an affine vertex and $h_x$ are affine vertices in column $x$, and the affine vertex has at most one neighbor in that column. Thus the graph contains no four-cycle.

These affine and added vertices are points $(x:y:1)$ and $(1:x:0)$ of the projective plane, respectively. All the edges are orthogonality edges for $B((x,y,z),(x',y',z'))=xx'+yz'+zy'$. For $a=1$ the construction deletes the absolute point $(0:1:0)$ and the within-column perfect matchings from its polarity graph.

### Consecutive orders at fixed degree

More generally, fix a power of two $q$ and an even integer $2\le k<q$. Choose $k$ nonzero columns and add a vertex $h_x$ on any $t$ of them, $0\le t\le k$. On a column with an added vertex, keep $q-k$ of its affine vertices in matching pairs and join the other $k$ to $h_x$. On a column without an added vertex, keep the entire matching $y\leftrightarrow y+x^2$. Every affine vertex still has exactly one neighbor within its own column or at its added vertex. All the preceding common-neighbor bounds hold. This supplies a $k$-regular four-cycle-free graph at **every order from $kq$ through $k(q+1)$**.

At $k=q$, take all columns and include an added vertex on column zero, which has no affine matching. The other columns allow either choice. This supplies every order $q^2+1$ through $q^2+q$ at degree $q$. The resulting lower colorings recover Parsons's known Ramsey values on $q^2-q+1\le n\le q^2$. [Parsons, *Ramsey graphs and block designs I*](https://doi.org/10.1090/S0002-9947-1975-0396317-X) · [Zhang, Chen and Cheng, *Polarity graphs and Ramsey numbers for four-cycles versus stars*](https://www.sciencedirect.com/science/article/pii/S0012365X1630406X)

## Additional shifts from polarity graphs

The remaining constructions work for sufficiently large $q$. They use the projective-plane graphs of Brown and Erdős, Rényi and Sós. For a nondegenerate symmetric bilinear form $B$ on $\mathbb F_q^3$, the vertices are the points of $\mathrm{PG}(2,q)$ and distinct points $x,y$ are adjacent when $B(x,y)=0$. The polar line $x^\perp$ has $q+1$ points. A point is absolute if it lies on its polar line, giving degree $q$. Every other point has degree $q+1$. Any two distinct polar lines meet in one point, so every pair of vertices has at most one common neighbor. [Brown](https://doi.org/10.4153/CMB-1966-036-2) · [Erdős, Rényi and Sós](https://real.mtak.hu/110437/)

For $a=2b+1\ge3$, use $q=k+b$. The initial order is $q^2+q+1$, so deleting $b^2+b+1$ points gives exactly $k^2+ak$. The deletions below ensure minimum degree at least $k+1$. Since $k$ is even, the spanning factor theorem gives a $k$-regular subgraph for all sufficiently large $k$. To apply it, take $d=k+1$ and $A=a$, and note that $k^2+ak\le d^2+Ad$. The factor theorem is the even-degree consequence of Tutte's criterion proved in the [regular-graph reduction](EvenRegularReduction.md). [Tutte, *The factors of graphs*](https://doi.org/10.4153/CJM-1952-028-2)

### Coefficient three

Take $q\equiv3\pmod4$ a prime power and $k=q-1$. Use the dot product and delete the three coordinate points. The polar line of a coordinate point has no absolute point, since $s^2+t^2=0$ has no nontrivial solution over $\mathbb F_q$. The unique intersection of two different coordinate polar lines is the third coordinate point, which is also deleted. Hence every retained absolute point loses no neighbors and every retained nonabsolute point loses at most one. The remaining minimum degree is at least $q=k+1$.

### Coefficient five

Take $q$ a power of two and $k=q-2$. Use the characteristic-two form above. Each absolute point has a polar line through $u=(1:0:0)$. Choose seven points other than $u$, with no three on a line and no two on a line through $u$. A greedy choice works for large $q$. At each step the previous pairs and the lines from $u$ to previous points forbid only a bounded number of lines, each containing $q+1$ of the $q^2+q+1$ points.

After deleting the seven points, every retained absolute point loses at most one neighbor, and every retained nonabsolute point loses at most two. The minimum degree is at least $q-1=k+1$.

### Larger odd coefficients

Let $a=2b+1$ with $b\ge3$ and choose a prime power $q$ of the same parity as $b$. This makes $k=q-b$ even. Use the dot-product polarity and delete $b^2+b+1$ points with no three on a line. Such a set exists for sufficiently large $q$ by the same greedy argument using just lines through earlier pairs. Each retained vertex loses at most two neighbors, so the minimum degree is at least $q-2\ge k+1$.
