# Incidence embeddings at the largest nearby plane order

Fix an integer $a\ge1$. Let $G$ be a $k$-regular four-cycle-free graph on $N=k^2+ak$ vertices, with adjacency matrix $A$. Suppose its adjacency incidences embed in a projective plane of order $q=k+a$. The point and line labels may be chosen independently, and incidences of the plane may be omitted. For all sufficiently large $k$ the given assignment of points to lines extends to a polarity of this plane that contains $G$ as a subgraph on the assigned points.

There is no general embedding theorem into a projective plane of order $k+a$ for such graphs. At $a=1$, an explicit characteristic-two family has too many large adjacency eigenvalues for an embedding into any plane of order $k+1$. This holds even when independent labels and omitted incidences are allowed.

## The number of additional incidences is subquadratic

Write $X$ for the chosen point set, $\ell_x$ for the chosen line labeled by $x\in X$, and $B_{xy}=\mathbf 1_{\{x\in\ell_y\}}$. Thus $A\le B$ entrywise. Let $Y$ and $\mathcal Z$ denote the unchosen points and lines. Both have size $t=(a+1)q+1$, since $|X|=kq$. Put $L=a+1=q+1-k$.

The number of additional incidences in $B$ is

$$
\sum_{x,y}(B_{xy}-A_{xy})
=LN-(q+1)t+e(Y,\mathcal Z)
=e(Y,\mathcal Z)-(L^2+1)q-1 .
$$

This follows by counting all incidences of the chosen points and subtracting those on unchosen lines. The incidence graph between $Y$ and $\mathcal Z$ is four-cycle-free with parts of size $t$. Counting pairs of neighbors and applying the mean-square inequality gives $e(Y,\mathcal Z)^2\le t e(Y,\mathcal Z)+t^2(t-1)$. In particular $B-A$ has $O_a(k^{3/2})$ nonzero entries.

## A single asymmetric incidence would force quadratically many

Call $(x,y)$ an arc if $B_{xy}=1$ and $B_{yx}=0$. Since $A$ is symmetric, $x,y$ are nonadjacent in $G$. They have no three-edge walk in $G$. Such a walk $x,z,w,y$ would place both $x$ and $w$ on the two distinct lines $\ell_z$ and $\ell_y$. In particular no $z\in N_G(x)$ has a common $G$-neighbor with $y$.

For every $z\in N_G(x)$, form the join of $y$ and $z$. These lines are distinct because $z$ lies on $\ell_x$ and $y$ does not. At most $L$ are outside the $k$ chosen lines indexed by $N_G(y)$. For each of the other joins, write $\ell_w$ for that line, so $w\in N_G(y)$. We have $B_{zw}=1$. If $B_{wz}=1$, then both $x,w$ lie on both $\ell_z,\ell_y$, which are distinct since $z\ne y$. Therefore $(z,w)$ is another arc.

Give the arcs the graph structure of adjacency in both coordinates. The preceding construction gives minimum degree at least $k-L$ in this graph. It has no four-cycle. For two distinct arcs with different first and different second coordinates, each coordinate of a common neighbor is unique by four-cycle avoidance in $G$. If they share first coordinate $x$ and have distinct second coordinates, a common neighbor's second coordinate $w$ is unique. Two possible first coordinates $z,z'$ would lie on both $\ell_x$ and $\ell_w$, forcing $w=x$. This is impossible since $w$ is a $G$-neighbor of an endpoint $y$ of the arc $(x,y)$, and $x,y$ are nonadjacent. If they share second coordinate $y$ and have distinct first coordinates, the first coordinate $z$ of a common neighbor is unique. Two possible second coordinates $w,w'$ would give two distinct lines $\ell_w,\ell_{w'}$ through $z$ and $y$. Here $z\ne y$ because $z$ neighbors the first coordinate of an arc ending at $y$, and the endpoints of an arc are nonadjacent.

A nonempty graph of minimum degree $k-L$ and no four-cycle has at least $(k-L)(k-L-1)+1$ vertices by counting distinct two-step endpoints from a vertex. The arcs are among the additional incidences in $B$, whose number is $O_a(k^{3/2})$. Hence there are no arcs for large $k$ and $B$ is symmetric.

## Extending the partial symmetry

Each chosen point is on at most $L$ unchosen lines, and each chosen line contains at most $L$ unchosen points. A missing line is called good if it has more than $3q/4$ chosen points. A missing point is good if it is on more than $3q/4$ chosen lines.

Let $\ell$ be a good missing line and put $C=\ell\cap X$. The lines $\ell_x$ for $x\in C$ meet pairwise at missing points. An intersection in $X$ would, by symmetry of $B$, put two points of $C$ on a chosen line. Each $\ell_x$ contains at most $L$ missing points. A family of more than $L^2$ sets of size at most $L$ which pairwise intersect once has a common point. Indeed, if no point is common to all sets, choose a set omitting each point of a fixed member in turn. The sets through that point meet its omitting set in distinct points, so at most $L$ pass through each point of the fixed member. Apply this to the missing point sets of the $\ell_x$. They have a unique common point $y$.

There is no other chosen line $\ell_z$ through $y$. If there were, the join of $z$ and each $x\in C$ would be missing by the same symmetry argument. These joins are distinct because $z\notin\ell$, contrary to the bound $L$ on the number of missing lines through $z$. Thus the chosen lines through $y$ have labels exactly $C$. In particular $y$ is good. The dual argument assigns the unique good missing line to each good missing point, giving a bijective assignment.

The number $g$ of unassigned points and lines is bounded in terms of $a$. Each bad line has at least $q/4$ missing points. The union of the missing point sets of $m$ bad lines has size at least $mq/4-\binom m2$. Taking $m=4L+1$ would exceed $t$ for large $q$. Thus there are at most $4L$ bad lines, and the dual bound applies to points.

Temporarily pair the unassigned points and lines arbitrarily, and write the plane incidence matrix in blocks indexed by the chosen labels, the good pairs, and the unassigned labels:

$$
\begin{pmatrix}
B & C & U\\
C^{\mathsf T} & E & V\\
W & Z & T
\end{pmatrix},
$$

The assigned good pairs account for the transpose blocks $C,C^{\mathsf T}$. Comparing the chosen-by-good blocks of the two Gram identities for a projective-plane incidence matrix gives

$$
C(E^{\mathsf T}-E)=W^{\mathsf T}Z-UV^{\mathsf T}.
$$

To deduce symmetry on the good pairs, take one column of this identity. The left side combines fewer than $q/2+2$ columns of $C$, since the row and column of $E$ for a good pair each have fewer than $q/4+1$ ones. The right side combines columns of $W^{\mathsf T}$ and $U$, supported on the chosen lines through a bad point and the chosen points of a bad line. Each of the left-hand columns corresponds to the chosen points on a good line and, equivalently, to the chosen line labels through its paired point. It meets each column of $U$ in at most one position, since distinct plane lines meet once. It meets each column of $W^{\mathsf T}$ in at most one position, since only one chosen line can pass through the good and bad point. It also meets every other left-hand column in at most one position. Each good column has more than $3q/4$ positions. For large $q$ it therefore contains a position outside all other columns used on either side, since the sum of the other column count and $2g$ is at most $q/2+2+2g$. Evaluation there forces its coefficient to vanish. Thus $E$ is symmetric.

At this point the incidence relation on all assigned labels is symmetric. For an unassigned point $y$, let $S_y$ be the set of assigned labels whose lines contain $y$. It has at least $q+1-g$ members. The joins of any two members of $S_y$ are unassigned lines, since the label of an assigned join would lie on both assigned lines through $y$. Starting at one member of $S_y$, one of the at most $g$ unassigned joins contains more than $g$ of its members for large $q$. Another member off this line would give more than $g$ distinct unassigned joins. Hence $S_y$ lies on a single unassigned line.

Assign that line to $y$. Distinct unassigned points have $S_y$ sets intersecting in at most one label, so they cannot receive the same line of size $q+1$ for large $q$. The assignment is therefore a bijection. It is symmetric across assigned and unassigned labels, since the implication from the definition of $S_y$ is an equivalence by counting the full degree $q+1$ on each assigned row and column. The remaining skew block vanishes by the Gram comparison. The $g$ cross-incidence columns are independent because each has at least $q+1-g$ ones and any two meet at most once. Thus the full plane incidence matrix with this pairing is symmetric, which gives the claimed polarity. If $g=0$ the last step is unnecessary.

## An obstruction to a maximal-order embedding

Let $k$ be a power of two and use the coefficient-one graph of the [affine hub construction](ExactOrderExistence.md). The affine vertices are $(x,y)\in\mathbb F_k^2$, with edges between different columns $x,z$ given by $y+w=xz$. Each column also has a hub joined to its entire column. The graph is $k$-regular and four-cycle-free on $k^2+k$ vertices.

In any incidence embedding into a plane of order $q=k+1$, the matrix $B-A$ would have rank $O(k^{3/2})$ as shown above. The incidence matrix of the ambient plane has singular norm $\sqrt q$ off the constants. In detail, the Gram matrix on the selected point rows with all lines retained is $qI+J$. Thus for $u$ perpendicular to the constants and satisfying $(B-A)^{\mathsf T}u=0$,

$$
\|A u\|=\|B^{\mathsf T}u\|\le\sqrt q\|u\|.
$$

The number of nonprincipal eigenvalues of $A^2$ strictly above $q$, counted with multiplicity, is consequently at most $\operatorname{rank}(B-A)$.

We now show that there are quadratically many such eigenvalues. For each nontrivial additive character $\chi:\mathbb F_k\to\{-1,1\}$, the functions $g(x)\chi(y)$ on affine vertices, extended by zero on the hubs, form an invariant $k$-dimensional subspace. These subspaces are mutually orthogonal and perpendicular to the constants. On such a subspace the adjacency matrix is $H=W-D_\chi$, where

$$
W_{xz}=\chi(xz),\qquad (D_\chi)_{xx}=\chi(x^2).
$$

Set $P=WD_\chi/\sqrt k$ and $T=P+P^{\mathsf T}$. Character orthogonality gives $W^2=kI$, so $P$ is orthogonal and

$$
H^2=(k+1)I-\sqrt k\,T,\qquad \|T\|\le2.
$$

The diagonal of $WD_\chi$ consists of ones, so $\operatorname{tr}T=2\sqrt k$. Also $(P^2)_{xx}=k^{-1}\chi(x^2)\sum_z\chi(z^2)=0$, since squaring permutes the field. Hence $\operatorname{tr}T^2=2k$. If $\theta_i$ are the eigenvalues of $T$, then $\sum_i|\theta_i|\ge\tfrac12\sum_i\theta_i^2=k$. The total magnitude of the negative $\theta_i$ is at least $(k-2\sqrt k)/2$. Since each has magnitude at most two, there are at least $(k-2\sqrt k)/4$ negative eigenvalues, giving at least that many eigenvalues of $H^2$ above $k+1$.

The $k-1$ character subspaces therefore contribute $\Omega(k^2)$ eigenvalues above $q$, contradicting the rank bound. This rules out the top-order projective embedding for all sufficiently large fields in this family. The graph does have a polarity representation in the smaller plane of order $k$.
