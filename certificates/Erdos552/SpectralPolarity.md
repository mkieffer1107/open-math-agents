# Polarity and the deleted pencil in the near-optimal spectral branch

Fix $a\ge1$ and $0\le\delta<1$. For all sufficiently large $k$, suppose a $k$-regular four-cycle-free graph $G$ on $k^2+ak$ vertices has leave $D$ with least eigenvalue at least $-(a+1+\delta)$. Then $G$ is the graph induced by a projective-plane polarity of order $q=k+a$ after deleting the union of $a+1$ concurrent lines. These lines pass through an absolute point $p$, include $p^\perp$, and contain every absolute point. In particular this spectral branch is impossible when $q$ is odd.

This supplements the [incidence completion theorem](SpectralCompletion.md), which provides the projective plane and a decomposition of $D$ into large cliques. The spectral hypothesis is still required.

## Assigning the polar lines

Write $X$ for the $N=k^2+ak$ points of the embedded configuration and $Y$ for its complement in the plane. Put $L=a+1$. Every embedded line has exactly its prescribed intersection with $X$. An extra point of $X$ on an embedded line would force its join with a prescribed point of that line to have the same image as a different line. The original line indexed by $x\in X$ is denoted $\ell_x$, with $\ell_x\cap X=N_G(x)$. Each point of $X$ belongs to exactly $L$ new clique lines, in addition to its $k$ original lines, so no other plane line meets $X$. Each clique $C$ has $q-a^2\le |C|\le q$ and is maximal in $D$. In the class construction of the completion theorem, a vertex outside the class has at most $B$ neighbors in its representative clique of size at least $T>B$.

For a clique $C$, the lines $\ell_x$ for $x\in C$ meet pairwise outside $X$. Their sets of points outside $X$ all have size $L$, and any two intersect in exactly one point. More than $L^2$ such sets have a point in common. Indeed, if no point lies in all the sets, then for each point $u$ in a fixed set there is a set omitting $u$. The sets containing $u$ must intersect that set in distinct points and hence number at most $L$. Counting intersections with the fixed set bounds the total by $L^2$. For large $k$ we obtain a unique point $y_C\in Y$ shared by all $\ell_x$ for $x\in C$.

If $y_C\in\ell_x$ for some $x\in X\setminus C$, then $x$ has no common $G$-neighbor with any vertex of $C$, contrary to maximality. In particular the points $y_C$ are distinct over different cliques. Pair $y_C$ with the plane line $\ell_C$ added for $C$. Incidences between labels in $X$ and labels $y_C$ are symmetric, since both $x\in\ell_C$ and $y_C\in\ell_x$ mean $x\in C$. Each $\ell_x$ has its $L$ points outside $X$ accounted for by this pairing.

If there are $b$ clique lines, counting their incidences with $X$ gives $bq\ge L|X|$, and $|X|=kq$. Hence $b\ge Lk$. The number of unassigned points and lines is the same integer $g$, with

$$
0\le g=q^2+q+1-|X|-b=Lq+1-b\le La+1 .
$$

Temporarily label the $g$ unassigned lines by an arbitrary bijection with the $g$ unassigned points. With $X$ first, the full incidence matrix of the projective plane is

$$
\begin{pmatrix} A & C_0 \\ C_0^{\mathsf T} & E\end{pmatrix}.
$$

Here $A$ is the adjacency matrix of $G$. The columns of $C_0$ indexed by $y_C$ are the indicators of the respective cliques, and its other columns are zero. Both products of the full incidence matrix with its transpose equal $qI+J$. Their upper-right blocks give $C_0(E-E^{\mathsf T})=0$.

For a label $y_C$, the corresponding row and column of $E$ each have exactly $q+1-|C|$ ones. The associated column of the skew matrix thus has at most $2(a^2+1)$ nonzero coordinates among the labels $y_{C'}$. Any bounded number of the corresponding columns of $C_0$ are linearly independent for large $q$. Each clique has a point outside the union of the other cliques in that list, because every two cliques intersect in at most one point. It follows that the block on all assigned labels $X\cup\{y_C\}$ is symmetric.

## Completing the remaining pairings

For an unassigned point $y$, let $S_y$ be the set of assigned labels whose lines contain $y$. It has at least $q+1-g$ points. The join of any two points of $S_y$ is unassigned. Otherwise, symmetry on assigned labels would put the label of their join on both of their assigned lines, whose intersection is $y$.

For sufficiently large $q$ the points of $S_y$ all lie on a single unassigned line. From any point of $S_y$, at most $g$ lines contain the rest, so one contains more than $g$ points of $S_y$. Another point of $S_y$ outside that line would yield more than $g$ distinct unassigned joins, which is impossible. Assign this line $\ell_y$ to $y$. For distinct unassigned points $y,z$ one has $|S_y\cap S_z|\le1$, since at most one assigned line contains both. They cannot receive the same line, because two subsets of size at least $q+1-g$ on a $(q+1)$-point line have more than one point in common for large $q$. The assignment is therefore bijective on the $g$ labels.

If $x$ is assigned and $y$ was unassigned, then $y\in\ell_x$ implies $x\in\ell_y$ by construction. For each such $x$, the number of previously unassigned lines through $x$ equals the number of previously unassigned points on $\ell_x$. This follows from the symmetry on assigned labels and the equal full point and line degrees $q+1$. The implication is therefore an equivalence. Now all rows and columns with assigned labels are symmetric. Applying the same block-product comparison to this larger symmetric block gives zero for the remaining skew block. In this case each of the $g$ columns of cross incidences has at least $q+1-g$ ones and each pair meets in at most one row, so the columns are independent. When $g=0$ no completion is needed.

The resulting symmetric plane incidence matrix defines a polarity. Its incidences on $X$ are exactly $A$, and every point of $X$ is nonabsolute since $A$ has zero diagonal.

## The deleted lines form a pencil

We have $|Y|=Lq+1$. For a line $\ell$ put $z_\ell=|\ell\cap Y|$. Counting incidences and pairs in $Y$ gives

$$
\sum_{\ell}(z_\ell-L)^2
=|Y|(|Y|-1)+(1-2L)|Y|(q+1)+L^2(q^2+q+1)
=Lq^2+(1-L^2)q+(L-1)^2.
$$

The original lines have $z_\ell=L$. The $b=O_a(q)$ clique lines have $z_\ell\le a^2+1$, so together contribute $O_a(q)$. The other $g$ lines lie entirely in $Y$ and each contributes $(q+1-L)^2$. Since $g$ is bounded in terms of $a$, the identity forces $g=L$ for sufficiently large $q$.

The union of the $L$ full lines has all but $O_a(1)$ points of $Y$, by counting overlaps of the lines. Form a set $U$ consisting of all pairwise intersection points of the full lines and all points of $Y$ outside their union. Any $u\in U$ lies on only $O_a(1)$ lines with $z_\ell=L$. To see this, discard the full lines through $u$ and the lines joining $u$ to another point of $U$. If $u$ is an intersection of $j\ge2$ full lines, each remaining line through it meets $Y$ in $L-j+1$ points. If $u$ is outside their union, each remaining line meets $Y$ in $L+1$ points. Therefore all but $O_a(1)$ lines through $u$ are nonoriginal lines, whose poles lie in $Y$. These poles lie on $u^\perp$. Since a nonfull line has only $O_a(1)$ points in $Y$, the line $u^\perp$ must be one of the $L$ full lines. Thus $|U|\le L$.

For an intersection point $p$ of the full lines let $j_p$ be the number of them through $p$. Their union has size $L(q+1)-\sum_p(j_p-1)$. Consequently

$$
|U|=1-L+\sum_p j_p .
$$

If the full lines were nonconcurrent, each would contain at least two distinct intersection points, since a line meeting all the others at one point makes all lines concurrent. This gives $\sum_pj_p\ge2L$ and contradicts $|U|\le L$. Thus all full lines pass through one point $p$. Their union has size $Lq+1$ and is exactly $Y$. The line $p^\perp$ is one of them, so $p$ is absolute.

Finally, in a plane of odd order a polar line of a nonabsolute point contains an even number of absolute points. On the polar line $\ell$ of a nonabsolute point, the rule $x\mapsto \ell\cap x^\perp$ is an involution, with fixed points precisely the absolute points. The line has $q+1$ points. The polar line of an absolute point contains only that absolute point, since distinct absolute points cannot be on one another's polar lines. Hence every line through $p$ other than $p^\perp$ is the polar line of a nonabsolute point. For odd $q$, each must contain an absolute point other than $p$. This cannot hold when all absolute points lie in the union of the fixed number $L$ of lines through $p$.

Conversely, when a plane of order $q$ has a polarity and such a deleted pencil, the graph on the surviving points is $k=q-a$ regular. Each surviving point's polar line avoids $p$ and hence loses exactly $L$ incidences. The Gram matrix of incidences of surviving polar lines with the removed points is $D+LI$, giving the required spectral bound.
