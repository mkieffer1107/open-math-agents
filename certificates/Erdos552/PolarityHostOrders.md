# Restrictions on projective representations near the minimum order

Fix a real constant $a\ge0$. Suppose a projective plane of order $q$ contains a configuration of nonempty point and line sets, each of size at most $k^2+ak$, with at least $k$ selected incidences at every point and every line. Selected incidences may be any subset of the geometric incidences between the two sets. Then

$$
(q-k)(k-1-\sqrt q)\le ak+\sqrt q.
$$

For sufficiently large $k$, this implies that either $k-1\le q\le k+\lfloor a\rfloor$, or $q\ge(k-1)^2-(2a+3)$.

If the host plane is Desarguesian, the configuration lies entirely in a subplane of order in $[k-1,k+\lfloor a\rfloor]$. If the lines of the configuration are the polar lines of its points, the host polarity restricts to this subplane. Consequently, for each fixed $a$, there are infinitely many even $k$ for which no Desarguesian plane of any order supplies a configuration with the required bounds.

## The spectrum of the host

Let $V=q^2+q+1$ be the number of points of the host. Its point-line incidence matrix $B$ has row and column sums $q+1$. Distinct lines meet exactly once, and two points have one common line, so $BB^\top=B^\top B=qI+J$. On the space perpendicular to the all-ones vector, its operator norm is $\sqrt q$.

Let $x,y$ be the indicators of the $m$ points and $n$ lines. There are at least $k\max(m,n)\ge k\sqrt{mn}$ selected incidences. The projections perpendicular to the all-ones vector have squared norms $m-m^2/V$ and $n-n^2/V$. By the spectral bound, followed by the arithmetic-mean inequality applied to the two square-root terms,

$$
k\le\frac{x^\top By}{\sqrt{mn}}
\le(q+1)\frac{\sqrt{mn}}{V}+\sqrt q\sqrt{(1-m/V)(1-n/V)}
\le\sqrt q+(q+1-\sqrt q)\frac{m+n}{2V}.
$$

Since $V=(q+1-\sqrt q)(q+1+\sqrt q)$, we obtain

$$
\frac{m+n}{2}\ge(k-\sqrt q)(q+1+\sqrt q)
 = k^2+(q-k)(k-1-\sqrt q)-\sqrt q.
$$

The host maximum degree gives $q\ge k-1$. For $k\le q\le 2k$ the displayed inequality bounds $q-k$ by $(ak+\sqrt{2k})/(k-1-\sqrt{2k})=a+o(1)$. Since $q-k$ is an integer and $a$ is fixed, this gives $q-k\le\lfloor a\rfloor$ for all large $k$. For $2k<q\le(a+2)k$, the product on the left is at least $k(k-1-\sqrt{(a+2)k})>ak+\sqrt q$ for large $k$. For $(a+2)k<q\le(k-2)^2$, it is greater than $(a+1)k>ak+\sqrt q$. Finally, if $(k-2)^2<q<(k-1)^2$, let $h=(k-1)^2-q$. Then

$$
(q-k)(k-1-\sqrt q)=\frac{(q-k)h}{k-1+\sqrt q}
\ge\frac{(k^2-5k)h}{2k}.
$$

The right side of the claimed inequality is less than $(a+1)k$, so $h\le 2(a+1)/(1-5/k)<2a+3$ for sufficiently large $k$. This proves the restriction.

## An affine grid determined by the configuration

Assume the host is $\operatorname{PG}(2,F)$ for a finite field $F$. Write $S$ and $\mathcal L$ for the chosen point and line sets, and $G$ for the bipartite graph of selected incidences. The full incidence graph on these two sets is four-cycle-free and has minimum degree at least $k$. In either graph, a vertex $v$ of degree $d$ has at least $d(k-1)$ distinct endpoints of two-edge walks ending away from $v$ on its own side. Thus

$$
m,n\ge k(k-1)+1,\qquad
\Delta(G)\le\frac{\max(m,n)-1}{k-1}=k+O_a(1).
$$

The same upper bound on degree applies to the full incidence graph. Also each point has at most $m-1-k(k-1)=O_a(k)$ other points with which it has no common neighbor in $G$.

Choose any line $\ell\in\mathcal L$ and declare it to be the line at infinity. Two distinct selected points $p_x,p_y$ incident with $\ell$ in $G$ serve as the infinity points in the two coordinate directions. The graph neighbors of $p_x$ other than $\ell$ are a family of affine horizontal lines. Similarly the graph neighbors of $p_y$ other than $\ell$ supply vertical lines. Write $B$ for the horizontal levels and $A$ for the vertical levels, so $|A|,|B|=k+O_a(1)$.

An affine point $u\in S$ with a common graph neighbor with each of $p_x,p_y$ is in $A\times B$. For example, the unique join of $u$ and $p_x$ is their common graph neighbor, which is different from $\ell$ because $u$ is affine. Each of the two exceptional sets of missing common neighbors has size $O_a(k)$. There are also at most $k+O_a(1)$ points of $S$ on $\ell$ by the full incidence graph degree bound. Thus all but $O_a(k)$ points of $S$ are in $A\times B$.

Every line of $\mathcal L$ has at least $k$ graph incidences, meaning incidences corresponding to edges of $G$. At most $O_a(k^2)$ graph incidences have their point outside $A\times B$, since there are $O_a(k)$ such points and each has graph degree $k+O_a(1)$. The number of vertical and horizontal lines of $\mathcal L$ is $O_a(k)$ by the full incidence graph degree bound at $p_x,p_y$. For a sufficiently large constant depending only on $a$, at least $0.9k^2$ selected lines therefore have nonzero finite slope and at least $k-O_a(1)$ graph incidences in the grid. Each such line gives an invertible affine map $g$ of $F$ with

$$
|g(A)\mathbin{\triangle}B|=O_a(1),
$$

where $\triangle$ denotes symmetric difference. This follows because the grid incidences count points $x\in A$ with $g(x)\in B$, while both sets have size $k+O_a(1)$.

## From affine maps to a subfield

Choose one of these maps $g_0$. Normalize the maps by left multiplication by $g_0^{-1}$ to get a set $R$ containing the identity, with $|R|\ge0.9k^2$. Every element of $R$ satisfies $|g(A)\triangle A|=O_a(1)$. The same holds uniformly on both $RR^{-1}$ and $R^{-1}R$ by the triangle inequality and invariance under an affine bijection.

An affine map is determined by the images of two distinct points. If $m=|A|$ and a map carries at least $m-C$ of the points of $A$ into $A$, it accounts for at least $(m-C)(m-C-1)$ ordered choices of two distinct domain points and their images in $A$. There are $m^2(m-1)^2$ such choices over all maps. Thus the number of these maps is at most

$$
\frac{m^2(m-1)^2}{(m-C)(m-C-1)}=k^2+O_a(k)
$$

for any fixed $C=O_a(1)$. In particular $|RR^{-1}|<3|R|/2$ for large $k$.

It follows that $H=R^{-1}R$ is a subgroup. For $h=b^{-1}a\in H$, the two sets $aR^{-1}$ and $bR^{-1}$ lie in $RR^{-1}$ and intersect in more than $|R|/2$ elements. The equalities $ax^{-1}=by^{-1}$ at these intersections give $h=y^{-1}x$, so $|R\cap Rh|>|R|/2$. For $h_1,h_2\in H$, intersect $R\cap Rh_1$ and $R\cap Rh_2^{-1}$. An intersection point gives $r_1h_1=r_2h_2^{-1}$ and hence $h_1h_2=r_1^{-1}r_2\in H$. Closure under inverses is immediate from the definition of $H$.

This subgroup has at least $0.9k^2$ elements. Let $L=O_a(1)$ be a bound for $m-|A\cap h(A)|$ over $h\in H$. On an orbit of size $r_i$ containing $n_i$ points of $A$, the average overlap of $A$ and $h(A)$ is $n_i^2/r_i$. Thus $\sum_i n_i(1-n_i/r_i)\le L$. There is at most one fixed point, and every nontrivial orbit has size at least $\sqrt{|H|}\ge\sqrt{0.9}\,k$, since the action is free on ordered pairs of distinct elements. Some nontrivial orbit $O$ therefore has density $|A\cap O|/|O|\ge1-L/(m-1)$. In particular $|O|\le m/(1-L/(m-1))=k+O_a(1)$, and $O$ accounts for more than $0.9k$ points of $A$ for large $k$. The density of $A$ in every other nontrivial orbit is at most $1/2$, using the lower bound on orbit sizes and $m=k+O_a(1)$. The sum of the losses then gives $|A\setminus O|\le2L+1$. It follows that $|O|=k+O_a(1)$.

Let $U$ be the additive subgroup of $F$ of translations in $H$. If $U$ were trivial, the multiplier homomorphism would embed $H$ in the multiplicative group of $F$. The group $H$ would then be abelian. Any nonidentity element has a unique fixed point, which must also be fixed by all commuting affine maps. Every other orbit would have size $|H|$, contrary to the size of $O$. Thus $U$ is nontrivial.

The stabilizer of a point of $O$ has $|H|/|O|\ge0.8k$ elements for large $k$. Its multipliers are distinct and preserve $U$, by conjugating translations. Let $K$ be the subfield of $F$ generated by these multipliers. The additive subgroup $U$ is a vector space over $K$, since it is closed under multiplication by each generator and hence under the finite subring they generate. In particular $|K|\ge0.8k$ and $|K|\le |U|\le |O|=k+O_a(1)$. The vector space must have dimension one, since otherwise $|U|\ge |K|^2$. The orbit $O$ is a union of $U$-cosets, and $|U|\ge0.8k$ forces just one. Consequently $O=b+uK$ for some $b\in F$ and $u\ne0$.

The set $g_0(O)$ is also an affine image of $K$. Since $A$ has only $O_a(1)$ points outside $O$ and $B$ differs from $g_0(A)$ in only $O_a(1)$ points, all but $O_a(k)$ of the grid points in $S$ belong to $O\times g_0(O)$. This product is the affine part of a projective subplane of order $|K|=k+O_a(1)$, obtained by independent affine changes of the two coordinates over $F$.

## Restricting to the subplane

Let $P_0,L_0$ be the point and line sets of this subplane. Any line outside $L_0$ meets $P_0$ in at most one point, since the join of two points of $P_0$ lies in $L_0$. Counting other incidences on those lines at the points outside $P_0$ gives

$$
(k-1)|\mathcal L\setminus L_0|\le\Delta(G)|S\setminus P_0|=O_a(k^2).
$$

Similarly a point outside $P_0$ is on at most one line of $L_0$, since two subplane lines meet at a subplane point. The selected incidence graph on $S\setminus P_0$ and $\mathcal L\setminus L_0$ thus has minimum degree at least $k-1$ if it has any vertices. Both sides have size $O_a(k)$, contrary to the two-edge endpoint count. Consequently all points and lines of the configuration lie in the subplane. Its order $r=k+O_a(1)$ lies in $[k-1,k+\lfloor a\rfloor]$ by the spectral bound.

Suppose $\mathcal L$ consists of the polar lines of $S$ under a host polarity. The poles of the lines in $L_0$ then form the point set $P_1$ of another subplane of order $r$ by incidence reversal. The two subplanes share all of $S$.

Distinct subplanes of the same order $r$ in a Desarguesian plane have no common projective frame, a set of four points with no three collinear. Indeed, normalize a common frame to the coordinate points and $(1:1:1)$. Any subplane containing that frame has affine point set $K'\times K'$, where $K'$ is the set of its affine coordinates on the horizontal axis. Projection along the axes and transfer of coordinates along the diagonal give the product. The lines of slope $1$ through $(x,0)$ meet the horizontal line at height $y$ at $(x+y,y)$. A line of slope $x$ through the origin meets the vertical line at $y$ in $(y,xy)$. Intersecting the first line through $(x,0)$ with the vertical axis and the line through the origin of nonzero slope $x$ with the horizontal line of height $1$ gives $-x$ and $x^{-1}$, respectively. These incidence constructions show that $K'$ is a subfield. Since $F$ has a unique subfield of each order, the frame and order determine the subplane. Any point set without a frame is collinear or lies on one line with one further point. To see this, choose a noncollinear triple. Every other point is on one of the three triangle sides, and points in the interiors of two different sides form a frame with the two unshared endpoints of those sides. Thus distinct subplanes of order $r$ intersect in at most $r+2$ points.

Here $r=k+O_a(1)$, so $|S|\ge k(k-1)+1>r+2$ for large $k$. Consequently $P_1=P_0$ and the polarity restricts to the subplane.

## Consequence for the exact-order test

Assign two distinct odd primes to each offset in $\{-1,0,\ldots,\lfloor a\rfloor\}$, with all chosen primes distinct. By the Chinese remainder theorem there are infinitely many even $k$ such that each $k+i$ is divisible by both primes assigned to $i$. For these $k$, the interval $[k-1,k+\lfloor a\rfloor]$ contains no prime power, and the subfield argument excludes every Desarguesian host.

If part (ii) of Erdős Problem 552 is false, the exact-order criterion provides a fixed integer $a\ge1$ and, for all sufficiently large even $k$, a $k$-regular four-cycle-free graph on $k^2+ak$ vertices. Its adjacency matrix is a square incidence matrix with at most one incidence shared by any two rows or columns. Along the preceding progression of $k$, such a partial plane admits no Desarguesian projective representation, even with the point and line labels chosen independently. The spectral bound applies in non-Desarguesian hosts, where the affine group argument using field coordinates is unavailable. The unbounded-deficit problem also permits partial planes without any projective representation. [Exact-order criterion](EvenRegularReduction.md)
