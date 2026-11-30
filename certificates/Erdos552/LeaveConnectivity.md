# Edge cuts in the graph of missing pairs

Let $B$ be the square incidence matrix of a finite configuration with $n$ points, $n$ lines, $k$ points on every line and $k$ lines through every point. Assume two points are together on at most one line. Join two points when they share no line, and join two lines when they share no point. Both graphs have degree $d=n-1-k(k-1)$.

**Theorem.** Every cut with at least one edge in either graph has at least $d$ edges. A cut of size $d>0$ consists of either a star or a matching. If $d>k+1$, only the star is possible. In particular, every component of a cubic graph of missing pairs is 3-edge-connected.

The theorem applies to every $k$-regular four-cycle-free graph by using its adjacency matrix for $B$. It also applies to symmetric configurations without assuming a polarity. For the terminology of deficiency graphs, see [Grünbaum, *Configurations of Points and Lines*, Section 1.4](https://faculty.washington.edu/moishe/branko/CfsPts%26LinesFinal%20pdf%20files/Ch.%201%20files/Section%201.4%20Tools.pdf).

## A cut inequality

Take the columns of $B$ to be the side on which the cut is given. Let $D$ and $D'$ be the graphs of missing pairs on the columns and rows, respectively, identified with their adjacency matrices. Set $L=dI-D$ and $L'=dI-D'$. The Gram identities and their intertwining consequence are
$$
B^\top B=(k-1)I+J-D,\qquad BB^\top=(k-1)I+J-D',\qquad L'B=BL.
$$
Let $x$ be the indicator vector of a set of columns, with $c>0$ edges in its $D$-cut. Write $z=Lx$ and $y=Bx$. The nonzero entries of $z$ are the positive cut degrees $\alpha_u$ on one side and the negatives $-\beta_v$ of the cut degrees on the other. Each of the two degree lists sums to $c$.

Since $Lx$ has coordinate sum zero and $D=dI-L$, the energy of $y$ on the row graph is
$$
E:=\sum_{i j\in E(D')}(y_i-y_j)^2
 =y^\top L'y=x^\top B^\top B Lx=(k-1-d)c+\|z\|_2^2.
$$
The entries of $y$ are integers. Thus
$$
\|Bz\|_1=\|L'y\|_1\le 2\sum_{i j\in E(D')}|y_i-y_j|\le 2E.
$$

For a row $i$, let $P_i$ and $Q_i$ be the total positive and negative contributions in the product $Bz$. Their total masses are both $kc$. The cancellation $C=\sum_i\min(P_i,Q_i)$ therefore gives $\|Bz\|_1=2kc-2C$. In each row, the minimum of the two sums is at most the sum of the pairwise minima. For example, if $P_i\le Q_i$, summing the pairwise minima against any one positive term gives at least that term. Two columns share at most one row, and they share none if their pair is a $D$-edge. Consequently
$$
C\le \sum_{uv\notin\partial_D(x)}\min(\alpha_u,\beta_v)
\le c^2-\sum_{uv\in\partial_D(x)}\alpha_u\beta_v,
$$
where the first sum runs over pairs on opposite sides with positive cut degrees, excluding the cut edges.

Combining the inequalities yields
$$
\begin{aligned}
(d+1)c&\le \|z\|_2^2+C\\
&\le c^2+\sum_{uv\in\partial_D(x)}(\alpha_u+\beta_v-\alpha_u\beta_v)\\
&\le c^2+c.
\end{aligned}
$$
The second line uses $\|z\|_2^2=\sum_{uv\in\partial_D(x)}(\alpha_u+\beta_v)$. Each summand in that line is at most one. This proves $c\ge d$.

## Equality

For $c=d$, equality holds throughout. Every cut edge must have at least one endpoint of cut degree one, since $\alpha+\beta-\alpha\beta=1-(\alpha-1)(\beta-1)$. For a pair of positive cut degrees on opposite sides that is not a cut edge, one has $\min(\alpha,\beta)=\alpha\beta$, so both degrees must be one. If there is a vertex of cut degree greater than one, it must therefore be adjacent across the cut to every vertex of positive cut degree on the other side, and all of those vertices have cut degree one. This gives a star. If every cut degree is one, the cut is a matching.

In the matching case the $d(d-1)$ pairs of cut endpoints on opposite sides that are not cut edges must share distinct rows. Indeed, equality in the row cancellation bound forces each row with both kinds of endpoint to contain exactly one of each. In particular every cut endpoint column is incident to at least $d-1$ such rows, so $k\ge d-1$. Equality in the energy bound also requires $|y_i-y_j|\le1$ on every edge of $D'$. At any row vertex, all nonzero differences from its neighbors have the same sign.
