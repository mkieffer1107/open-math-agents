# Near-minimum-order graphs with no Desarguesian incidence representation

For every sufficiently large prime $q$, there is a four-cycle-free graph on $q^2+q+1$ vertices with minimum degree at least $q$ whose adjacency matrix has no point-line representation in a Desarguesian projective plane of any order. For $k=q-1$ there is also a $k$-regular example on exactly $k^2+3k$ vertices. A representation here assigns distinct points to the rows and distinct lines to the columns and realizes every adjacency as an incidence. Further incidences and independent choices of row and column images are allowed.

The construction changes $O(q)$ edges of an orthogonal polarity graph by adding one prescribed edge and breaking the four-cycles it creates. This gives witnesses at prime-field orders, where polarity constructions already achieve the required minimum degree. It shows that general near-minimum-order witnesses need no Desarguesian representation. [Restrictions on representable configurations](PolarityHostOrders.md)

## A finite incidence obstruction

Take three labeled points on each of two lines. Join corresponding cross pairs to obtain three intersections $X,Y,Z$: each unordered pair of indices $i,j$ gives the intersection of the join from lower point $i$ to upper point $j$ with the join from lower point $j$ to upper point $i$. Label these intersections $X,Y,Z$ for the pairs $12,13,23$. The selected incidences are the two triples on the base lines and the three incidences on each of the six cross-lines. Adjoin two further distinct lines $L,L'$ and select $X,Y$ on $L$ and $X,Z$ on $L'$.

These requirements have no representation over any field. All six base points are distinct and none can be the intersection of the two base lines, since a cross-line would then coincide with a base line. Take a line through the base intersection as the line at infinity and write the six affine points as $(a_i,0)$ and $(b_i,1)$. The cross intersection for $i,j$ is the projective point represented by the difference of the two vectors

$$
w_j-w_i,\qquad w_i=(a_i b_i,a_i,a_i+b_i).
$$

Indeed this vector lies on both cross-lines by substituting in their homogeneous equations. The three differences span a space of dimension at most two, so $X,Y,Z$ are collinear. Then $L$ and $L'$ must coincide, a contradiction.

All but the last prescribed incidence, namely $Z\in L'$, can be placed in $\operatorname{PG}(2,q)$. For example, start with lower coordinates $(0,1,3)$ and upper coordinates $(0,2,7)$. The intersections are $X=(2/3,1/3)$, $Y=(21/10,3/10)$ and $Z=(19/7,2/7)$, on the line $L$ with equation $x=15-43y$. These points and the nine lines specified so far are distinct for large $q$. The two cross-lines through $Z$ avoid $X$. The line $L'$ will be chosen to contain $X$ and no other selected point. In the selected incidence graph the added incidence of $Z$ and $L'$ creates no four-cycle, since the only other prescribed point on $L'$ is $X$ and no other selected line contains both $X,Z$.

## Choosing the new edge

Use the orthogonal polarity of the conic $x_0x_2-x_1^2=0$ in homogeneous coordinates. Its absolute points are the $q+1$ conic points, and the polar line of an absolute point is the tangent there. These facts follow by using the bilinear form with value $x_0y_2+x_2y_0-2x_1y_1$ on two coordinate triples. On an absolute point parametrized by $(s^2,st,t^2)$, the condition that its tangent contain a fixed point is a nonzero homogeneous quadratic in $s,t$, so every point lies on at most two tangents. A tangent contains only its own absolute point. The intersections of unordered pairs of tangents are therefore $q(q+1)/2$ distinct nonabsolute points.

Place the nine points and nine lines already specified using a projectivity so that the following conditions hold. Write $u$ for the image of $Z$, and continue to use the same labels for the other images.

- The point $u$ lies on two tangents. Fix one of the two corresponding absolute points $t$.
- No selected point other than $u$ is on $u^\perp$ or $t^\perp$. No selected point is the pole of one of the nine selected lines. The pole of $L$ is nonabsolute.
- The line $L'=Xt$ contains no other selected point. Its other absolute point, distinct from $t$, lies on neither of the two selected cross-lines through $u$.

To verify simultaneous choice, take a uniformly random projectivity. The first condition has probability bounded below by a positive constant, by the tangent-pair count. Fix a choice of $t$ for each possible such $u$. The point and pole collision events and the event that the pole of $L$ is absolute each have probability $O(1/q)$ before conditioning on the first condition. For the collisions use transitivity on incident and nonincident point-line pairs: at a fixed image point, a random image line is uniform either among its $q+1$ lines or among the $q^2$ other lines. These bounds remain $O(1/q)$ after conditioning. Given $u$, any other point image is uniform among points other than $u$, which excludes the two fixed polar lines with failure probability $O(1/q)$. For each other selected point $w\ne X$, the image of the join $Xw$ is uniform among the lines through $u$ or not through $u$, as dictated by its original incidence. Since $t\ne u$, the probability that this join contains $t$ is $O(1/q)$. This gives the requirement on the selected points of $L'$.

The line $Xt$ is not the tangent at $t$ because $X\notin t^\perp$, so it contains exactly one other absolute point. For example, substitute the conic parametrization into its linear equation to obtain a quadratic with a simple root at $t$ and hence another distinct root in the field. Given $u$ and $X$, both cross-lines through $u$ are each uniform among the $q$ lines through $u$ other than $uX$, because neither originally contains $X$. The probability that either contains the other absolute point of $Xt$ is then $O(1/q)$. There are only constantly many such requirements, proving the simultaneous choice for all sufficiently large primes.

Let $v$ be the pole of $L'$. It lies on $t^\perp$ and is distinct from $t$, since $L'$ is not the tangent at $t$. Thus $v$ is nonabsolute. It is distinct from $u$ because $X\notin u^\perp$, and from all other selected points since those points avoid $t^\perp$. The line $L'$ is distinct from the nine previous lines, as each of those lines contains at least two selected points. It follows that all ten line poles are distinct from the nine points. Hence the true selected incidences give a protected set of edges in the polarity graph, between the indicated points and line poles. The pair $uv$ is a nonedge because $u\notin L'$.

## Deleting one edge from each new four-cycle

The vertices $u,v$ have exactly one common neighbor in the polarity graph, namely $t$. A simple length-three path from $u$ to $v$ cannot have $t$ as an internal vertex. In fact, when an absolute point and a distinct vertex are adjacent, the intersection of their polar lines is the absolute point itself, so they have no common neighbor in the simple graph.

Every path $u,p,s,v$ of length three uses $p\in N(u)\setminus\{t\}$ and $s\in N(v)\setminus\{t\}$. The two sets here are disjoint, and the middle edges of all the paths form a matching. For instance, any $p$ occurring twice would have two common neighbors with $v$, producing a four-cycle in the original graph. The other side is identical. Thus a vertex other than $u,v$ occurs in at most one such path.

There is exactly one path with a protected middle edge, namely $u,\operatorname{pole}(L),X,v$. To see this, a protected middle edge joins a selected point and a selected line pole. Its first endpoint cannot be a selected point, since all selected points other than $u$ avoid $u^\perp$. Its second endpoint must be $X$, the only selected point on $L'$, and the matching property then determines the path. Delete $u\operatorname{pole}(L)$, which is unprotected and has a nonabsolute endpoint at the pole of $L$.

For every other path whose internal vertices are both nonabsolute, delete its unprotected middle edge. If one internal vertex is absolute, delete the outer edge incident with the opposite internal vertex. There cannot be two absolute internal vertices, since distinct absolute points are nonadjacent. If the first internal vertex is absolute, the deleted edge joins the second internal vertex to $v$. This edge is unprotected because the only protected old edge at $v$ joins it to $X$, already in the exceptional path. If the second internal vertex is absolute, the deleted edge joins $u$ to the first internal vertex. The only protected old edges at $u$ go to the poles of its two selected cross-lines. The absolute second internal vertex lies in $L'$ and is distinct from $t$. The placement excludes it from both cross-lines, as required.

Add $uv$ after making these deletions. Every four-cycle using the new edge would otherwise give one of the destroyed paths, and cycles avoiding it were absent to begin with. All the protected edges remain, and the new edge supplies the false incidence, so the incidence obstruction proves nonrepresentability.

No absolute point loses an edge. Every nonabsolute point other than $u,v$ loses at most one edge by the matching property. Each of $u,v$ has at most one absolute neighbor other than $t$, by the tangent count. The deletions from paths with absolute internal vertices therefore cost at most one edge at each of $u,v$. The exceptional path costs one further edge at $u$. Both endpoints gain the new edge, and both started with degree $q+1$. Thus the final minimum degree is at least $q$. There are at most $q+1$ deleted edges, one per length-three path, again by the matching property.

The use of length-three paths arising from a new polarity edge is also standard in four-cycle supersaturation. Here their middle matching is used to preserve minimum degree and an incidence obstruction. [He, Ma and Yang, *Some exact results on 4-cycles*](https://www.global-sci.com/csiam-am/article/download/7823/15580)

## An even-regular example at an exact order

Write $k=q-1$, and delete three absolute points avoiding the vertices of the obstruction and the absolute neighbors of $u,v$. Choose the three so that the pole of each of their three pairwise joins has degree $q+1$ in the modified graph. This is possible because distinct unordered pairs of conic points have distinct joins and hence distinct poles. Any vertex whose degree differs from $q+1$ belongs to the conic or is an endpoint of one of the $O(q)$ changed edges. Among eligible pairs of conic points only $O(q)$ are disallowed, whereas there are $\Theta(q^2)$ eligible pairs. A uniformly chosen triple of distinct eligible points avoids all disallowed pairs with probability $1-O(1/q)$.

Any surviving vertex has at most two neighbors among the three removed points because its polar line meets the conic in at most two points, and the new edge joins two nonabsolute points. If it loses two edges, it had degree $q+1$ by the choice of pairwise poles, and there are at most three such vertices. A surviving absolute point loses none, since absolute points are pairwise nonadjacent. All old nonabsolute vertices of degree $q$, apart from possibly $u,v$, lie on the two polar lines $u^\perp,v^\perp$, because all edge deletions affect only endpoints or internal vertices of the old length-three paths. The tangent at each removed point meets those two lines at at most two points in total, since $u,v$ are nonabsolute. Neither $u$ nor $v$ loses any edge. Thus the graph after deletion has minimum degree at least $k$, with at most nine vertices of degree $k$. It has exactly $q^2+q-2=k^2+3k$ vertices.

We use the following extension of the even-factor argument. Fix constants $a,B$. For sufficiently large even $k$, a four-cycle-free graph on at most $k^2+ak$ vertices of minimum degree at least $k$, with at most $B$ vertices of degree exactly $k$, has a spanning $k$-regular factor containing any prescribed set $H$ of at most $B$ edges. Applying it with $H$ the 28 edges of the selected incidence obstruction gives the claimed examples. [Even-factor argument](EvenRegularReduction.md)

For the extension, put $h_v=d_H(v)$ and apply Tutte's factor theorem in $G'=G-E(H)$ for the prescribed degrees $f(v)=k-h_v$. For disjoint $S,T$, write $s=|S|$, $t=|T|$ and $r_v=d_G(v)-k\ge0$. The left side of the factor criterion is

$$
ks+\sum_{v\in T}r_v-e_G(S,T)-\sum_{v\in S}h_v+e_H(S,T)-\tau,
$$

where $\tau$ counts components $C$ of $G'-(S\cup T)$ with $\sum_{v\in C}f(v)+e_{G'}(C,T)$ odd. The component estimate from the even-factor argument applies to $G'$ because its minimum degree is at least $k-B$, its order is at most $(k-B)^2+O_{a,B}(k-B)$, and it is still four-cycle-free. In particular $\tau\le(s+t)/4$ when $s+t\ge4$. Deleting a bounded set of vertices leaves $G'$ connected for large $k$, since each remaining component would have minimum degree at least $k-O_{a,B}(1)$ and hence more than half the total vertices.

For $t$ above a large constant depending only on $a,B$, use $\sum_{v\in T}r_v\ge t-B$ and $\sum_{v\in S}h_v\le2B$. If $s\ge\sqrt t$, the bound $e_G(S,T)\le s\sqrt t+5t/8$ from the even-factor argument gives at least

$$
(k-\sqrt t-1/4)s+t/8-3B.
$$

This is nonnegative when the coefficient of $s$ is nonnegative and $t\ge24B$. Otherwise $t>(k-1/4)^2$, $s=O_a(k)$ and the coefficient is bounded below by a constant depending only on $a$. The term $t/8$ dominates for large $k$. If $s<\sqrt t$, use $e_G(S,T)\le\Delta(G)s$ and $\Delta(G)=k+O_a(1)$ to obtain at least $3t/4-O_a(\sqrt t)-3B$.

For bounded $t$ and $s>0$, use $e_G(S,T)\le st$, $\sum_{v\in S}h_v\le Bs$ and $\tau\le1+(s+t)/4$. The term $(k-t-B-1/4)s$ dominates. If $s=0$ and $t$ is bounded, $G'-T$ is connected for large $k$. The value of $\tau$ is either zero or one, with parity $\sum_{v\in T}(d_{G'}(v)-f(v))=\sum_{v\in T}r_v$, since $\sum_v f(v)=k|V(G)|-2|H|$ is even. Thus $\sum_{v\in T}r_v\ge\tau$ in that case. This completes the criterion. Taking the factor in $G'$ and adding $H$ gives the desired factor of $G$.
