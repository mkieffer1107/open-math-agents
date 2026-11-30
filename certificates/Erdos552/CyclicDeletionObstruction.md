# No twelve-color cyclic sum-graph repair on 134 vertices

**Theorem.** No spanning subgraph of a twelve-color sum graph on $\mathbb Z/134\mathbb Z$ is four-cycle-free with minimum degree eleven.

Let $S$ be a 12-element subset of $G=\mathbb Z/134\mathbb Z$. Form the simple graph with distinct $x,y$ adjacent when $x+y\in S$. The label of that edge is $x+y$. An edge deletion repair seeks a four-cycle-free spanning subgraph of minimum degree 11. Such a repair would determine the 123-leaf Ramsey number. [Upper bound](HexagonLift.md)

Write $E$ for the number of even marks. The $2E$ vertices with $2x\in S$ have degree 11 and must lose no edges. All other vertices have degree 12 and can lose at most one. Hence the deleted edges form a matching of at most $67-E$ edges. Also $E\ge3$. Otherwise every vertex initially has at least ten neighbors in the other parity class and retains at least nine. The pair count for this bipartite subgraph would require $67\binom 92\le\binom{67}2$, which is false.

## Antipodes and repeated sums of four distinct marks

If $a,a+67\in S$, choose an even mark $b$ different from the even member of this pair. Take $2x=b$. Both $x$ and $x+67$ have degree 11, and they have the two common neighbors $a-x$ and $a+67-x$. These four vertices are distinct because $2x$ equals neither antipodal mark. Every edge of their four-cycle is protected against deletion. Thus $S$ has no antipodal marks.

Suppose distinct marks $a,b,c,d$ satisfy $a+c=b+d$. The vertices

$$
x,\quad a-x,\quad b-a+x,\quad d-x
$$

have the required consecutive edges of labels $a,b,c,d$. Equality of opposite vertices is impossible because the labels are distinct. Equality of consecutive vertices requires $2x$ to equal one of $a,2a-b,2d-c,d$. If $e$ is the number of even marks among the four, at most $2e$ choices give such an equality. There are therefore at least $134-2e$ simple cycles. Each has a unique choice of $x$, since the endpoint where the edges of labels $d$ and $a$ meet determines it.

A fixed edge can occur in at most two of these cycles, since its label gives its position in the cycle and there are only two orientations for its endpoints. It follows that

$$
134-2e\le 2(67-E).
$$

Thus $e=E$. This value is even by the original sum equality, and $E\ge3$, so $E=e=4$. Equality in the count requires all 63 deleted edges to have labels among these four even marks. Such edges lie within parity classes, each of which has just $67-4=63$ eligible vertices. Each class contributes at most 31 edges to a matching, a contradiction.

## The progression interaction

Every repeated ordered difference of distinct marks now comes from a genuine three-term progression. Indeed, two pairs giving the same difference must share a mark by the preceding four-mark result. If they reverse the same two marks, those marks are antipodal. Otherwise the shared mark is the midpoint of a progression. There are at most two pairs giving a particular difference, since the pairs are consecutive edges in a cycle of the translation by that difference. Three of its edges cannot be pairwise intersecting, as the order of any nonzero permitted difference is 67 or 134. Hence each progression has a different step up to sign. Its midpoint is also unique among the progressions as a midpoint, since two different endpoint pairs for the same midpoint give a repeated sum of four distinct marks.

For the progression $a,z=a+d,a+2d$, the cycle family from a pair of opposite vertices $x,x+d$ has the four vertices $x,x+d,a-x,z-x$. The degenerate starts solve $2x=a$, $2x=z$, or $2x=z-2d$, and those three residues are distinct. Each genuine cycle occurs twice among the starts, as $x$ and $a-x$ give the same cycle. The number of genuine cycles is thus

$$
67-\mathbf 1_{a\text{ even}}-2\mathbf 1_{z\text{ even}}\ge64.
$$

An edge of the midpoint label $z$ can be in at most two of these cycles. An edge of an endpoint label can be in at most one, since the endpoint label appears only once on the cycle. Different progressions have disjoint cycle families, since the repeated label of a cycle determines its midpoint.

Any two progressions must share a mark that is a midpoint of at least one of them. Otherwise a deleted edge could hit at most two cycles across the two families. With $E\ge4$, the families have at least 128 cycles, while the deletions can hit at most 126. With $E=3$, both families cannot consist of all-even progressions since a triple has at most one midpoint modulo 134, so there are at least 129 cycles and the matching can hit at most 128.

Draw an arc from a midpoint $A$ to another midpoint $B$ when $B$ is an endpoint of the progression centered at $A$. There is an arc between each pair, and there cannot be reciprocal arcs. In the reciprocal case the other endpoints would be $X=2A-B$ and $Y=2B-A$. The four marks $A,B,X,Y$ are distinct, because antipodes are excluded and multiplication by three is injective modulo 134. Then $X+Y=A+B$ is forbidden. The graph on midpoints is therefore a tournament.

## A common mark and the modular ruler obstruction

Suppose three midpoints form a directed triangle. Its progressions supply at least $3\cdot64=192$ distinct four-cycles. An edge whose color is one of the three midpoints hits at most two cycles of its own progression and at most one cycle in the other two families combined. Indeed, its color appears as an endpoint in exactly one of those two progressions. Any other edge hits at most one cycle in each family. The entire deletion matching can thus hit at most $3(67-E)\le192$ cycles. Equality would require $E=3$ and three all-even progressions. Each would use the same three even marks. Two distinct midpoints $u,v$ on that triple give $3(u-v)=0$, impossible modulo 134. Hence the tournament has no directed triangle.

A finite tournament without directed triangles is transitive. When there is a progression, the midpoint corresponding to its sink belongs to every progression. Delete that mark from $S$, or delete any mark if the tournament is empty. The remaining eleven marks have no repeated ordered nonzero differences, since the four-mark and antipodal cases were excluded and all three-mark progressions were destroyed.

These eleven residues would form a $(134,11)$ modular Golomb ruler. Buratti and Stinson excluded that ruler by exhaustive computation in Theorem 2.3(9) and Table 1. This proves the theorem. [Buratti and Stinson, *New results on modular Golomb rulers, optical orthogonal codes and related structures*](https://doi.org/10.26493/1855-3974.2374.9ff)
