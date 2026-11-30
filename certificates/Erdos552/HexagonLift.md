# The five-triangle and twenty-hexagon case

By the [cycle classification](DegreeTwelve.md), if a four-cycle-free 12-regular graph exists on 135 vertices, its graph of missing common neighbors either has 45 triangles or has five triangles and twenty hexagons. The [three-fold covering calculation](TriangleLift.md) excludes the first possibility. This note gives a finite reduction for the second.

## The twenty-cycle quotient

The five triangles are indexed by groups. In each group four hexagons link to the same triangle. For hexagons $S,T$, let $b_{ST}$ be the number of neighbors in $T$ of each vertex in $S$. All hexagons are independent in the original graph. Each of their vertices has one neighbor in its small triangle, three large neighbors in its own group and two in each other group.

The within-cycle common-neighbor count for $S$ is three. The link to its triangle contributes one, so

$$
\sum_{T\text{ hexagon}} b_{ST}(b_{ST}-1)=2.
$$

It follows that exactly one other hexagon has $b_{ST}=2$, and every other block has degree zero or one. In particular, the pairs of degree-two blocks form a matching on the twenty hexagons.

Use the matrix $M$ on cycle indicators from the classification. It equals six times an orthogonal projection of rank ten. Indeed on the complement of the constant vector, the 25-cycle quotient has eigenvalues $\pm3$ whose sum is $-12$. The multiplicity of $+3$ there is ten. Taking the Schur complement of the five triangle rows amounts to projecting away their five vectors. More explicitly, if $M=6P$ for an orthogonal projection $P$, this complement is the lower-right block of $6(P-P_0)$, where $P_0$ projects onto the span of $Pe_i$ for the five triangle indices $i$. The matrix $P-P_0$ vanishes on these coordinate vectors, so its lower-right block is itself an orthogonal projection of rank five.

Twice this Schur complement is the Gram matrix $R$ of twenty vectors of squared norm three. Its off-diagonal entries are

$$
R_{ST}=
\begin{cases}
2b_{ST}-3,&S,T\text{ in the same group},\\
2b_{ST}-1,&S,T\text{ in different groups}.
\end{cases}
$$

If the double block is within a group, that hexagon has one single and one absent block to the other three in its group. The absent block gives Gram entry $-3$, so the two vectors are opposite. Their double blocks both stay within that group, since an opposite of a cross-group duplicate would give the forbidden cross-group Gram entry $-3$. The other double block in that group must also be internal. Thus an internal group consists of two antipodal pairs of vectors. If the double block is between groups, the Gram entry is $+3$, so those two vectors are equal. All groups that have a cross-group double block have four of them. Their four vectors are pairwise of inner product $-1$ within the group.

Each vector has exactly one other vector on its line, either its opposite inside its group or its duplicate in another group. Choosing a representative from each line gives a ten-vector Gram matrix $K$ with diagonal three and off-diagonal entries $\pm1$. Its nonzero eigenvalues are six with multiplicity five, since $R$ has nonzero eigenvalues twelve with multiplicity five and every line was represented twice. Thus $W=K-3I$ is a symmetric conference matrix, with diagonal zero and $W^2=9I$.

## The order-ten conference matrix

Choose signs so the first row of $W$ is all $+1$ off its diagonal. Then the remaining $9\times9$ block $T$ has row sum zero and satisfies $T^2=9I-J$. Define the simple graph matrix $L=(J-I-T)/2$. It has degree four and $L^2=2I+2J-L$. Hence every edge of $L$ lies in exactly one triangle, and every vertex lies in exactly two triangles. These six triangles form the vertices of a simple cubic graph, with an edge for each vertex of $L$ shared by two triangles. That graph is triangle-free, since a triangle would give a triangle in its line graph $L$ distinct from the three stars at the original vertices. A triangle-free cubic graph on six vertices is $K_{3,3}$. In fact the three neighbors of any vertex are independent and must each join both vertices outside that vertex and its neighbors. Thus $L$ is the $3\times3$ rook graph, and $W$ is determined up to permutation and switching signs.

A quotient can therefore be enumerated by grouping this fixed set of ten lines. For an internal group choose two unused lines and use both signs on each. For an external group choose a signed four-set with pairwise inner product $-1$. Each line used externally must appear twice in different external groups, with the same sign. One external group alone is impossible. The [enumerator](classify_hexagon_quotients.py) checks every such partition and uses only explicitly checked signed permutations preserving the Gram matrix. There are 945 raw groupings with no external group, 450 with two, and 12 with five, with none for the other counts. These give six, three and one representatives, respectively.

## Lifting the quotient

Write the triangle labels as $\mathbf F_3$. The small-triangle quotient is $K_5$. Its edge matchings are affine maps. Along any pair of groups, the three two-step maps have a common slope because distinct slopes would agree at one label. Normalize all slopes on the four edges from one group to $+1$. The six slopes among the remaining groups must all coincide. If they are $+1$, the lift's adjacency on the space of one nontrivial Fourier frequency of $\mathbf F_3$ is a $5\times5$ matrix $B$ with zero diagonal and $B^2=4I$, which is impossible by trace. Hence the other slopes are $-1$. Inverting labels in the chosen group then makes all ten slopes $-1$. Translation sets the offsets on its four incident edges to zero. The six other offsets give a proper three-edge-coloring of $K_4$, so each color is a perfect matching. Translating the four leaves by the same amount and the root by its negative, and negating all five labels together, induces every permutation of the three colors while preserving the four zero offsets. Thus these offsets can be fixed even when the group order is specified by the quotient.

Label each hexagon vertex by its label $z$ in the triangle it links to, and by a parity $p\in\mathbf F_2$. These coordinates give the deficiency edges $(z,p)\sim (z\pm1,1-p)$. Each nonempty block between hexagons changes parity by a fixed amount. To see this for a double block, splitting its neighbors between the two relative parity classes would give degree one in each class, so that block could give no common neighbor to vertices of the same hexagon at separation two. All degree-one blocks also give no such common neighbor. The double block must supply it, so both its neighbors are in one parity class. The Fourier block description in the cycle classification now gives the following forms for a block from a given hexagon to another, where $s=\pm1$, $t\in\mathbf F_3$ and $d\in\mathbf F_2$:

* Degree one joins $(z,p)$ to $(sz+t,p+d)$.
* Degree two joins $(z,p)$ to the two other labels at parity $p+d$.

For a block across groups, write $c$ for the offset of their fixed small-triangle matching. A two-step path through the first small triangle already connects $(z,p)$ to label $-z+c$ of the second triangle. To avoid a second common neighbor, a single block must therefore be a reflection with offset different from $c$. A double block must omit label $-z+c$, so its missing map is that reflection. Within a group, the three neighbors of each hexagon vertex must have distinct labels. For three single blocks this forces a common slope for their three affine maps. If there is a double block and a single, the single must use the missing affine map of the double. The quotient inside each group is connected, so a single slope suffices for all nonempty blocks of that group.

The [Boolean formulation](encode_hexagon_lift.py) chooses one block form per nonempty quotient edge. Flipping the parity labels in individual hexagons sets the parity changes on a spanning tree to zero. For every pair of vertices in two distinct hexagons it enforces one common neighbor, taking into account the path through their small triangle when present. The same condition is imposed for a vertex in a hexagon and a vertex in a triangle. The parity involution lets each such check fix the source parity to zero. The fixed small structure already covers pairs in different small triangles. For two vertices in one hexagon, the double block accounts for pairs at separation two, and the small triangle accounts for opposite vertices. Pairs adjacent in that deficiency cycle have no common neighbor. Thus any Boolean model produces a 12-regular four-cycle-free graph on 135 vertices.

## Result

The proof checker accepted a refutation for each of the ten Boolean formulas. Together with the triangular branch this establishes $R(C_4,K_{1,123})\le135$. The classical value $R(C_4,K_{1,122})=134$ gives the lower bound $134$ by monotonicity, so the remaining possibilities are $134$ and $135$. [Parsons' prime-power formula](https://doi.org/10.1090/S0002-9947-1975-0396317-X)

The LRAT certificates are compressed in [hexagon-proofs](hexagon-proofs), with hashes of the generated DIMACS formulas and the uncompressed proofs in [verified.tsv](hexagon-proofs/verified.tsv). Build the linked version of `cake_lpr` with `make`, then pass the built executable as the sole argument to `verify_hexagon_lifts.py` using Python 3.8 or later. The replay regenerates every quotient and formula, checks both hashes and submits each proof to the checker. [Pinned CakeML checker source](https://github.com/tanyongkiam/cake_lpr/tree/033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2)
