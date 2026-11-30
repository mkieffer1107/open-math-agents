# The deficiency cycles of a 135-vertex witness

A putative $C_4$-free graph on 135 vertices of minimum degree 12 is 12-regular. Let $A$ be its adjacency matrix and let $D$ join pairs of distinct vertices with no common neighbor. The [trace calculation](DefectTwo.md) gives $A^2=11I+J-D$, and $D$ is a disjoint union of cycles, all independent sets in the original graph. In particular $AD=DA$. We show that the deficiency cycles have one of two length multisets:

* 45 cycles of length three.
* Five cycles of length three and 20 cycles of length six.

These statements concern the extremal upper-bound candidate for $R(C_4,K_{1,123})$.

## Blocks between deficiency cycles

Label each deficiency cycle in cyclic order. For cycles $S,T$ of lengths $\ell_S,\ell_T$, let $B$ be the $S,T$ block of $A$ and let $b_{ST}$ be the number of neighbors in $T$ of any vertex in $S$. The row count is constant because $B D_T = D_S B$ and the constant vectors are the full $2$-eigenspace of each cycle adjacency matrix. The column count is likewise constant and is $b_{TS}$.

Diagonalizing the two cycle matrices by their Fourier bases shows that $B$ is periodic in its row and column coordinates modulo $\gcd(\ell_S,\ell_T)$. Indeed a Fourier mode of one cycle can map only to modes with the same eigenvalue in the other, and $\zeta+\zeta^{-1}=\eta+\eta^{-1}$ implies $\eta=\zeta$ or $\zeta^{-1}$. If the period is smaller than $\ell_S$, then two rows are identical, forcing $b_{ST}\le1$, since a pair of distinct vertices cannot have two common neighbors. The same statement holds for columns. It follows that a nonzero block between unequal lengths requires the smaller length to divide the larger. From larger to smaller there is exactly one neighbor per vertex, and from smaller to larger the degree is the ratio of lengths.

For this unequal-length block, the neighbor map from the longer cycle to the shorter one is a covering of cycles. If its value at index $i$ is $\phi(i)$, the identity $BD_T=D_SB$ says that the values at $i-1$ and $i+1$ are the two distinct cycle neighbors of $\phi(i)$. Thus $\phi(i)=a+i$ or $a-i$ modulo the shorter length. In particular, a longer cycle can link to at most one cycle of any given shorter length. Otherwise two vertices of the longer cycle separated by that shorter length would have a common neighbor in each of the two shorter cycles.

When both lengths equal $\ell$, the same Fourier calculation expresses $B_{ij}$ as $F(i-j)+H(i+j)$ for real periodic functions $F,H$. For odd $\ell$, all pairs of arguments occur. For even $\ell$, all pairs of arguments of the same parity occur. In either case, on each allowed set of arguments at least one of the two functions is constant. To see this, if two values of one function differ then, upon fixing any argument of the other function, their sums must be the two numbers 0 and 1. This fixes the value of the other function. Accordingly, on each relevant parity class the block depends on a single coordinate $i-j$ or $i+j$.

## Pairing cycles of the same length

Fix $\ell\ge4$ and a cyclic separation $r$ with $2\le r\le\ell-2$. Every pair of vertices separated by $r$ in an $\ell$-cycle has exactly one common neighbor in the original graph. A longer cycle cannot supply that neighbor since every vertex there has at most one neighbor in the given cycle. A shorter cycle of length $d$ supplies a common neighbor exactly when its block is nonzero and $d\mid r$, by the covering description.

An equal-length block either supplies a common neighbor for every such pair at separation $r$, or supplies none. For odd $\ell$ this follows by taking the shifts in the single coordinate on which the block depends. For even $\ell$ we use only even $r$ in this argument unless stated otherwise. In each relative parity class the same shift criterion applies, with each row meeting all arguments of the given parity in that class. In both cases the criterion is symmetric under transposing the block, because differences of shifts reverse sign or retain sign. Thus whenever these conditions hold, cycles for which no shorter cycle supplies the common neighbor are paired by the equal-length block.

At $r=2$ no shorter cycle can supply the common neighbor. Hence every length at least four has even multiplicity. For odd $\ell\ge5$, one can also take $r=3$. The only shorter cycle that can supply a common neighbor at this separation has length three, so the number of $\ell$-cycles linked to a three-cycle is even.

For a cycle $S$ the total number of reachable other vertices in $S$ by two-edge paths is

$$
\ell_S-3=\sum_T b_{ST}(b_{TS}-1).
$$

For a fixed starting vertex, each neighbor in $T$ gives paths to $b_{TS}-1$ other vertices of $S$, and none of the endpoints is repeated. An equal-length term is even, a longer term is zero, and a shorter term is its length ratio minus one. Thus a cycle of even length has a shorter linked cycle of even length ratio.

In particular, every six-cycle links to a three-cycle, since it needs a shorter linked cycle and the only possible length is three.

## The graph on the three-cycles

The number $c$ of three-cycles is odd because 135 is odd and every length at least four occurs an even number of times. Form a simple graph $H$ on the three-cycles, joining two when the corresponding block of $A$ is nonzero. A block between three-cycles is a matching, since two vertices in a three-cycle have no common neighbor. A larger cycle cannot link to two three-cycles. Therefore the common-neighbor blocks between any two distinct three-cycles can come only from other three-cycles. Each common intermediate three-cycle contributes a matching, and together the matchings give the all-ones block. Thus each pair of vertices in $H$ has exactly three common neighbors.

If $c>1$, let $Q$ be the adjacency matrix of $H$ and $d_i$ its degrees. We have $Q^2=3J+\operatorname{diag}(d_i-3)$. Commuting $Q$ with this identity gives $(3-Q_{ij})(d_i-d_j)=0$. So $H$ is regular of some degree $d$, and $d(d-1)=3(c-1)$. Necessarily $d\ge4$, since $d\ge3$ and $d=3$ would force $c=3$. The nonconstant eigenvalues of $Q$ are $\pm\sqrt{d-3}$. Trace zero then forces $d-3=t^2$ and $t\mid d$, hence $t\mid3$. It follows that $d=4$ or $12$, and $c=5$ or $45$. Including $c=1$ gives three options.

## The matrix on the cycle indicators

Let $C$ be the matrix of the restriction of $A$ to the subspace of vectors constant on each deficiency cycle, in the basis of normalized cycle indicators. It is symmetric and has diagonal zero. For $v_S=\sqrt{\ell_S}$ we have

$$
C_{ST}=b_{ST}\sqrt{\ell_S/\ell_T},\qquad
Cv=12v,\qquad C^2=9I+vv^\top.
$$

Thus $M=C+3I-vv^\top/9$ is positive semidefinite. It is zero on $v$, since $v^\top v=135$, and on the orthogonal complement its eigenvalues are zero and six. We use Schur complements of $M$ by its rows and columns for the three-cycles.

## One three-cycle is impossible

Call a larger cycle attached if it links to the sole three-cycle. There are 36 attached vertices in total, since each of the three small vertices has 12 neighbors, and each attached vertex has one neighbor in the three-cycle. Let $U$ be the union of the attached cycles and $V$ the 96 remaining vertices. For each large vertex $x$, the all-ones block of $A^2$ to the three-cycle gives three two-step paths. Each is through $U$, and each neighbor of $x$ in $U$ gives one such path. Thus every large vertex has exactly three neighbors in $U$.

In the Schur complement of the three-cycle row of $M$, the diagonal at a large cycle of length $\ell$ is $3-\ell/6$ if attached and $3-\ell/8$ otherwise. Indeed the three-cycle entry on the diagonal of $M$ is $8/3$, and the large-to-small entry is $(2/3)\sqrt{\ell/3}$ if attached, or $-\sqrt{3\ell}/9$ otherwise. Therefore attached lengths are in $\{6,9,12,15,18\}$ and other lengths are at most 24.

An attached 18-cycle $S$ would have zero Schur diagonal, so the entire corresponding row of the Schur complement would vanish. For any cycle $T$ in $V$ this gives $C_{ST}=\sqrt{18\ell_T}/12$ and therefore $b_{ST}=\ell_T/12$. The only possible integer choices within the length bound are 12 and 24, neither comparable by divisibility to 18. This excludes 18.

The attached lengths 6, 9, and 15 occur an even number of times. This follows for six from the fact every six-cycle is attached, and for nine and 15 by taking $r=3$. Two attached 15-cycles would leave six vertices in $U$, which is too few for a pair of six-cycles. If nine occurs, there must be four nine-cycles. Two would leave 18 vertices in $U$, which is impossible since a pair of six-cycles and a single twelve-cycle each contribute 12. With four nine-cycles, a cycle in $V$ can link to $U$ only if its length is a multiple of nine. This contradicts $|V|=96$.

It remains to consider $a$ attached six-cycles and $b$ attached twelve-cycles with $a+2b=6$. A cycle in $V$ must link to $U$. By divisibility the only lengths possible are 4, 6, 12, 18 and 24. Lengths 18 and 24 cannot supply three links to $U$ per vertex, since from a larger cycle there is at most one link to each smaller length, with degree one for each. A cycle of length four or six in $V$ has no linked shorter cycle with even ratio, because it does not link to the three-cycle and no other cycle of length less than four exists. This contradicts the parity count above. Consequently all eight cycles in $V$ have length 12. Since the total number of length-12 cycles is even, $b$ is even. If $b=0$, each of the eight cycles in $V$ can link to at most one size-six component, contradicting its three neighbors in $U$. Thus $b=2$ and $a=2$.

An attached twelve-cycle cannot link to a six-cycle. Its link to the three-cycle contributes three to the parity count for common neighbors inside the twelve-cycle. A link from it to a six-cycle would contribute one more, and no other odd contribution is possible. This would contradict the required odd total. But then each attached six-cycle has all three neighbors in $U$ in the other six-cycle. That block alone would give $3(3-1)=6$ to the count for its within-cycle common neighbors, which has total $6-3=3$. This contradiction excludes $c=1$.

## Five three-cycles force twenty six-cycles

Here $H$ is the complete graph on five vertices. Every three-cycle has degree four to the other three-cycles, so each of its vertices has eight neighbors in the large cycles. A large cycle links to at most one three-cycle. The total of $5\cdot3\cdot8=120$ neighbors over the five three-cycles accounts exactly for the 120 vertices in large cycles. Thus the large cycles partition into five groups of 24 vertices according to their attached three-cycle. Each large vertex has three large neighbors in its own group and two large neighbors in each of the other four groups. This follows by counting length-two paths to the three vertices of the relevant small cycle. For another group one of those paths goes through the vertex's small-cycle neighbor, leaving two such paths through the other group's large vertices.

The block of $M$ on the five three-cycles is $2I+(2/3)J$, with inverse $(I-J/8)/2$. A large cycle of length $\ell$ in group $i$ has column to the small cycles equal to $\sqrt{\ell/3}(3e_i-\mathbf 1)/3$. Its Schur complement diagonal is $3-\ell/4$. The Schur complement off-diagonal at large cycles $S,T$ is $C_{ST}-\sqrt{\ell_S\ell_T}/4$ if they are in the same group and $C_{ST}-\sqrt{\ell_S\ell_T}/12$ if they are in different groups. These formulas follow by multiplying by the inverse of the small block.

Thus all large lengths are 6, 9, or 12. A twelve-cycle would have zero Schur complement diagonal. Its row would vanish, forcing $b_{ST}=\ell_T/4$ in the same group and $\ell_T/12$ across groups. As both numbers must be integers, all large cycles would have length 12. In this case every group has two large cycles, with degree three per vertex to its partner cycle and degree one to each large cycle in another group.

In that case, fix a vertex $x$ of a large cycle $S$. Among vertices of opposite parity in $S$, the unique common-neighbor paths from $x$ to cyclic offsets 3 and 9 go through the three-cycle. Offsets 1 and 11 have no common neighbor. Offsets 5 and 7 require a path each, both through the partner twelve-cycle since all other large blocks have degree one in both directions. If $x$ has $t$ neighbors of the same parity and $3-t$ of the other parity in the partner cycle, the number of such paths to opposite parity in $S$ is $2t(3-t)$. The block description gives these same counts in every row and column for the respective parity. The value is either zero or four, contradicting the required two.

So each large group has four six-cycles or has one six-cycle and two nine-cycles. If a nine-cycle occurs, its two neighbors per vertex in every other group must be in nine-cycles, because six and nine are incomparable by divisibility. Thus every group would have one six-cycle and two nine-cycles, giving five six-cycles. This contradicts the even multiplicity of six. All 20 large cycles must therefore have length six.
