# The 45-triangle deficiency case on 135 vertices

The [cycle classification](DegreeTwelve.md) reduces one case of the 135-vertex, degree-12 lower-bound search to a three-fold graph covering. This case cannot occur. The calculation uses the complete classification of strongly regular graphs with parameters $(45,12,3,3)$ by Coolsaet, Degraer and Spence, and tests every graph in their catalogue. [Classification paper](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_13/PDF/v13i1r32.pdf) · [Author-hosted matrix catalogue](https://www.maths.gla.ac.uk/~es/SRGs/45-12-3-3)

Suppose the deficiency graph consists of 45 disjoint triangles. Each is independent in $G$, and the block between two of them is empty or a matching of size three. The graph on the triangles, adjacent when the block is nonempty, has degree 12 and exactly three common neighbors for every pair, as proved in the cycle classification. Hence it is one of the 78 graphs in the published catalogue.

## The finite equations

Identify each fiber with $\mathbf F_3$. With an arbitrary orientation on each quotient edge, its matching is a bijection $x\mapsto s x+t$ with $s\in\{1,-1\}$ and $t\in\mathbf F_3$. Its inverse has the same $s$ and offset $-st$. For any pair of distinct quotient vertices there are exactly three two-step paths. Their three composed bijections must be pointwise distinct, since two equal images of a label would yield two common neighbors in the lift.

Two affine bijections with different signs agree at one label. Thus the signs of the three compositions must agree, giving two homogeneous linear equations over $\mathbf F_2$ for each pair. Relabeling the fibers by $x\mapsto -x$ as needed makes every sign on a spanning tree $+1$. This imposes one equation per tree edge without losing any lift.

Once the signs are fixed, the three composed offsets are linear forms in the edge offsets over $\mathbf F_3$. Three elements of $\mathbf F_3$ are distinct exactly when they sum to zero and the first differs from the second. For every pair we add the sum equation and retain the nonzero difference condition. Translation of the fiber labels sets all tree offsets to zero. If a negative-sign edge exists, a further common translation sets its offset to zero while keeping the tree offsets zero.

The [verifier](verify_triangle_lift.py) checks each catalogue graph against the defining parameters. It computes the complete basis of the sign system and checks the offset equations for each assignment. It reduces each required nonzero difference modulo the offset equations. In every case except one, a difference reduces to zero. The remaining case is catalogue graph 5 under one sign assignment, with 12 free offsets. The verifier exhausts their three possible values at each coordinate, pruning only when a required difference has become fully determined and is zero. No assignment survives.

Save the [author-hosted catalogue](https://www.maths.gla.ac.uk/~es/SRGs/45-12-3-3) as `coolsaet-degraer-spence-45-12-3-3.txt` in the same directory. Run `python3 verify_triangle_lift.py` with Python 3.8 or later. The verifier depends on the published catalogue's completeness and checks the covering equations independently.
