# The 123-leaf star Ramsey number is 135

**Theorem.** $R(C_4,K_{1,123})=135$.

The [upper-bound proof](HexagonLift.md) rules out a four-cycle-free graph of minimum degree 12 on 135 vertices. The [edge certificate](star123-134.edges) gives the lower bound. It has 134 vertices, 786 edges, minimum degree 11, and at most one common neighbor per pair. Its complement has maximum degree 122, which excludes $K_{1,123}$.

Lean 4.33.1 checked the explicit coloring on 134 vertices. The theorem excludes a red four-cycle and a blue 123-leaf star using the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. Its finite comparisons reduce in the Lean kernel. [Explicit Lean lower-bound proof](Star123.lean)

## Construction

The [135-row incidence matrix](star123-135-incidence.txt) is symmetric. Each row contains twelve ones. Divide the indices into consecutive triples. Two distinct rows of the same triple have disjoint supports, and two rows from different triples meet in exactly one position. In particular, interpreting off-diagonal ones as edges gives a graph with no four-cycle. Each diagonal one marks an absolute point, which has eleven neighbors after its loop is removed. The other vertices have twelve neighbors.

There are 24 absolute points and nine nonabsolute points with no absolute neighbor. Delete the first such nonabsolute point in matrix order, at zero-based index 2, and erase all loops. Every neighbor of the deleted point had twelve neighbors. Relabel the remaining 134 indices in increasing order. The resulting graph has 36 vertices of degree eleven and 98 of degree twelve.

This construction uses the unsigned quotient of Rudolf Mathon's $(45,12,3;\mathbb Z_3)$ generalized Bhaskar Rao design. Ge, Greig and Seberry give that quotient explicitly in Example 6.22 and credit the semiplane construction to Mathon. We permuted its block columns to obtain a symmetric 45-by-45 incidence matrix, then searched for permutations of the three points over each occupied entry. The attached 135-by-135 matrix records a solution with a symmetric matching at every occupied diagonal entry and inverse matchings across each off-diagonal pair. The certificate checks the construction directly through pairwise intersections. [Ge, Greig and Seberry, Example 6.22](https://documents.uow.edu.au/~jennie/WEBPDF/2003_15.pdf#page=18)

## Replay

Keep the incidence matrix, edge list, and [verifier](verify_star123_witness.py) in the same directory. Run `python3 verify_star123_witness.py`. The verifier checks the matrix, identifies its quotient with the published unsigned design, constructs the punctured graph, and compares all edges with the certificate. It then checks degrees and common-neighbor counts directly.

A separate Rust verifier takes just the edge list. It found that 463 unordered pairs have zero common red neighbors and 8,448 have exactly one, accounting for all 8,911 pairs. The maximum blue degree is 122. [Independent edge-list checker](verify_star123.rs) · [General puncturing theorem in Lean](PolarityPuncture.lean)

```sh
rustc --edition=2021 -O verify_star123.rs -o verify_star123
./verify_star123 star123-134.edges
```
