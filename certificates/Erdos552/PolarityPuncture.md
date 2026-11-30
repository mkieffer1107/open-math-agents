# A polarity sufficient for the 123-leaf Ramsey number

Take a configuration of $v$ points and $v$ lines, with $k$ points on each line and at most one line through two distinct points. A polarity pairs points with lines so that $x$ lies on the line paired with $y$ exactly when $y$ lies on the line paired with $x$. The polarity produces a four-cycle-free graph on $v-1$ vertices with minimum degree at least $k-1$.

Join distinct points when either lies on the other’s line. A four-cycle would place two points on each of two distinct lines. The points lying on their own lines, called absolute points, have degree $k-1$. Every other point has degree $k$. Two distinct absolute points cannot be adjacent. If they were, their two different lines would both contain both points. Delete an absolute point when one exists. All of its neighbors had degree $k$, so every remaining point has degree at least $k-1$. If there are no absolute points, every starting degree is $k$ and any point can be deleted.

For a symmetric configuration of 135 points and 135 twelve-point lines, the punctured graph has 134 vertices and minimum degree eleven. Its complement has maximum degree at most 122, so it has no star with 123 leaves. The matching upper bound is 135. [Ramsey upper bound](HexagonLift.md)

A symmetric lift of a quotient of Mathon's design gives an explicit configuration of the required size. Its edge certificate uses a nonabsolute point whose neighbors all have degree twelve as the deleted point. Lean verified the general puncturing theorem. [Construction and coloring](Star123.md) · [General theorem in Lean](PolarityPuncture.lean)
