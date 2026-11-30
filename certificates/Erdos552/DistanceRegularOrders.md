# Distance-regular graphs at the exact testing orders

For each fixed integer $a\ge1$, and all sufficiently large integers $k$, no distance-regular four-cycle-free graph of valency $k$ has exactly $k^2+ak$ vertices. These are the exact testing orders in the [regular-graph reduction](EvenRegularReduction.md).

## The fourth distance sphere

Let $G$ be any four-cycle-free graph of minimum degree at least $k$ on $N=k^2+ak$ vertices. For every vertex $x$, at least $k(k-1)$ distinct vertices other than $x$ are endpoints of two-step walks from $x$. Indeed, choose $k$ neighbors of $x$ and then $k-1$ other neighbors of each of them. A repeated endpoint gives a four-cycle. The ball of radius two about $x$ therefore contains at least $k(k-1)+1$ vertices. If $k\ge a+2$, any two such balls intersect, so $G$ is connected and has diameter at most four.

The complement of each radius-two ball has size at most $(a+1)k-1$. All neighbors of any vertex at distance four from $x$ lie in that complement. The neighborhoods of distinct vertices intersect in at most one vertex. Thus $a+2$ vertices at distance four from $x$ would give at least $(a+2)k-\binom{a+2}{2}$ distinct vertices outside the ball. For $k>\binom{a+2}{2}$ this is impossible. In particular the graph joining pairs at distance four has maximum degree at most $a+1$.

## Diameter four

Suppose now that $G$ is distance-regular of diameter four. Write $b_i$ and $c_i$ for the numbers of neighbors of a vertex at distance $i$ from a fixed vertex that are at distance $i+1$ and $i-1$, respectively. Use $a_i=k-b_i-c_i$ for the number at distance $i$. Let $A_j$ be the matrix joining pairs at distance $j$, with $A_0=I$ and $A_1=A$ the adjacency matrix. The entrywise identity

$$
AA_j=b_{j-1}A_{j-1}+a_jA_j+c_{j+1}A_{j+1}
$$

holds with terms outside the distance range omitted. As $c_{j+1}>0$ for $j<4$, each $A_j$ is a polynomial in $A$. The same identity shows that the five-dimensional span of the $A_j$ contains every power of $A$. It therefore contains every power of $A_4$.

Every component of the graph with adjacency matrix $A_4$ has diameter at most four. In a component of diameter at least five the first six powers $I,A_4,\ldots,A_4^5$ would be linearly independent, by comparing entries on pairs at respective distances $0,\ldots,5$ in that component. Its maximum degree bound then gives at most

$$
B(a)=1+(a+1)(1+a+a^2+a^3)
$$

vertices in each component. As the powers of $A_4$ are constant on each distance relation of $G$, a component of the distance-four graph is a union of entire $G$-distance spheres about any of its vertices.

Write $\varepsilon=a_1\in\{0,1\}$. Two adjacent vertices have at most one common neighbor, and two vertices at distance two have exactly one, so $c_2=1$. The first and second distance sphere sizes are $k$ and $k(k-1-\varepsilon)$. The third sphere has size $k(k-1-\varepsilon)b_2/c_3\ge k-2$, since $b_2\ge1$ and $c_3\le k$. If $k>B(a)+2$, none of these spheres fits in a component of the distance-four graph. Every component is consequently the union of its chosen vertex and its entire fourth sphere. Thus the distance-four graph is a union of cliques of a common size $r\le B(a)$.

For every $x$, the third sphere about $x$ is the disjoint union of neighborhoods of the $r-1$ other vertices in its distance-four component. These neighborhoods lie in the third sphere by the triangle inequality and the component's pairwise distance-four property. They are disjoint for the same reason. Every vertex in the third sphere belongs to one of them because $b_3\ge1$. Counting the spheres now gives

$$
N=1+k+k(k-1-\varepsilon)+k(r-1)+(r-1)
  =k^2+(r-1-\varepsilon)k+r.
$$

The required order is divisible by $k$, whereas $1\le r<k$.

## Diameter at most three

Diameter at most two is impossible when $k\ge2$, since a ball of radius two in a $k$-regular graph has at most $k^2+1$ vertices. For diameter three the first and second spheres again have sizes $k$ and $k(k-1-\varepsilon)$. The third has size $(a+\varepsilon)k-1$. Counting edges between the last two spheres gives

$$
k(k-1-\varepsilon)b_2=((a+\varepsilon)k-1)c_3.
$$

The factor $(a+\varepsilon)k-1$ is coprime to $k$. It follows that $k\mid c_3$, and $1\le c_3\le k$ gives $c_3=k$. Hence

$$
(k-1-\varepsilon)(b_2-a-\varepsilon)=(a+\varepsilon)(1+\varepsilon)-1.
$$

If $k>2a+3$, the right-hand side is nonnegative and smaller than $k-1-\varepsilon$. Consequently it vanishes and $a=1$, $\varepsilon=0$, $b_2=1$.

This is the Moore graph branch. Every vertex in the third sphere about $x$ has all its neighbors in the second sphere because $c_3=k$. The neighborhoods there are disjoint because $b_2=1$. Since the graph has diameter three, equality or distance three is an equivalence relation with $k+1$ classes of size $k$. Each vertex is adjacent to exactly one vertex in each other class. Add a new vertex joined to each class, then join one more vertex to the $k+1$ new class vertices. This gives a triangle-free and four-cycle-free $(k+1)$-regular graph on $(k+1)^2+1$ vertices. Indeed, the classes are independent, any pair in a class previously had no common neighbor, and the old edges between any two classes form a matching. The enlarged graph is a Moore graph of diameter two. Hoffman and Singleton's theorem leaves $k=6$ and the possible $k=56$ under $k>2a+3$. The latter requires a Moore graph of degree $57$. [Hoffman and Singleton](https://people.orie.cornell.edu/dpw/orie6334/HoffmanS60.pdf) · [Restriction with four eigenvalues and no distance-regularity assumption](FewEigenvalues.md)

Taking $k>\max\{56,2a+3,\binom{a+2}{2},B(a)+2\}$ excludes both diameter cases. The distance-algebra argument is specific to distance-regular graphs. The bound on the fourth sphere holds without that hypothesis.
