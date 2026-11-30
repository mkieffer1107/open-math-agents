# Upper bounds from the graph of missing common neighbors

Write $f(n)=R(C_4,K_{1,n})$, with $n$ the number of star leaves. The upper bounds below improve Parsons' general bound by one at nine values of $n$. The same calculation verifies the previously reported upper bound at $n=83$, which meets the independently published lower-bound witness.

| Star leaves $n$ | Minimum degree $k$ ruled out on $n+k$ vertices | Upper bound on $f(n)$ |
| ---: | ---: | ---: |
| 171 | 14 | 185 |
| 291 | 18 | 309 |
| 363 | 20 | 383 |
| 443 | 22 | 465 |
| 531 | 24 | 555 |
| 627 | 26 | 653 |
| 731 | 28 | 759 |
| 843 | 30 | 873 |
| 963 | 32 | 995 |

These bounds extend the spectral argument in Zach's proof at $n=51$. The general upper bound $n+\lceil\sqrt{n-1}\rceil+1$ is recorded in Boza's Corollary 3. [Zach, proof at 51 leaves](https://github.com/zach7036/c4-star-ramsey/blob/main/R_C4_K1_51.md) · [Boza, *Exact Values and Bounds for Ramsey Numbers of C₄ Versus a Star Graph*](https://arxiv.org/abs/2409.12770)

## Forced regularity

Fix an integer $k\ge 4$, let $n=(k-1)^2+2$, and put $N=n+k=k(k-1)+3$. If a graph $G$ on $N$ vertices is $C_4$-free and its complement has no $K_{1,n}$, then $G$ has minimum degree at least $k$. For any vertex $v$, the sets $N_G(u)\setminus\{v\}$, indexed by $u\in N_G(v)$, are disjoint, since an intersection would give a four-cycle. They each have size at least $k-1$, so

$$
d_G(v)(k-1)\le N-1=k(k-1)+2<(k+1)(k-1).
$$

Thus $G$ is $k$-regular. Let $A$ be its adjacency matrix, $J$ the all-ones matrix, and $D$ the adjacency matrix of the graph joining distinct vertices with no common neighbor in $G$. Every pair has zero or one common neighbor. The preceding disjoint sets now have exactly $k(k-1)$ elements in their union, so each vertex has precisely two neighbors in the graph of $D$. This is a disjoint union of simple cycles, and

$$
A^2=(k-1)I+J-D .
$$

The matrices $A$ and $D$ commute because $AJ=JA=kJ$. On the line spanned by the all-ones vector the eigenvalues are $k$ and $2$, respectively. On its orthogonal complement the two matrices have a simultaneous eigenbasis, and the corresponding eigenvalues $\theta,\mu$ satisfy

$$
\theta^2=k-1-\mu,\qquad \mu=\zeta+\zeta^{-1},
$$

where $\zeta$ has order $m$ dividing some cycle length. In particular $1\le m\le N$.

## Exact arithmetic and the trace obstruction

Put $x=k-1$. If $x-\mu$ has nonsquare norm from $\mathbb Q(\mu)$ to $\mathbb Q$, then it is nonsquare in $\mathbb Q(\mu)$. Indeed a square root in that field would be an algebraic integer, and its integer norm would square to the displayed norm. The two roots of $t^2-(x-\mu)$ are therefore conjugate over $\mathbb Q(\mu)$. Since the characteristic polynomial of $A$ has integer coefficients, the two roots have the same multiplicity in its spectrum. They also have the same multiplicity on the orthogonal complement of the all-ones vector, since their absolute values are at most $\sqrt{k+1}<k$. Their trace contributions cancel.

For the norm computation let $Q_m(x)$ be the product of $x-\zeta-\zeta^{-1}$ over primitive $m$-th roots $\zeta$. When $m\ge 3$, the terms pair under inversion, with each distinct $\zeta+\zeta^{-1}$ appearing twice. The primitive $m$-th roots are conjugate, so the positive square root of $Q_m(x)$ is the norm. For $m=1,2$ the norm is $Q_m(x)$ itself. Define $V_0(x)=2$, $V_1(x)=x$ and $V_{j+1}(x)=xV_j(x)-V_{j-1}(x)$. For $x=z+z^{-1}>2$ with $z>1$, induction gives $V_j(x)=z^j+z^{-j}$. Using
$x-\zeta-\zeta^{-1}=(z-\zeta)(1-z^{-1}\zeta^{-1})$ and multiplying over all $m$-th roots gives

$$
\prod_{d\mid m}Q_d(x)=(z^m-1)(1-z^{-m})=V_m(x)-2 .
$$

The accompanying [integer verifier](verify_defect_two.py) uses this recurrence, exact divisions by $Q_d(x)$ for proper divisors $d$, and integer square roots. For $k=14,20,22,30,32$ all of the norms for $1\le m\le N$ are nonsquare. The trace of $A$ would then be $k>0$, contradicting its zero diagonal. For the other four cases the complete list of orders allowing a square norm is as follows.

| $k$ | Order $m$ | $\mu$ | Possible $\theta$ |
| ---: | ---: | ---: | ---: |
| 18 | 6 | 1 | $\pm4$ |
| 24 | 2 | −2 | $\pm5$ |
| 26 | 4 | 0 | $\pm5$ |
| 28 | 1 | 2 | $\pm5$ |

Each possible $\theta$ in its row is an integer. A zero trace would express $-k$ as an integer multiple of its absolute value, which fails in every row. This proves the nine upper bounds.

## Exact value at 83 leaves

At $k=10$ the only square norm occurs at order $4$, where $\mu=0$ and $\theta=\pm3$. The equality $3(a-b)=-10$ for the two multiplicities is impossible. This verifies Zach's upper bound $f(83)\le 93$. The [92-vertex graph](lower_bound_83.edges) from J. Leguina's notes has minimum degree nine, and each pair of vertices has at most one common neighbor, as checked by the same verifier. Its complement has maximum degree $92-1-9=82$, so it establishes the lower bound $f(83)\ge93$. The two results give $f(83)=93$. [Previously reported upper bound](https://github.com/zach7036/c4-star-ramsey) · [Previously reported lower bound](https://github.com/jleguina/open-math-agents/blob/20aac5653aec618e7112b72413fc40564d75a44b/notes/Erdos552/README.txt)

Tripodo independently excluded every symmetric configuration with 93 points and ten incidences per point in a proof dated November 26, 2026. Its conclusion also implies the upper bound at 83 leaves, since any Ramsey witness here would give such a configuration through its adjacency matrix. His earlier result for 59 points also implies the upper bound at 51 leaves. [Configuration on 93 points](https://hexagonmath.org/pdf/2611.01132v1) · [Configuration on 59 points](https://hexagonmath.org/pdf/2611.00901v1)

## A constraint at 123 leaves

At $k=12$, the only square norm occurs at order $1$, where $\mu=2$ and $\theta=\pm3$ on the orthogonal complement of the constant vector. The trace of $A$ on the full $2$-eigenspace of $D$ must be zero, because every other eigenspace has trace zero and $A$ has zero diagonal. Thus $\operatorname{tr}(AD^j)=0$ for each integer $j\ge 0$. All entries of $A$ and $D^j$ are nonnegative, and any two vertices on the same $D$-cycle are joined by a walk of some length in $D$. It follows that each $D$-cycle is an independent set in $G$. In particular, every edge of $G$ has a common neighbor at its endpoints and belongs to exactly one triangle. This restricts any putative 12-regular witness on 135 vertices.

Run `python3 verify_defect_two.py` in this directory to verify the finite norm checks and the edge list. The upper bounds depend only on these integer calculations and the algebraic argument.
