# Incidence completion under a bound on the leave spectrum

Fix an integer $a\ge1$ and a real number $0\le\delta<1$. For all sufficiently large $k$, let $G$ be a $k$-regular four-cycle-free graph on $N=k^2+ak$ vertices. Write $A$ for its adjacency matrix and $D$ for the adjacency matrix joining distinct pairs with no common neighbor in $G$. Suppose

$$
\lambda_{\min}(D)\ge -(a+1+\delta).
$$

Then the edges of $D$ decompose into cliques, with exactly $a+1$ cliques through each vertex. Adding the cliques as lines to the neighborhood incidence structure of $G$ gives a finite linear space that embeds in a projective plane of order $k+a$. The spectral condition is equivalent to the nonprincipal adjacency eigenvalues of $G$ having absolute value at most $\sqrt{k+a+\delta}$. This condition is extra to the [unrestricted exact-order problem](EvenRegularReduction.md).

## Parameters and the clique bound

Put $L=a+1$, $\beta=L+\delta$, $B=\lceil 2\beta(\beta-1)\rceil$, and $r=\lceil\beta^2\rceil+1$. The matrix $D+\beta I$ is positive semidefinite. Counting two-step endpoints in $G$ gives

$$
A^2=(k-1)I+J-D,\qquad d:=\deg D=(a+1)k-1 .
$$

Choose an integer $M$ large enough that, for $\alpha=M/(M+\beta-1)$,

$$
(L+1)\alpha>\beta,\qquad
\delta+2L(1-\alpha)<1,\qquad
2(\beta-\alpha)+(r-1)(1-\alpha)-2\alpha\sqrt r<0.
$$

These choices exist since $\alpha$ tends to one. Put $m=B+1$ and choose a fixed integer

$$
T>\max\{4B,\ m+5B,\ m+(m+1)B,\ M+(r+1)B,\ M+(4L+2)B+2LMB+2\}.
$$

Finally let $K$ be a Ramsey number such that every graph on $K$ vertices has a clique of size $T-1$ or an independent set of size $r$. In what follows take $k\ge\max\{a,r-1,2\}$ sufficiently large that

$$
d>(L-1)(k+a+2r-1)+K .
$$

All these constants are chosen before the embedding theorem is applied.

If a vertex outside a clique $Q$ of size $t$ has $s$ neighbors in $Q$, the Schur complement of the block $(\beta-1)I_t+J_t$ in $D+\beta I$ gives

$$
0\le\beta-\frac{s}{\beta-1}+\frac{s^2}{(\beta-1)(t+\beta-1)} .
$$

Thus $s(t+\beta-1-s)\le\beta(\beta-1)(t+\beta-1)$. One of the two factors on the left is at least $(t+\beta-1)/2$, so either $s\le B$ or $t-s\le B$. For a vertex in $Q$, the same dichotomy holds because its neighbor count in $Q$ is $t-1$.

## Classes associated with large cliques

For each clique $Q$ of size at least $T$, set

$$
F_Q=\{v:|Q\setminus N_D(v)|\le B\}.
$$

It contains $Q$, and vertices outside $F_Q$ have at most $B$ neighbors in $Q$.

If $Q$ and $R$ are such cliques and $|Q\cap F_R|>2B$, then $F_Q=F_R$. To see this, put $Q'=Q\cap F_R$. Each vertex of $Q'$ misses at most $B$ vertices of $R$. Every vertex of $R\setminus F_Q$ misses at least $|Q'|-B$ vertices of $Q'$. Counting the missed incidences shows that $|R\setminus F_Q|<2B$. Since $|R|>4B$, reversing the roles of $Q$ and $R$ also gives $|Q\setminus F_R|<2B$.

If $v\in F_Q\setminus F_R$, then $|Q\cap R|\le 2B$, by counting the misses of $v$ in $Q$ and its neighbors in $R$. At least $|Q|-5B$ vertices of $Q$ are outside $R$, adjacent to $v$, and in $F_R$. Select $m$ of these. Then select $m$ vertices of $R$ that are nonneighbors of $v$ and are neighbors of every selected vertex of $Q$. The latter selection rules out at most $B+mB$ vertices of $R$. The combined set is a clique on $2m$ vertices, of which $v$ sees exactly $m>B$. This contradicts the clique bound. The reverse difference is ruled out by exchanging $Q$ and $R$. Therefore distinct sets $F_Q,F_R$ have $|Q\cap F_R|,|R\cap F_Q|\le2B$.

Each vertex of $F_Q$ has at most $r-1$ nonneighbors other than itself in $F_Q$. Otherwise take a vertex $p$ and $r$ of its nonneighbors $z_i$ there. Select $M$ common neighbors of $p,z_1,\ldots,z_r$ inside $Q$, possible since each misses at most $B$ vertices. The Schur complement of this clique subtracts $\alpha J$ from the principal block of $D+\beta I$ on $p,z_1,\ldots,z_r$. On the vector with value $1$ at $p$ and $1/\sqrt r$ at each $z_i$, its quadratic form is at most

$$
2(\beta-\alpha)+(r-1)(1-\alpha)-2\alpha\sqrt r,
$$

since the $p,z_i$ entries are $-\alpha$ and the other off-diagonal entries are at most $1-\alpha$. This contradicts the choice of $M$.

Write $t=|F_Q|$. The $G$-neighborhoods of these vertices intersect in exactly one vertex for each nonedge of $D$ in $F_Q$ and are disjoint for each edge of $D$. The first two terms of inclusion–exclusion give

$$
N\ge\left|\bigcup_{x\in F_Q}N_G(x)\right|
\ge kt-t(r-1)/2 .
$$

Our lower bound on $k$ implies $t\le N/(k-(r-1)/2)\le k+a+2r$.

## Every edge lies on one new line

From any list of at most $2L$ distinct classes $F_{Q_i}$, one can choose a clique of $M$ vertices from each representative $Q_i$ so that the chosen sets are disjoint and have no edges between them. Given up to two specified vertices, the chosen vertices can also be made adjacent to each specified vertex exactly for the classes containing that vertex. For each $Q_i$, discard the at most $2B$ vertices in each other class. A selected vertex from a different representative then has at most $B$ neighbors in $Q_i$. Enforce the specified vertex conditions by discarding at most $B$ mismatching vertices per condition and omitting the specified vertices themselves. The bound on $T$ leaves room to choose the $M$ vertices successively.

No vertex belongs to $L+1$ distinct classes. Apply the selection to those classes and the specified vertex. Each selected clique contributes $\alpha$ to its Schur complement diagonal adjustment, yielding the negative diagonal $\beta-(L+1)\alpha$.

At a vertex $v$, consider the neighbors outside all its classes. If there are at least $K$, either $T-1$ form a clique, which together with $v$ gives another class containing them, or $r$ are independent, which gives an induced star with least eigenvalue $-\sqrt r<-\beta$. Both are impossible. Hence with at most $L-1$ classes through $v$, its degree is at most $(L-1)(k+a+2r-1)+K$. Our bound on $k$ rules this out. Every vertex therefore belongs to exactly $L$ classes.

For distinct vertices $u,v$, apply the selection to all the classes containing either, and both specified vertices. Let $m_{uv}$ be the number of common classes. The resulting two-by-two Schur complement has diagonal $\beta-L\alpha$ and off-diagonal $D_{uv}-m_{uv}\alpha$. Its positive semidefiniteness gives

$$
|D_{uv}-m_{uv}|
\le \beta-L\alpha+m_{uv}(1-\alpha)
\le\delta+2L(1-\alpha)<1 .
$$

Both counts are integers, so $m_{uv}=D_{uv}$. In particular the classes are cliques and decompose the edges of $D$. Conversely, any such clique decomposition with $L$ cliques at each vertex has $D+LI=PP^{\mathsf T}$, where $P$ is its point–clique incidence matrix. Thus $\lambda_{\min}(D)\ge-L$ in this case.

## The embedding and its arithmetic consequence

Each clique in $D$ has size at most $k+a$, since its vertices' $G$-neighborhoods are disjoint and each has size $k$. At a point $x$, the $L$ cliques through it have a total of $d$ other points counted with multiplicity. Bounding the sizes of the other $L-1=a$ cliques by $k+a$ shows that each clique has size at least $k+a-a^2$.

On the vertices of $G$, use the neighborhoods as the original lines and add these cliques as new lines. Each pair lies on exactly one line, by the codegree condition for an original line and the clique decomposition for a new line. Each point lies on $k+L=k+a+1$ lines. For $q=k+a$ every line has size at least $q-a^2$, and the largest point degree is $q+1$. The Beutelspacher–Metsch embedding theorem gives an embedding into a projective plane of order $q$ for all sufficiently large $q$, since the shortfall $a^2+1$ from line size $q+1$ is fixed. [Beutelspacher and Metsch, *Embedding finite linear spaces in projective planes, II*](https://doi.org/10.1016/0012-365X(87)90098-7) · [Beutelspacher, Theorem 2.2.1](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/657/625)

For each fixed $a$, take $q=k+a\equiv3\pmod9$, with $q\equiv1\pmod4$ if $a$ is odd and $q\equiv2\pmod4$ if $a$ is even. The Chinese remainder theorem gives infinitely many such $q$, with even $k$. The prime $3$ occurs to odd valuation so $q$ is not a sum of two squares. The Bruck–Ryser theorem excludes a projective plane of this order. Consequently at these orders any sufficiently large $k$-regular witness must have a nonprincipal adjacency eigenvalue of absolute value greater than $\sqrt{k+a+\delta}$. [Bruck and Ryser](https://doi.org/10.4153/CJM-1949-009-2)
