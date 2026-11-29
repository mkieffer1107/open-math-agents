# Adding vertices to a finite-plane polarity graph

Let $P$ be a projective plane of order $q$ with a polarity $v\mapsto v^\perp$. Its simple polarity graph has the points as vertices and joins distinct points $v,w$ when $w\in v^\perp$. Consider a graph $G$ obtained by retaining all the original vertices, deleting any collection of original edges, and adjoining $s\ge1$ new vertices with arbitrary incident edges. Assume that $G$ is $C_4$-free and has minimum degree at least $q$.

**Quadratic obstruction.** For $q\ge4$, every such extension satisfies

$$ \boxed{\displaystyle s\ge \frac{(q-4)^2}{4}-\frac{10}{3}.} $$

In particular every family of these extensions with growing plane order satisfies $\liminf s/q^2\ge1/4$. Plane orders $9,11,13$ require at least $3,9,17$ added vertices, respectively. The proof below also gives a sharper single-vertex obstruction at $q=8$.

**A bound for one new neighborhood.** If a new vertex has $h$ old neighbors, then

$$ h(h-7)\ \le\ 3\left(s-1+\binom{s}{2}\right). $$

In particular, a one-vertex extension is impossible for $q\ge8$. For $q=9$, a two-vertex extension is impossible. For $q=11$, even two-, three-, and four-vertex extensions are impossible. This excludes the extension of any order-eleven polarity graph by edge deletions and new vertices as a source of the proposed Ramsey graphs for $n=123,124,125,126$.

## Counting incidences lost from a new neighborhood

Fix a new vertex $x$ with old neighborhood $L$, and put $h=|L|$. For each old vertex $v$ let $j_v$ be its number of new neighbors and let $m_v=|v^\perp\cap L|$. Count all the original incidences, including $v\in v^\perp$ at an absolute point. Each pair of distinct points of $L$ is on a unique line, and this line is the polar of exactly one point. Hence

$$ \sum_v\binom{m_v}{2}=\binom h2. $$

Every old vertex has at most one surviving old neighbor in $L$. Two such neighbors would give a four-cycle through $x$. Each old vertex $v$ retains at least $q-j_v$ of its $q+1$ original incidences as ordinary edges to old points. Thus it loses at most $1+j_v$ incidences, counting its absolute loop as lost whenever present. In particular $m_v\le 2+j_v$.

Write $a_+=\max(a,0)$. At least $(m_v-1)_+$ incidences from $v$ into $L$ have been lost. Polarity incidence is symmetric and the retained edges are undirected, so the sum of these losses is bounded by the total losses at vertices of $L$. Each other new vertex has at most one common old neighbor with $x$. Consequently

$$ \sum_v(m_v-1)_+\ \le\ \sum_{u\in L}(1+j_u)\ \le\ 2h+s-1 . $$

There is a second bound from pairs of new vertices. Each such pair has at most one common old neighbor, so

$$ \sum_v\binom{j_v}{2}\le\binom s2. $$

For nonnegative integers $m\le 2+j$,

$$ 2\binom m2\ \le\ 3(m-1)_+ +3\binom j2. $$

For $m\le3$ the first term on the right suffices. For $m\ge4$ we have $j\ge m-2$, and the inequality reduces to $(m-1)(m-3)\le3(m-2)(m-3)/2$, which holds for $m\ge4$. Summing the three bounds gives $h(h-1)\le6h+3(s-1+\binom s2)$, as claimed.

## The four small extensions

| New vertices $s$ | Upper bound on each $h$ | A new vertex with at most this many new neighbors |
| ---: | ---: | ---: |
| 1 | 7 | 0 |
| 2 | 7 | 1 |
| 3 | 8 | 2 |
| 4 | 9 | 1 |

For the last row, every $C_4$-free graph on four vertices has a vertex of degree at most one. Indeed, if it contains a triangle and the fourth vertex has two neighbors on it, those four vertices contain a four-cycle. A triangle-free graph of minimum degree two on four vertices also contains a four-cycle. Thus the minimum degree of a proposed extension is at most $7,8,10,10$, respectively.

An order-nine plane has 91 points. The second row therefore excludes the 93-vertex, minimum-degree-nine target for $n=84$ from all such extensions. A projective plane of order eleven has 133 points. The four Ramsey candidates in question have $n+11$ vertices and minimum degree eleven, so they are precisely the four excluded orders above. The restriction on retained old edges is essential to the statement. The underlying Ramsey question permits all graphs. [Boza, *Exact values and bounds for Ramsey numbers of $C_4$ versus a star graph*](https://arxiv.org/abs/2409.12770)

## A bound coupling all the new vertices

Let $X$ be the set of new vertices. For each $x\in X$, write $L_x$ for its old neighborhood and write $h_x,t_x$ for its numbers of old and new neighbors, respectively. We claim

$$ \sum_{x\in X} h_x(h_x-7)\ \le\ 6\left(\binom{s}{2}-\sum_{x\in X}\binom{t_x}{2}\right). $$

For each old vertex $v$ let $E_v$ be the set of old points corresponding to original incidences lost at $v$, including the absolute loop when present. Set $K_v=|E_v|\le1+j_v$, $e_{vx}=|E_v\cap L_x|$ and $m_{vx}=|v^\perp\cap L_x|$. At most one neighbor in $L_x$ survives, so $m_{vx}\le1+e_{vx}$. For fixed $v$, an unordered pair of distinct points of $E_v$ can occur in at most one $L_x$, since two old points cannot both neighbor the same two new vertices. Thus

$$ \sum_{x\in X}e_{vx}(e_{vx}-1)\le K_v(K_v-1). $$

Every pair of points of $L_x$ lies on a unique polar line. Furthermore, each lost incidence ending at $u$ contributes to $e_{vx}$ at exactly the $j_u$ new neighbors of $u$. Polarity exchanges the endpoints of each lost incidence, giving $\sum_{v,x}e_{vx}=\sum_u j_u K_u$. We can therefore sum $m_{vx}(m_{vx}-1)\le e_{vx}(e_{vx}-1)+2e_{vx}$ to obtain

$$
\begin{aligned}
\sum_x h_x(h_x-1)
&\le \sum_v\bigl(K_v(K_v-1)+2j_vK_v\bigr)\\
&\le 3\sum_v j_v(j_v+1)
 = 6B+6\sum_x h_x,
\qquad B=\sum_v\binom{j_v}{2}.
\end{aligned}
$$

Each pair of new vertices has at most one common neighbor among all the old and new vertices together. Hence $B+\sum_x\binom{t_x}{2}\le\binom{s}{2}$, proving the joint bound.

## The quadratic obstruction

Write $b$ and $a$ for the means of $h_x$ and $t_x$ over the new vertices. The joint bound and the mean-square inequality give

$$ (b-7/2)^2+3(a-1/2)^2\le 3(s-1)+13. $$

The new vertices have mean degree $a+b\ge q\ge4$. Weighted Cauchy–Schwarz gives

$$ (q-4)^2\le ((b-7/2)+(a-1/2))^2\le \frac43\left((b-7/2)^2+3(a-1/2)^2\right). $$

Combining and rearranging proves $s\ge(q-4)^2/4-10/3$. In particular one cannot expand an order-eleven polarity graph by these operations to any of the proposed graphs for $n=123$ through $130$, including the gap at $n=128$. An independently known graph at $n=127$ comes from a different construction. [Published $n=127$ certificate](https://github.com/jleguina/open-math-agents/blob/20aac5653aec618e7112b72413fc40564d75a44b/notes/Erdos552/certs/cert_n127_N138.txt)

A related one-vertex result bounds the net edge gain when a diameter-two graph is modified by deleting old edges and attaching a single vertex. Equation (4) of Lemma 2.3 gives a net gain of at most two edges. The quadratic obstruction above uses the minimum degree and counts the neighborhoods of all new vertices together. [*Four-cycles one edge above the extremal threshold*, Lemma 2.3](https://hub.valency.io/works/W_f7998n5n)
