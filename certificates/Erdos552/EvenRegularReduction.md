# Reducing the asymptotic question to even-regular graphs

Fix a real constant $A\ge-1$. For all sufficiently large integers $d$, any four-cycle-free graph of order at most $d^2+Ad$ and minimum degree at least $d$ has a spanning regular subgraph of degree equal to the largest even integer strictly below $d$. Thus the loss in minimum degree is at most two, with the same vertices. The required threshold in $d$ may depend on $A$.

It follows that part (ii) of Erdős Problem 552 is equivalent to asking whether the least order $m_{\mathrm e}(k)$ of a four-cycle-free $k$-regular graph, for even $k$, has unbounded surplus $(m_{\mathrm e}(k)-k^2)/k$. This reformulates the unrestricted question using regular graphs. [Minimum-order criterion](SquareStarSizes.md) · [Upstream statements](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/552.lean)

## Finding an even regular factor

Let $G$ have order $N\le d^2+Ad$ and minimum degree at least $d$. Disjoint sets of two-step endpoints give $\Delta(G)(d-1)\le N-1$. In particular $\Delta(G)\le d+C_A$ for all sufficiently large $d$, where $C_A=\lceil A\rceil+2$. Put $k=2\lfloor(d-1)/2\rfloor$ and $R=d-k\in\{1,2\}$.

For disjoint vertex sets $S,T$ put $s=|S|$, $t=|T|$ and let $\tau$ count the components $C$ of $G-(S\cup T)$ with $k|C|+e(C,T)$ odd, where $e(C,T)$ counts the edges between the two sets. Tutte's factor theorem states that a spanning $k$-regular subgraph exists if every such pair satisfies

$$
ks+\sum_{v\in T}\deg_{G-S}(v)-kt-\tau\ge0.
$$

When $T=\varnothing$ this inequality holds because $k$ is even and $\tau=0$. [Tutte, *The factors of graphs*](https://doi.org/10.4153/CJM-1952-028-2)

For disjoint sets of sizes $s,t$ with $t>0$, putting $e=e(S,T)$, the common-neighbor property gives $\sum_{v\in T}\binom{d_S(v)}2\le\binom s2$. By the mean-square inequality, $e^2\le te+ts(s-1)$. In particular $e\le t+s\sqrt t$. This bound also holds for $t=0$.

Write $U=S\cup T$ and $u=|U|$. We claim that for large $d$ the number of components of $G-U$ is at most $u/4$ whenever $u\ge4$. There are three ranges.

- If $u\le d/5$, each component has internal minimum degree at least $4d/5$. Counting two-step endpoints gives each such component more than $N/2$ vertices for large $d$. Thus there is at most one component.
- If $d/5<u\le4N/5$, let $B$ be the union of the components of size at most $N/400$. Each such component has mean internal degree at most $\sqrt{N/400}+1\le d/16$ for large $d$, by counting neighbor pairs. Thus $e(B,U)\ge(15d/16)|B|$. But $e(B,U)\le u+|B|\sqrt u\le u+(9d/10)|B|$ by the preceding bipartite count. This gives $|B|\le80u/(3d)$. There are at most 400 other components. Since $u>d/5$, the total is at most $80u/(3d)+400\le u/4$ for sufficiently large $d$.
- If $u>4N/5$, there are at most $N-u<u/4$ components.

In particular $\tau\le(s+t)/4$ for $s+t\ge4$. For $s+t\le3$ there is at most one component by the first range. Then, when $t>0$, the left side of Tutte's inequality is at least $(k-t)s+Rt-1\ge0$ for large $d$.

It remains to verify the factor inequality when $s+t\ge4$ and $t>0$. The sum of the $G-S$ degrees in $T$ is at least $dt-e(S,T)$.

If $s\ge\sqrt t$, the quadratic bound on $e$ improves to $e\le s\sqrt t+5t/8$. Indeed its positive root is at most $t/2+s\sqrt t+t^{3/2}/(8s)$ by the square-root inequality. The left side of Tutte's inequality is then at least

$$ (k-\sqrt t-1/4)s + (R-7/8)t\ge (k-\sqrt t-1/4)s+t/8. $$

If the coefficient of $s$ is negative, then $t>(k-1/4)^2\ge(d-9/4)^2$, so $s\le N-t\le (A+9/2)d$. Also $\sqrt t\le d+A/2$, so the coefficient of $s$ is bounded below by $-(A/2+9/4)$. The term $t/8$ dominates for large $d$.

If $s<\sqrt t$, use $e\le(d+C_A)s$. The left side is at least $(R-1/4)t-(R+C_A+1/4)s\ge 3t/4-(C_A+9/4)\sqrt t$, which is nonnegative for all $t$ above a threshold depending only on $A$. For bounded $t$ use $e\le st$ instead, giving $(k-t-1/4)s+(R-1/4)t\ge0$ for large $d$. This completes the factor proof. Taking a subgraph preserves four-cycle avoidance.

## Equivalence of the two order criteria

Let $m(d)$ be the least order of a four-cycle-free graph of minimum degree at least $d$. Its surplus criterion is equivalent to part (ii). For even $k$, the quantity $m_{\mathrm e}(k)$ is finite because a regular bipartite incidence graph of a projective plane is four-cycle-free and has a decomposition into perfect matchings. Taking enough matchings gives a $k$-regular graph.

If $m(d)\le d^2+Ad$ for all large $d$, take $d=k+1$ for even $k$. The preceding factor theorem gives

$$
m_{\mathrm e}(k)\le m(k+1)\le k^2+(A+2)k+1+A
$$

for all large even $k$. Conversely if $m_{\mathrm e}(k)\le k^2+Bk$ for all large even $k$, choose the least even $k\ge d$. This gives $m(d)\le k^2+Bk=d^2+O(d)$. Thus boundedness of the two normalized surpluses is equivalent. When both are finite, the regular-graph limit superior is at most two greater than the unrestricted one, by taking $A$ arbitrarily close above the unrestricted limit superior.

For a $k$-regular four-cycle-free graph on $N$ vertices, the graph $D$ of missing common neighbors is $(N-1-k(k-1))$-regular. If $M$ denotes the original adjacency matrix, then $M^2=(k-1)I+J-D$. The remaining obstruction can therefore be sought in this regular matrix setting with deficiency of order $k$. [Deficiency-two example](CyclotomicDefectTwo.md)

## An equivalent test at exact orders

Part (ii) also holds if and only if, for every integer $a\ge1$, there are infinitely many even $k$ for which no $k$-regular four-cycle-free graph exists on exactly $k^2+ak$ vertices. In the forward direction, the unbounded surplus of $m(d)$ gives arbitrarily large $d$ with $m(d)>d^2+(a+3)d$. Take the least even $k\ge d$. Monotonicity gives $m(k)\ge m(d)>k^2+ak$ for sufficiently large $d$.

Conversely, at such an order $N=k^2+ak$ the factor theorem with $d=k+1$ rules out every four-cycle-free graph of minimum degree at least $k+1$, for large $k$ with $a$ fixed. Thus $f(n)\le N$ for $n=N-k-1$. The resulting deficit is bounded below by

$$
n+\sqrt n-f(n)\ge \sqrt{k^2+(a-1)k-1}-k-1\longrightarrow (a-3)/2.
$$

Taking $a$ arbitrarily large gives part (ii). At the exact testing orders in this formulation, $D$ has degree $(a+1)k-1$.
