# Restricting the asymptotic question to square star sizes

Let $f(n)=R(C_4,K_{1,n})$, and let $m(d)$ be the least order of a four-cycle-free graph of minimum degree at least $d$. This minimum exists by the polarity graphs of finite planes of arbitrarily large prime-power order. The minimum-order criterion is

$$
\limsup_{n\to\infty}\bigl(n+\sqrt n-f(n)\bigr)=+\infty
\quad\Longleftrightarrow\quad
\limsup_{d\to\infty}\frac{m(d)-d^2}{d}=+\infty.
$$

The left side is the assertion in part (ii) of Erdős Problem 552. In this criterion, its limit superior can be restricted to the perfect-square star sizes. In fact it can be restricted to any unbounded sequence of positive integers whose successive square roots have bounded gaps. [Upstream statements](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/552.lean) · [Parsons, *Ramsey graphs and block designs I*](https://doi.org/10.1090/S0002-9947-1975-0396317-X)

## Trimming a graph to a prescribed order

In a four-cycle-free graph, two distinct vertices share at most one neighbor. Removing a vertex and all its neighbors therefore decreases each surviving degree by at most one. If instead the removed set consists of the vertex and only part of its neighborhood, each surviving degree decreases by at most two. The second unit can come from adjacency to the removed vertex itself.

Suppose $m(d)\le d^2+Ad$ for all sufficiently large $d$, for a constant $A\ge0$. Let $N$ be a large proposed order, and take $d=\lceil\sqrt N\rceil+1$. The Moore counting bound $m(d)\ge d(d-1)+1$ follows by counting the disjoint sets of length-two endpoints through the neighbors of any vertex. In particular $m(d)>N$. Since $\sqrt N>d-2$, the order excess $m(d)-N$ is less than $(A+4)d$.

Take a witness graph of order $m(d)$. Delete a full closed neighborhood whenever some such neighborhood fits within the outstanding excess. Each full deletion loses at most one in minimum degree, and the first $j$ full deletions remove at least $j(d+1)-j(j-1)/2$ vertices. Take $L=\lceil A\rceil+5$. For all large $d$, the first $L$ full deletions would remove more than $(A+4)d$ vertices. Hence at most $L-1$ full deletions are needed. Whenever no full neighborhood fits and there is still an excess, take that many vertices from one closed neighborhood, including its center. This last deletion loses at most two in degree. The resulting graph has order exactly $N$ and minimum degree at least $d-L-1\ge\sqrt N-L$.

For a sufficiently large star size $n$ put $D=\lfloor\sqrt n\rfloor-L$ and $N=n+D$. The preceding graph of order $N$ has minimum degree at least $D$. Its complement has maximum degree at most $n-1$, so $f(n)>N$ and $f(n)>n+\sqrt n-L$. This excludes an unbounded deficit if the minimum-order surplus divided by $d$ is bounded above.

## Producing witnesses on a prescribed sequence

Now suppose the minimum-order surplus divided by $d$ has infinite limit superior. Fix $c>0$ and an unbounded sequence of star sizes with successive square-root gaps bounded by $B$. For each large $d$ choose the first size $n$ in that sequence with $\sqrt n\ge d+c$. Then $\sqrt n\le d+c+B$, so

$$
n+d\le d^2+(2c+2B+1)d+(c+B)^2.
$$

For infinitely many $d$ the right side is strictly less than $m(d)$. At such a $d$, a four-cycle-free graph of order $n+d$ and minimum degree at least $d$ cannot exist. Thus $f(n)\le n+d\le n+\sqrt n-c$, and the chosen $n$ are unbounded. The perfect squares have successive square-root gaps equal to one.

One consequence is that the orders of finite planes admitting a polarity must have unbounded gaps if part (ii) holds. Indeed, if every sufficiently large integer $d$ were followed within a fixed distance by such an order $q\ge d$, its polarity graph would give $m(d)\le q^2+q+1=d^2+O(d)$. The criterion leaves the unrestricted minimum-order problem as the remaining graph question.
