# Two-sided interval estimates for smooth divisor conditions

Let $P\ge2$, let $s_P(m)$ be the largest divisor of $m$ supported on primes at most $P$, and let $D$ be any divisor-closed set of $P$-smooth positive integers. Put

$$ V(P)=\prod_{p\le P}(1-1/p),\qquad \mu=V(P)\sum_{d\in D}d^{-1}. $$

For a sufficiently small absolute $b>0$, uniformly over all positive intervals $J$ of length $t\to\infty$, $2\le P\le t^b$, and all such $D$, one has

$$ \left|\{m\in J:s_P(m)\in D\}\right|=t\mu\left(1+O\left(e^{-c\log t/\log P}\right)+o(1)\right) $$

for an absolute $c>0$. The $o(1)$ is uniform. In particular the comparison is relative on both the initial and shifted intervals. It strengthens the one-sided estimates used in the [near-quadratic cover](NearQuadratic.md).

## Truncating the prime-factor scan

Let $Y=t^{1/4}$. Scan bases in increasing order and multiply one factor at a time for each prime, stopping as soon as the partial product reaches $Y$. If the scan never stops, its output is $s_P(m)<Y$. A stopped label consists of the partial product $d$ and its greatest prime $p$. Then $Y\le d<YP$, the valuations required at bases below $p$ are exact, and the valuation at $p$ is required only to be at least $v_p(d)$. The condition that this is the first time the product reaches $Y$ is determined by $d$ itself. The labels for incomplete and complete scans are disjoint.

For a complete scan with output $d<Y$, divide by $d$ and exclude every prime at most $P$ from the quotient. For a stopped scan exclude only the primes strictly below its terminal base $p$. In either case the quotient interval has length $t/d+O(1)\gg t^{3/4}/P$. The interval fundamental lemma gives the count for that label as

$$ \frac{t}{d}V_0\left(1+O(e^{-c\log t/\log P})+o(1)\right), $$

where $V_0=V(P)$ for a complete scan and $V_0=\prod_{r<p}(1-1/r)$ for a stopped one. Indeed the relative sieve error is $O(u^{-u/2})$ with $u$ at least a constant multiple of $\log t/\log P$, and the absolute remainder is $o(t V_0/d)$ uniformly in these quotient lengths. An empty sieve condition has the same estimate by counting multiples. [Fundamental lemma for intervals, Theorem 1.4.2](https://dms.umontreal.ca/~andrew/PDF/Book.To1.4.pdf)

These label weights are their exact probabilities in the independent model in which the exponent at prime $p$ has tail probability $p^{-k}$ at level $k$. Denote the model smooth part through prime bound $U$ by $S_U$, and denote the model probability $\Pr(S_U\in D)$ by $\mu_U$. For the full model $\mu_P=\mu$. An empty $D$ has no accepted labels, so assume henceforth it contains one.

## Bounding the stopped labels

For any $U\ge2$ and $a=\min(1/2,1/\log U)$, the model moment $\mathbb E S_U^a$ is bounded by an absolute constant. Its Euler product is $\prod_{p\le U}(1-1/p)/(1-p^{-1+a})$. The logarithm of the product is at most a constant times $\sum_{p\le U}(p^a-1)/p\ll a\log U$, using $a\log U\le1$ and the bound $\sum_{p\le U}(\log p)/p\ll\log U$ from Chebyshev's estimate.

The event $S_U\in D$ is decreasing in the independent exponents. The weight $S_U^a$ is increasing. Harris's inequality, or successive conditioning on the separate exponent coordinates, gives $\mathbb E[S_U^a\mathbf 1_{S_U\in D}]\le\mu_U\mathbb E S_U^a$. Therefore

$$ \Pr(S_U\in D,\ S_U\ge Y)\ll\mu_U\exp\left(-c_1\frac{\log Y}{\log(2+U)}\right). \tag{1} $$

Since all primes strictly between $U$ and $P$ can be absent, $\mu_U\le\mu V(U)/V(P)$. For $U=P$ this and (1) bound the part of the full model accepted by $D$ with smooth part at least $Y$.

Partition the possible terminal bases into bands $\sqrt U<p\le U$ with $U=P^{2^{-j}}$ for successive $j\ge0$ until all primes are included. For a stopped label in this band, condition on the absence of any further factors through $U$, including additional powers of the terminal base. The conditional probability is $V(U)/V(p^-)$, which is bounded below absolutely by Mertens' estimates and $p>\sqrt U$. The extra condition realizes the exact smooth part $S_U=d$. These extensions of distinct stopped labels are disjoint. Hence the probability of stopped labels in this band with $d\in D$ is at most a constant times the left side of (1). Also $\mu_U\ll \mu\log(2+P)/\log(2+U)\ll\mu\,2^j$ in a nonempty band. Summation over bands gives

$$ \Pr(\text{the scan stops at a label }d\in D)\ll\mu\sum_{j\ge0}2^j\exp\left(-c_2 2^j\frac{\log Y}{\log P}\right)\ll\mu e^{-c_3\log Y/\log P}. $$

The complete accepted labels have model mass between $\mu-O(\mu e^{-c_3\log Y/\log P})$ and $\mu$. Every site with $s_P(m)\in D$ has an accepted label by downward closure. Every site with a complete accepted label has $s_P(m)\in D$. The count of labels and the model tail bounds prove the stated comparison.

## A uniform upper bound for shorter intervals

For any $t\ge1$, with $P$ unconstrained, the same method gives

$$ |\{m\in J:s_P(m)\in D\}|\ll \mu t\frac{\log(2+P)}{\log(2+\min(P,t))}. $$

For large $t$, set $U=\min(P,t^b)$ and drop the tests on primes above $U$. The original condition implies $s_U(m)\in D$, which has shifted count $O(\mu_Ut)$ by the comparison just proved. Use $\mu_U\le\mu V(U)/V(P)$. For bounded $t$ the trivial upper estimate suffices, since $\mu\ge V(P)$ whenever $D$ is nonempty. This includes the usual short-interval upper bound for rough integers by taking $D=\{1\}$.
