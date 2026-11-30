# An unrestricted leading coefficient of four for the interval product cover

The Erdős–Surányi covering function satisfies $g(n)\le(4+o(1))n$. The main estimate is an additive-error comparison on any positive interval of $M$ consecutive integers. It uses the dimension-one linear sieve on quotients determined by first threshold crossings. The [coefficient-two theorem at vanishing input density](SparseTwoSites.md) then makes the bound uniform in the interval length. The earlier unrestricted bound is $6n+\pi(12n)$. [Tripodo](https://hexagonmath.org/pdf/2611.01306v1)

## The capped score comparison

For each prime $p$ let $f_p$ be a nondecreasing profile on the exponents, with $f_p(0)=0$ and values in $[0,1]$. Put $S(v)=\sum_p f_p(v_p(v))$. Only levels with powers at most $M$ matter on the source, so discard all higher increments. This can only decrease the target penalty. Let $c=4$. We prove that every positive interval $I$ of $M$ integers satisfies

$$ \sum_{a=1}^M(S(a)-c)_+\le\sum_{b\in I}(S(b)-1)_+ + o(M). \tag{1} $$

The error is uniform in the profiles and shift. Let $b_q=f_p(e)-f_p(e-1)$ for $q=p^e$, and set $h=\sum_q b_q/q$. For $h\ge H=101/100$, scale the profiles down to mass exactly $H$, giving score $S_0\le S$. The initial mean of $S_0$ is at least $H-\pi(M)/M$, since the increments on each base sum to at most one. For coordinates $x_p\in[0,1]$ we have

$$ \left(\sum_p x_p-c\right)_+\le e_5((x_p)_p), $$

where $e_5$ is the fifth elementary symmetric polynomial. Indeed, the difference of the right and left sides is separately concave, and on a Boolean vector of weight $j\ge5$ one has $j-c\le j-4\le\binom j5$. The other Boolean cases have zero left side. Expanding the increments of $e_5$ on distinct bases and counting initial multiples bounds its initial mean by $H^5/5!$. Thus the initial mean of $\min(S,c)$ is at least

$$ H-H^5/5!-o(1)>1 $$

for sufficiently large $M$. This implies (1) with no error in the high-mass case, since $\sum_{b\in I}S(b)\ge\sum_{a\le M}S(a)$ by prime-power multiple counts. Henceforth $h<H$.

## Sieve bounds for the quotients

Suppose the forbidden divisibility tests use one power $q_p$ per prime base $p\le Q$, with $q_p\ge p$, and put $V=\prod_p(1-1/q_p)$ over the forbidden tests. Write $\gamma$ for Euler's constant. We use the following consequences of the linear sieve as $Q\to\infty$.

- For $j=3,4$, in an interval of $Y+O(1)$ integers, with $Y\ge Q^j$, the number of integers avoiding all tests is at least $(f(j)-o(1))YV$, where $f(j)=2e^\gamma\log(j-1)/j$.
- In an interval of $Y+O(1)$ integers, with $Y\ge Q^2$, that count is at most $(F(2)+o(1))YV$, where $F(2)=e^\gamma$.

To check the hypotheses, index a squarefree collection of tests by $d=\prod p$, with local density $g(d)=\prod_{p\mid d}1/q_p$. Every collection has intersection count $Yg(d)+O(1)$, including when the product of its actual test moduli is larger than the interval length. The sieve weights supported at base products $d\le D$ act on these intersection counts. They are the usual upper and lower coefficients, since they apply pointwise to the product of bases whose tests a site fails. The dimension-one condition follows from $g(p)\le1/p$ and Mertens' estimate. Also $V\gg 1/\log Q$. For the bound with $Y\ge Q^j$ take $D=Q^j/(\log Q)^4$. The total remainder $O(D)$ is $o(YV)$ uniformly. The sieve parameter approaches $j$, and the sieve functions are continuous at the needed values. This proves the indicated uniform estimates. [Iwaniec's linear sieve, Theorem 4.32 in Tenenbaum](https://www.ams.org/bookstore/pspdf/gsm-163-prev.pdf#page=35) · [Linear sieve functions](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C)

## Comparing first crossings

Order the bases by their first activation powers, omitting identically zero profiles. Fix $t\ge0$. At a source $a\le M$ with $S(a)>c+t$, keep the shortest prefix of its active bases whose scores sum to more than $1+t$. Label it by its exact full powers in $a$, with product $P$. Write $Q$ for the first activation of the last selected base, and $X=M/P$. Each selected score is at most one, so the selected sum is at most $2+t$. The unselected score is greater than two, and all its bases have first activation greater than $Q$. Therefore at least three unselected bases are active, and $X\ge Q^3$.

In the quotient by $P$, require the selected bases themselves to be absent, preserving their exact exponents. At every other base with first activation at most $Q$, exclude that first activation. These are forbidden tests of the type just studied. On the target these conditions certify the same first-crossing label. Thus the target cells for distinct labels at fixed $t$ are disjoint, and their sites all have $S>1+t$.

At every source in a fixed label, the sum of the outside increments exceeds two. If an outside increment with modulus $q$ contributes at such a source, there are at least two other active outside bases. Their activation powers are greater than $Q$ and coprime to $q$ and $P$, so $Q<q\le X/Q^2$. Divide the quotient by this $q$ to estimate the number of sources for the increment. Its base is different from those of all the forbidden tests, so the forbidden conditions are unchanged. The new quotient length is at least $Q^2+O(1)$. For large $Q$, the upper sieve bounds its count by $(F(2)+o(1))XV/q$. Summing the increments and dividing by two bounds the initial source count by

$$ \frac{F(2)+o(1)}2\,XV\sum_{Q<q\le X/Q^2}\frac{b_q}q. $$

If $Q^3\le X\le Q^4$, the outside reciprocal mass is at most $\log2+o(1)$ by Mertens' estimate on primes in $(Q,Q^2]$. Higher powers above $Q$ contribute $O(Q^{-1/2})$ in total. For bases above $\sqrt Q$ sum their reciprocal geometric tails from the second power, and for the other bases use a tail at most $2/Q$ per base. Thus the upper source coefficient is below $f(3)$ by a fixed margin, as $F(2)\log2/2<f(3)$. If $X\ge Q^4$, the outside mass is below $H$ and we use the target lower bound at $f(4)$. Again there is a strict margin since $F(2)H/2<f(4)$, using $H=1.01<\log3$. Consequently there is an absolute $Q_0$ such that the target count dominates the initial count for all labels with $Q\ge Q_0$.

For $Q<Q_0$, inclusion-exclusion over the finitely many base tests yields $YV+O_{Q_0}(1)$ in any interval of $Y+O(1)$ integers. The same increment sum upper bounds the source count by $(HXV+O_{Q_0}(\pi(X)))/2$, because the increments sum to at most one on each later base and any contributing modulus is at most $X$. The target count is $XV+O_{Q_0}(1)$, and $V$ is bounded below in terms of $Q_0$. There is therefore a fixed $X_0$ such that the target dominates whenever $X\ge X_0$. The remaining labels have bases at most $Q_0$ and exact powers at most $M$, so their number is $O_{Q_0}((\log M)^{\pi(Q_0)})$. At each $t$ they have at most $X_0$ sources per label. This error bound is uniform in $t$. Initial scores are at most $\log M/\log2$, so integrating over $t$ makes the total error $o(M)$. Integrating the first-crossing counts for all other labels proves (1).

## From capped scores to the product cover

For valuation prices $z_p\ge0$, truncate the target exponents at $\lfloor\log M/\log p\rfloor$ and put $W(v)=\sum_p z_p v_p(v)$ with that convention. Take $S$ to be the sum of the capped per-prime contributions and write $E=W-S$. Then $(W-1)_+=E+(S-1)_+$, and $E$ is a nonnegative combination of prime-power divisibility indicators. Its target total is at least its initial total. Consequently, for any $n$ distinct initial inputs, (1) gives the fractional valuation cover bound

$$ \sum_{a\in A}W(a)-\sum_{b\in I}(W(b)-1)_+\le c n+o(M). $$

The expression on the left is the objective for nonnegative valuation prices in the dual of the site selection program with weights in $[0,1]$. The primal is feasible by the full interval's multiple counts. If $n/M$ is bounded below, the error is $o(n)$ and a minimum-mass fractional vertex rounds upward at a cost at most $\pi(M)=o(n)$ sites. The bound holds in this regime. For $n/M\to0$, the [sparse theorem](SparseTwoSites.md) gives $(2+o(1))n$. Any sequence violating the unrestricted leading bound would have a subsequence in one of these two regimes, so $g(n)\le (4+o(1))n$. Intervals through zero have a one-site cover, and wholly negative intervals reflect to positive intervals.
