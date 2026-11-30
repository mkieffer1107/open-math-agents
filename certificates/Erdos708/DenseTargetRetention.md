# Two sites per input up to interval lengths $625n/309$

For all sufficiently large $n$, every set $A$ of $n$ distinct integers in $[2,M]$ with $M\le625n/309$ has a product cover of at most $2n$ sites in every interval of $M$ consecutive integers. The [dense interval proof](DenseCovers.md) gives a fractional cover by retaining on each target site the largest input proportion among its dividing prime powers. This note bounds the cost using overlaps in the shifted interval and gives an integer verifier for the resulting density inequalities.

## Source feasibility

Write $a=n/M$. For $0<t<1$ keep the smallest power of each prime for which more than $1-t$ of its initial multiples belong to $A$. Let $Q$ be this set of retained powers, with reciprocal mass $s$. Its initial union occupies at most $a+ts$ of $[1,M]$. The same inequality holds for the expected union after keeping each power independently with some probability $\lambda_q\in[0,1]$, using reciprocal mass $s=\sum_q\lambda_q/q$. It follows by summing the numbers of corresponding multiples outside $A$.

To obtain an asymptotic lower bound for this initial union, consider the measure putting weight $\lambda_q/q$ at $x_q=\log q/\log M$. Pass to a limit $\nu$ along a subsequence of instances with bounded mass. On positive exponents $\nu$ is bounded above by $dx/x$ by the prime reciprocal estimate, and it can have an atom at zero. Let $H$ be a subsequential limit of the diagonal sum $\sum_{q^2\le M}(\lambda_q/q)^2$. The weighted inclusion-exclusion calculation in the [previous proof](DenseCovers.md) gives

$$ U_0\ge s-\frac{s^2}{2}+\frac12\nu^2\{x+y>1\}
 +\frac{1-s/4}{6}\nu^3\{x+y+z<1\}+\frac{(1-s/2)^2}{2}H. \tag{1} $$

This holds over the range $0\le s\le3/2$ used here. The last term retains the diagonal contribution. In detail, the initial pair correction contributes $H/2$, whereas the subtraction of repeated indices in the triple term costs at most $(1-s/4)sH/2$. Their difference is the displayed term. The floor errors on distinct triples with exponent sum at most $1-\epsilon$ are $o(M)$ by unique factorization. Then let $\epsilon\downarrow0$.

We use (1) with fixed extraction mass $s=3/2$ to bound the full mass. If the full mass is at least $3/2$, choose the $\lambda_q$ to obtain mass exactly $3/2$. In this check one may drop $H$. The finite lower bound for the right side of (1) over the extracted measure rules out full mass at least $3/2$ whenever it exceeds $a+(3/2)t$.

## Overlaps in the shifted interval

Now use the full set $Q$ and let $m$ be the reciprocal mass of those $q\le M^{0.33}$. Set $B=\sum_{q\le M^{0.33}}q^{-2}$, using subsequential limits when writing asymptotic bounds. For the small set of powers, the target pair count divided by $M$ is $(m^2-B)/2+o(1)$. The triple count is at most $m/3$ times this pair main term, up to $o(1)$. Each triple is counted at three pairs, and adjoining an extra modulus multiplies its main term by at most that modulus's reciprocal. The floor errors are $o(M)$ because all triple products are distinct and at most $M^{0.99}$. Three-term Bonferroni bounds the small union above by

$$ m-(1-m/3)(m^2-B)/2+o(1). $$

Add the nonsmall powers one at a time, counting for each only its sites outside the small union. For one such $q$ with exponent at most $x$, use among the small powers only those with exponents at most

$$ y=\min(0.33,(1-x)/2-0.001). $$

For $y\le0$ take no contribution. If their reciprocal mass is at least $h$, with $0\le h\le1$, their union within the multiples of $q$ has limiting lower proportion at least $(h-h^2/2)/q$ in the original interval. In fact one can thin the smaller powers to mass $h$ in the weighted union argument. In the quotient by $q$, the singleton and pair main terms give the lower bound by Bonferroni. The relative error in the quotient count is $o(1)$ uniformly for this fixed cutoff pair, since $x+2y\le0.998$ and all counts of moduli are bounded by their numeric range. Conditional counts on different larger powers can all be subtracted from their separate singleton upper bounds, because each removes only a site already counted in the small union.

Use the bins $[0,0.33]$, $(0.33,0.5]$ and $(0.5,1]$. In either of the last two bins, take chunks of mass $1/100$ in the limit measure, starting from the largest exponents. If the right endpoint is $b$, the exponents in chunk $j$, beginning at $j=0$, are at most $x_j=b(100/101)^j$. This uses the exponent density bound and $e^{1/100}>101/100$. Since the possible mass between its conditional cutoff $y_j$ and $0.33$ is at most $\log(0.33/y_j)$, for this chunk use

$$ h_j=\min\big(1,(m-\log(0.33/y_j))_+\big). $$

The cross-overlap gain contributed by the chunk is at least $(h_j-h_j^2/2)/100$. At positive exponents the limit measure has no atoms. These limiting chunk estimates follow for the actual modulus weights by taking any slightly smaller subchunks and using convergence at their cutoffs. A small outward error in $x_j$ still leaves a fixed margin in the bound on $x_j+2y_j$.

Consequently the retained-fraction deletion at this threshold has the lower bound

$$ \left(1-s+(1-m/3)(m^2-B)/2+\sum_j(h_j-h_j^2/2)/100\right)_+. \tag{2} $$

The sum is over the chosen chunks in the last two bins. The initial union bound (1), together with $U_0\le a+ts$, limits the diagonal $B$ in (2) because $B\le H$.

## Exact finite inequalities

The [verifier](verify_dense_retention.cpp) uses integer arithmetic, with $100$ mass units and $1000$ threshold steps. The inputs are the lower and upper densities in millionths and an optional step in those units. At each threshold it makes the following estimates.

- For each bin choose the number of complete mass chunks. The mass in the bin lies between that number divided by $100$ and the same bound plus $1/100$. Use the minimum value of $s-s^2/2$ at the resulting two endpoints of $s$, and the coefficients of the pair, triple and diagonal terms from (1). The lower and upper quantile endpoints are rounded outwards. Prefix counts enumerate the guaranteed ordered pairs and triples with exponent sum strictly above or below one, respectively.
- The available source upper bound is $a+ts$, rounded outward and evaluated at the upper mass endpoint. Discard cases where it is below the computed source lower bound. In each remaining case its slack bounds $B$ above using the diagonal coefficient in (1). A second bound on $B$ comes from packing reciprocal mass in the largest individual capacities $1/2,1/3,1/5,\ldots$. Any decreasing list of reciprocals of powers from distinct bases has $i$th entry at most the reciprocal of the $i$th prime. Filling those capacities in decreasing order therefore bounds the sum of squares above by convexity. The program rounds the capacities and the resulting diagonal bound up.
- Evaluate (2) using the upper bound on $s$ and $B$, the lower bound on $m^2$, and the upper bound on $m$ in the positive factor $1-m/3$. The conditional gains use the lower small-bin mass. The logarithms in those gains are rounded up by checking a rational lower Taylor sum for the exponential, so the conditional contributions are rounded down. Minimize the resulting deletion bound over feasible cases.
- Use only thresholds at which the separate mass-$3/2$ extraction inequality excludes full mass $s\ge3/2$. Each right endpoint supplies a lower bound throughout the preceding threshold subinterval since the target avoidance decreases with $t$. Sum these contributions. For a density interval use its upper endpoint for every feasibility check and its lower endpoint for the required deletion fraction $1-2a$.

The exact checks cover the density range $[494400,497600]/10^6$ in steps of $200/10^6$. The four output columns are the two density endpoints in millionths, the lower deletion bound in billionths, and $1-2a$ in billionths. The first row is `494400 494600 11487270 11200000`. Every row has a strict positive margin.

```sh
c++ -std=c++17 -O2 verify_dense_retention.cpp -o verify_dense_retention
./verify_dense_retention 494400 497600 200
```

The lower density endpoint is $309/625$. The upper endpoint exceeds $100/201$, where the [previous dense interval proof](DenseCovers.md) takes over. The strict margins over the finite collection of cells give a uniform margin for sufficiently large $M$ by the preceding subsequence estimates. The fractional retained weights satisfy every prime-power level, since each multiple of $q$ retains at least its input proportion and the interval has at least the initial number of multiples. The optimum fractional solution has at most $o(M)$ fractional coordinates, bounded by the number of prime powers at most $M$. Rounding up fits within the deletion margin. Intervals containing zero use that site, and wholly negative intervals reflect to positive intervals.
