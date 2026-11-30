# Unrestricted exponents above the deficiency-six core 315

**No number $315\prod_{i=1}^7 p_i^{a_i}$ is odd weird when $624<p_1<\cdots<p_7$ are primes and $a_i\ge1$.** Here $624=\sigma(315)$. There are no bounds on the exponents or on the completed integer. The general proper-divisor interval theorem supplies the excess bound $B$ from $p_1,p_2$. An abundant number in the family with excess at least $B$ is pseudoperfect. The interval reaches throughout the relevant upper range, and every subset below $B$ uses only seed divisors and divisors of the form $p_i d$ with $d\mid315$. [General interval proof and source credits](Erdos470DeficiencySixShell.md)

## Bounding the prime supports

In an abundant completion the first six primes satisfy $p_i\le4\cdot315$. At each prefix, both the already selected bases and the as-yet unselected bases are bounded by their saturated geometric factors $p/(p-1)$. For remaining bases the factors at the least possible ordered primes maximize the product. The search stops at the first next prime for which this upper product is at most two.

At a selected set of six primes, let $M_0=315\prod_{i=1}^6 p_i$ and $S_0=\sigma(M_0)$. The seventh prime $q$ must satisfy

$$
q\ \ge\ \max\left(p_6+1,\ \left\lceil
\frac{S_0-(B-1)}{2M_0-S_0}\right\rceil\right)
$$

because a smaller $q$ makes even $M_0q$ abundant with excess at least $B$. Pseudoperfectness of that number extends to its multiples. Let $\rho=(624/315)\prod_{i=1}^6p_i/(p_i-1)$. The seven-prime proof gives $\rho<2$ and $q<2/(2-\rho)\le626^2$ as a necessary condition for abundance. This yields a finite, explicit last-prime interval for every support.

## Exact exhaustion of exponent ranges

For each support start with all exponents at least one. A search node records a lower exponent for each prime and identifies which coordinates are fixed at that lower exponent. If the number at the lower vertex is nondeficient, it can decide the entire node. A perfect vertex is pseudoperfect. An abundant vertex with excess at least $B$ is pseudoperfect by the interval theorem, and a smaller positive excess can be checked against the divisors at most that excess. All higher vertices in the node are multiples of the lower vertex.

At a deficient lower vertex, an upper bound on the abundancy in the node comes from saturating each free exponent's divisor-sum factor to $p/(p-1)$. If this upper bound is at most two, the entire node is deficient or perfect. Otherwise choose the free coordinate with smallest first omitted power $p^{a+1}$ and split into the value $a$ and all values at least $a+1$.

This procedure terminates without a prescribed maximum exponent. In an infinite branch every exponent that stays bounded must eventually become fixed. Otherwise its bounded first omitted power would eventually be smaller than those of all coordinates that grow without bound and would force another split of that coordinate. At least one coordinate grows without bound, because every split either fixes a coordinate or increases its lower endpoint. The lower and upper abundancy values then converge to the same limit, replacing precisely the unbounded coordinates by their saturated factors. A branch that survives indefinitely must have limit two. But the largest saturated prime divides the numerator of this limiting ratio and divides no denominator factor. It divides neither the seed nor another prime's power, and every saturated denominator is a smaller prime minus one or the same prime minus one. This rules out a limit of two. Each node has only two children, so the absence of infinite branches implies finite exhaustion.

## Verification

The Python verification and the native GMP audit each completed 32 disjoint shards, with different partitions on the first two primes. They agreed on 440,512 six-prime prefixes, 5,771,160 integer positions in the last-prime intervals, and 822,770 complete prime supports. Both visited 43,235,510 exponent boxes and found zero positive-excess lower vertices below $B$. The longest last-prime interval contained 192 integers. Other than the initial exponents one, the largest exponent examined was five, reached by the stopping conditions above.

The Python code recomputes each node's exact divisor-sum factors from its lower exponents. The GMP audit instead advances the lower divisor sum by $\sigma(pN)=p\sigma(N)+\sigma(N)/\sigma(p^a)$ when $p^a$ is the selected power already in $N$, and replaces one factor of the upper bound when fixing a coordinate. It uses GMP integers throughout the exponent recursion. Unsigned 128-bit arithmetic is sufficient for the prime enumeration and the initial node because the first six primes are at most 1260 and the last is at most $626^2$.

The [Python verifier](Erdos470DeficiencySix315AllPowersCheck.py), [GMP verifier](Erdos470DeficiencySix315AllPowersAudit.cpp), and [matched receipts](Erdos470DeficiencySix315AllPowersCounts.json) reproduce the computation. The GMP version needs a C++17 compiler supporting unsigned 128-bit integers and the GMP headers and libraries.

    c++ -O3 -std=c++17 Erdos470DeficiencySix315AllPowersAudit.cpp -lgmpxx -lgmp -o shell-audit
    for i in $(seq 0 31); do
        python3 Erdos470DeficiencySix315AllPowersCheck.py "$i" 32
        ./shell-audit 315 "$i" 32
    done
