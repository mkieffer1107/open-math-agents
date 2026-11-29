# Reproducing the A373348 semiprime search

For primes $p<q$, the digit test on the sole surviving divisor pattern is
$10^{pq-1}\le p^{p-1}q^{q-1}<10^{pq}$. The crossed exponent pattern is too small.
The integer reduction proves that for $p\ge13$ one only needs to consider
$10^p-2p^2<q<10^p$.

Write $B=10^p$ and $q=B+d$. The natural logarithm of the witness divided by $10^{pq}$ is

$$
(p-1)\log p-p\log 10+(q-1)\log(1+d/B).
$$

For $|d|\le B/2$, integration of $1/(1+x)$ gives
$|\log(1+x)-x|\le x^2$. Thus replacing the last term by $d$
costs at most $(3d^2+|d|)/B$. The program encloses $\log p$ and
$\log 10$ using rational arithmetic. It reduces the arguments to $[1,2]$
and uses 36 terms of the positive series $2\sum_{j\ge0}z^{2j+1}/(2j+1)$
with $z=(x-1)/(x+1)$. It bounds the remainder by a geometric series.

A floating-point estimate proposes a bracket. Rational bounds must prove that
its lower endpoint is below the digit window, its upper endpoint is above, and
each intermediate integer has an unambiguous classification. The normalized
witness is nondecreasing on $q\ge B/2$, since
$(q+1)^q\ge2q^q$ by the first two binomial terms. This makes the bracket
exhaustive in light of the integer reduction and $B\ge4p^2$.

Build with a C++17 compiler and GMP, then run the desired inclusive range.

```sh
c++ -O2 -std=c++17 A373348Search.cpp -lgmpxx -lgmp -o search
./search 13 30000
```

Each TSV row gives $p$, both bracketing offsets, and the offsets inside the
digit window with their compositeness witnesses. A field `d:factor=f` means
$f$ properly divides $10^p+d$. A field `d:MR=a` gives a strong
Miller–Rabin witness at base $a$. Each witness proves compositeness. The
program labels any unresolved case explicitly. The Lean proofs of the
search range and the arithmetic computations have separate verification paths.

The table through 60,000 contains 6,052 prime bases and 13,867 candidates. Of those candidates, 13,100 have a listed proper factor and 767 have a strong Miller–Rabin witness. The run found zero unresolved candidates. For larger searches the program also takes a gcd with the product of primes through ten million and tries a Pollard p−1 step before testing the remaining large candidates.

The Lean module `A373348FiniteTools.lean` supplies independent integer bounds using the binomial theorem and fixed-point repeated squaring. It also proves the Fermat compositeness check. The theorem `SemiprimeBounds.excluded_13_to_100` in `A373348_13_100.lean` uses these tools to exclude every prime pair in its stated range. The calculation can be replayed using Mathlib without the C++ table generator.
