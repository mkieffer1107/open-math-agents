# A six-prime exclusion for odd weird numbers

**If the two smallest prime factors of an odd integer with exactly six distinct prime factors are 3 and 11, that integer cannot be weird.** This holds for arbitrary positive exponents on all six primes.

Liddy and Riedl established the lower bound of six distinct primes for an odd weird number. Their enumerations and Dickson's earlier finiteness theorem motivate working with a fixed number of prime factors. The present exclusion does not impose a bound on the integer itself. [Liddy, *An algorithm to determine all odd primitive abundant numbers with d prime divisors*](https://ideaexchange.uakron.edu/honors_research_projects/728/)

## Proof by finite exponent ranges

A search node records prime bases $p$ and integer exponents $e\ge1$. Each exponent is either fixed at $e$ or ranges over all integers at least $e$. The lower corner of this region represents an integer $m$. The lower bound on the region's abundancy is $\sigma(m)/m$. Replacing the Euler factor at every variable prime by $p/(p-1)$ gives an upper bound $U$.

* If $m$ is perfect or pseudoperfect, every positive multiple is pseudoperfect. The checker either uses perfectness directly or produces a subset of divisors of $m$ summing to $\sigma(m)-2m<m$.
* If $U<2$ and no new prime remains, the entire region is deficient. If $r$ new primes remain, their least base $p$ must satisfy $U(p/(p-1))^r>2$. This bounds the possible next bases.
* If $U>2$, split a variable exponent into the single value $e$ and the tail beginning at $e+1$. If the region has a variable exponent, $U$ cannot equal 2. Its largest variable prime divides the numerator of the unreduced rational product and none of the denominators. The fixed primes are distinct from it, and every variable denominator is smaller than it. If all exponents are fixed, equality is already the perfect case.
* When a single prime remains, take $s=\sigma(m)$ and $d=2m-s>0$. A base $q$ can be discharged for all its exponents and all remaining variable core exponents by showing $mq$ is pseudoperfect. The final-prime criterion uses attainable sums $y,z$ with $z=q(d+y)$. A whole interval of candidate primes can be certified this way. Remaining possibilities are split or tested individually. [Checked final-prime and monotonicity lemmas](Erdos470SubsetBands.lean)

The standalone verifier completed the entire tree in 10,271 regions, with 2,386 pseudoperfect minima, 2,954 terminal deficiency estimates, and no unresolved cases. The largest nondeficient minimum certified pseudoperfect was 292210459765634328314801626540200511773. A separate enumeration with different branching thresholds processed 11,243 regions, returning the same exclusion and the same largest minimum.

## Reproduction

The following command uses only Python's standard library. Its candidate-base filter admits every prime by Fermat's little theorem. Accepting an additional composite in that filter merely creates an extra branch and cannot invalidate a completed negative search. The program exits unsuccessfully if it encounters an unresolved case. [Standalone verifier](Erdos470SixPrimeCheck.py)

~~~sh
python3 Erdos470SixPrimeCheck.py 11
~~~
