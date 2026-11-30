# Exclusions for odd weird numbers with six or seven prime divisors

**If the two smallest prime factors of an odd integer with exactly six distinct prime factors are 3 and 11, that integer cannot be weird.** This holds for arbitrary positive exponents on all six primes.

**Every odd weird number with at most seven distinct prime factors is divisible by 3.** The seven-prime verification also allows arbitrary positive exponents.

Liddy and Riedl established the lower bound of six distinct primes for an odd weird number. Their enumerations and Dickson's earlier finiteness theorem motivate working with a fixed number of prime factors. The present exclusion does not impose a bound on the integer itself. [Liddy, *An algorithm to determine all odd primitive abundant numbers with d prime divisors*](https://ideaexchange.uakron.edu/honors_research_projects/728/)

## Proof by finite exponent ranges

A search node records prime bases $p$ and integer exponents $e\ge1$. Each exponent is either fixed at $e$ or ranges over all integers at least $e$. The lower corner of this region represents an integer $m$. The lower bound on the region's abundancy is $\sigma(m)/m$. Replacing the Euler factor at every variable prime by $p/(p-1)$ gives an upper bound $U$.

* If $m$ is perfect or pseudoperfect, every positive multiple is pseudoperfect. The checker either uses perfectness directly or produces a subset of divisors of $m$ summing to $\sigma(m)-2m<m$.
* If $U<2$ and no new prime remains, the entire region is deficient. If $r$ new primes remain, their least base $p$ must satisfy $U(p/(p-1))^r>2$. This bounds the possible next bases.
* If $U>2$, split a variable exponent into the single value $e$ and the tail beginning at $e+1$. If the region has a variable exponent, $U$ cannot equal 2. Its largest variable prime divides the numerator of the unreduced rational product and none of the denominators. The fixed primes are distinct from it, and every variable denominator is smaller than it. If all exponents are fixed, equality is already the perfect case.
* When a single prime remains, take $s=\sigma(m)$ and $d=2m-s>0$. A base $q$ can be discharged for all its exponents and all remaining variable core exponents by showing $mq$ is pseudoperfect. The final-prime criterion uses attainable sums $y,z$ with $z=q(d+y)$. A whole interval of candidate primes can be certified this way. Remaining possibilities are split or tested individually. [Checked final-prime and monotonicity lemmas](Erdos470SubsetBands.lean)

The standalone verifier completed the entire tree in 10,271 regions, with 2,386 pseudoperfect minima, 2,954 terminal deficiency estimates, and no unresolved cases. The largest nondeficient minimum certified pseudoperfect was 292210459765634328314801626540200511773. A separate enumeration with different branching thresholds processed 11,243 regions, returning the same exclusion and the same largest minimum.

## Restrictions on all six-prime cases

Every hypothetical odd weird number with exactly six distinct prime factors is divisible by at least one of **15, 231, 273**. If the first prime were at least 5, its abundancy would be less than the product of $p/(p-1)$ over $5,7,11,13,17,19$, which is less than 2. If the first were 3 and the second at least 13, the product for $3,13,17,19,23,29$ would again be less than 2. The preceding proof rules out a second prime of 11. The second prime is consequently 5 or 7.

If the second prime is 7 and the third is at least 31, the limiting abundancy is at most $(3/2)(7/6)(31/30)^4<2$, since $7\cdot31^4=6{,}464{,}647<6{,}480{,}000=8\cdot30^4$. The exponent-region verifier excludes all four intervening possibilities. Thus when the second prime is 7, the third is 11 or 13. All these statements allow arbitrary exponents.

| First three bases | Regions checked | Pseudoperfect minima | Unresolved |
| --- | ---: | ---: | ---: |
| 3, 7, 17 | 71,278 | 16,593 | 0 |
| 3, 7, 19 | 30,001 | 6,888 | 0 |
| 3, 7, 23 | 382 | 77 | 0 |
| 3, 7, 29 | 2 | 0 | 0 |

If the smallest primes are $(3,7,11)$, the exponent of 3 must be at least 9. If they are $(3,7,13)$, the exponent of 3 must be at least 5. These two restrictions come from fixing each smaller exponent of 3 in the verifier and allowing arbitrary exponents on the other five primes.

When the two smallest primes are 3 and 5, the third is at most 37. If it is at least 59, the four remaining primes are bounded below by 59, 61, 67 and 71 in order. Their limiting Euler factors, together with those of 3 and 5, give an abundancy ratio below 2 because

$$
15\cdot59\cdot61\cdot67\cdot71=256{,}806{,}645
<257{,}241{,}600=16\cdot58\cdot60\cdot66\cdot70.
$$

The same verifier excludes the four possible third primes strictly between 37 and 59.

| First three bases | Regions checked | Pseudoperfect minima | Unresolved |
| --- | ---: | ---: | ---: |
| 3, 5, 41 | 64,200 | 15,014 | 0 |
| 3, 5, 43 | 24,450 | 5,524 | 0 |
| 3, 5, 47 | 4,657 | 930 | 0 |
| 3, 5, 53 | 669 | 122 | 0 |

## Seven distinct prime factors without 3

If $3$ does not divide an odd integer with seven distinct prime factors, its least five primes are at least $5,7,11,13,17$ in order. If it omits any prime from $5,7,11,13,17,19$, the sixth and seventh primes are at least 23 and 29. The limiting Euler product for $5,7,11,13,17,23,29$ is below 2. Thus any abundant integer in this class has $5,7,11,13,17,19$ as its first six primes. Start the exponent-region verifier with these six fixed bases, each with exponent at least one, and leave the seventh base and all exponents unrestricted. The verifier terminated after checking 999 regions, including 229 pseudoperfect minima and 272 terminal deficiency bounds, with zero unresolved cases.

## Reproduction

The following command uses only Python's standard library. Its candidate-base filter admits every prime by Fermat's little theorem. Accepting an additional composite in that filter merely creates an extra branch and cannot invalidate a completed negative search. The program exits unsuccessfully if it encounters an unresolved case. [Standalone verifier](Erdos470SixPrimeCheck.py)

~~~sh
python3 Erdos470SixPrimeCheck.py 11
for p in 17 19 23 29; do python3 Erdos470SixPrimeCheck.py 7 "$p" || exit 1; done
for p in 41 43 47 53; do python3 Erdos470SixPrimeCheck.py 5 "$p" || exit 1; done
for e in 1 2 3 4 5 6 7 8; do
  python3 Erdos470SixPrimeCheck.py 7 11 --three-exact "$e" || exit 1
done
for e in 1 2 3 4; do python3 Erdos470SixPrimeCheck.py 7 13 --three-exact "$e" || exit 1; done
~~~

The seven-prime result can be reproduced from the same file.

~~~python
from math import prod
from Erdos470SixPrimeCheck import Exclusion

core = (5, 7, 11, 13, 17, 19)
upper_without_19 = core[:-1] + (23, 29)
assert prod(upper_without_19) < 2 * prod(p - 1 for p in upper_without_19)
check = Exclusion(None, support=7)
check.visit([(p, 1, True) for p in core])
assert not check.unresolved
print(check.counts)
~~~
