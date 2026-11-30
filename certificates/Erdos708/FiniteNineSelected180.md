# Nine-input covers for selected maxima from 141 to 180

Assume the reported small-order bounds through $g(7)\le9$ and $g(8)\le11$. Then $\tau(A,I)\le12$ for every nine-input instance with maximum at most 180. The [per-maximum table](FiniteNineSmall/selected141-180.tsv) handles 20 maxima from 143 to 180. The other twenty maxima between 141 and 180 were certified by the first finite sweep, and the preceding grouped-prime proof covers all maxima through 140. [Finite sweep](FiniteNineMiddle.md) · [Proof through 140](FiniteNineThrough140.md)

The replay uses the same upward closure, prime incidence and three-factor incompatibility as the [proof through maximum 140](FiniteNineThrough140.md). In particular, a prime at least $13$ occurring in a counterexample must divide at least three inputs. As $13\cdot17>180$, each remaining input can supply an occurrence of at most one such distinct prime. The enumerator checks these demands against the remaining compatible integers at each partial set. [Enumerator source](FiniteNineSmall/enumerate_extended.cpp)

The cumulative-GCD, anchor and factorization tests leave 34 target products at $M=152$ and one at $M=161$. The [grouped-prime check](FiniteNineSmall/grouped_primes.py) covers all 35 by choosing groups of prime multiples and repairing any shared sites as in the proof through 140. Every row has zero remaining targets after this check. The replay uses no residue calculation and reaches its final arbitrary-divisor anchor check with an empty target list.

From the directory containing this note, run the following with Python 3.8 or later and a C++17 compiler supporting unsigned 128-bit integers.

```sh
python3 FiniteNineSmall/replay_extended.py --table FiniteNineSmall/selected141-180.tsv --workers 8
```
