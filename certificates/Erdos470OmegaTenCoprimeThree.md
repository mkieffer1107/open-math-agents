# A divisibility restriction at ten prime factors

**An odd weird number coprime to 3 has at least eleven prime factors counted with multiplicity.** Equivalently, any odd weird number with exactly ten prime factors is divisible by 3.

The exclusion through multiplicity nine implies that every proper divisor of a hypothetical odd weird number with ten prime factors is deficient. Otherwise a perfect or abundant proper divisor would have a pseudoperfect representation that scales to the whole number. The separate unrestricted-exponent result for seven distinct primes shows that a hypothetical example coprime to 3 has at least eight distinct bases. [Exclusion through nine factors](Erdos470OmegaNine.md) · [Divisibility by 3 with up to seven distinct primes](Erdos470SixPrime.md)

Ordering the prime bases increasingly leaves the following exponent patterns. To obtain an ordered pattern of length $r$, choose $r-1$ of the nine cuts between ten factors. Each checked branch starts the least prime at 5 and applies the deficient-prefix stopping rules of the preceding proof.

| Distinct prime bases | Exponent patterns | Unresolved |
| ---: | ---: | ---: |
| 8 | 36 | 0 |
| 9 | 9 | 0 |
| 10 | 1 | 0 |

The check processed 48 cores with two final primes, 66 cores with one final prime at exponent one, and one abundant terminal with a repeated largest prime. All of them were excluded by the same exact interval or divisor-subset certificates. For each deficient prefix, the increasing prime loop stops at the first base for which the limiting Euler product cannot reach abundance. This proves exhaustion for any size of the candidate integer.

Put [the checker](Erdos470OmegaTenCheck.py) alongside the three Python dependencies of the nine-factor proof. Run `python3 Erdos470OmegaTenCheck.py` to replay all 46 cases, or pass `--case INDEX` for one case. Each computation fails if it finds an unresolved branch.

The portable replay repeated all 46 cases with identical counters. A second traversal also checked all 46 cases with exact Euler bounds and half-open subset-sum intervals. In that check the first prime was fixed at 5 because the limiting product for the ten smallest primes starting at 7 is below 2. [Audited counts](Erdos470OmegaTenCounts.json)

The [independent traversal](Erdos470OmegaTenIndependent.py) uses python-flint and the nine-factor sources. In Bash, run `for shard in {0..22}; do python3 Erdos470OmegaTenIndependent.py "$shard" omega10; done` in a fresh output directory containing the sources. The 23 shards cover all 46 patterns.
