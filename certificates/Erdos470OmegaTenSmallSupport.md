# Distinct prime factors at total multiplicity ten

**An odd weird number with ten prime factors counted with multiplicity must have at least seven distinct prime factors.** Together with the coprimality result, this shows that a hypothetical odd weird number of total multiplicity ten is divisible by 3 and has between seven and ten distinct prime factors. [Coprimality restriction](Erdos470OmegaTenCoprimeThree.md)

The exclusion through multiplicity nine implies that every proper divisor of a hypothetical example is deficient. A perfect proper divisor is pseudoperfect, and an abundant proper divisor is pseudoperfect by that exclusion. A representation for either would scale to the whole number. [Exclusion through nine factors](Erdos470OmegaNine.md)

An odd number with at most two distinct prime factors is deficient because its abundancy ratio is bounded by $(3/2)(5/4)<2$. For an odd number with at most six distinct prime factors and least prime at least 5, the limiting product over $5,7,11,13,17,19$ is below 2. It therefore suffices to fix the least prime at 3 and check each ordered exponent pattern on three through six bases. On $r$ bases the patterns are the compositions of 10 into $r$ positive parts, obtained by choosing $r-1$ of the nine possible cuts.

| Distinct prime bases | Exponent patterns | Unresolved |
| ---: | ---: | ---: |
| 3 | 36 | 0 |
| 4 | 84 | 0 |
| 5 | 126 | 0 |
| 6 | 126 | 0 |

The exact checker applies the deficient-prefix rules of the exclusion through nine. At a deficient prefix $m$ with $s=\sigma(m)$ and $k$ distinct bases still to come, the next prime $p$ must satisfy $sp^k>2m(p-1)^k$. This bounds the prime loop at every node because $s<2m$ and $p/(p-1)$ decreases to 1. The final-prime and final-pair routines provide divisor-subset certificates, including the case of a repeated largest prime. Thus the enumeration covers any size of the candidate integer.

The independent traversal also checked all 372 cases. It used exact Euler factors at the least possible odd bases $p,p+2,\ldots$, FLINT primality, and half-open subset-sum interval unions, while retaining the final-prime and two-prime certificate formulas.

Put the [checker](Erdos470OmegaTenSmallSupportCheck.py) alongside the three Python dependencies of the nine-factor proof. Run `python3 Erdos470OmegaTenSmallSupportCheck.py` to check all 372 cases, or use `--case INDEX` to replay one. [Audited counts](Erdos470OmegaTenSmallSupportCounts.json)

The [independent traversal](Erdos470OmegaTenIndependent.py) uses python-flint. With the nine-factor sources alongside it, run `python3 Erdos470OmegaTenIndependent.py 0 omega10-small-support` in a fresh output directory containing the sources. It writes one receipt for each pattern.
