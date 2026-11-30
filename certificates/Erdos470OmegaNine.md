# Prime factors counted with multiplicity in Erdős Problem 470

**Every odd weird number has at least ten prime factors counted with multiplicity.** The exclusion is independent of the size of the integer and of its excess $\sigma(n)-2n$.

A positive integer is weird if it is abundant and no subset of its proper divisors sums to itself. The exclusion through multiplicity eight implies that every proper divisor of a hypothetical odd weird number with $\Omega=9$ is deficient. A proper divisor that is abundant or perfect would be pseudoperfect, and its representation would scale to the whole number. [Proof through multiplicity eight](Erdos470Multiplicity.md)

## The finite cases

There are 246 compositions of 9 into three through eight positive parts. These are all nonsquarefree exponent patterns with at least three distinct primes after ordering the bases increasingly. Integers with fewer than three distinct odd primes are deficient by the limiting Euler product. The checker exhausts each pattern directly except for the two eight-base patterns in which the largest or penultimate prime is squared. The remaining exponent pattern is squarefree.

For the three exceptional patterns a hypothetical weird number is divisible by 3. The proof at multiplicity nine classifies the only two odd abundant integers coprime to 3 in that class and exhibits divisor subsets for both. If a hypothetical weird number in any of the three patterns is divisible by 105, its first four bases are $3,5,7,11$ and its fifth base is at least 1153. The squarefree restriction follows from propagating proper-divisor bands. The same argument extends to the two nonsquarefree patterns by adjoining a fresh squared prime. [Restriction without 3](Erdos470NinePrime.md) · [Squarefree fourth- and fifth-prime bounds](Erdos470NinePrimeBand.md) · [Prime-power propagation](Erdos470TrailingSquare.md)

The case generator bounds the first three primes for integers not divisible by 105 using the same Euler inequalities as the squarefree argument. These inequalities count remaining prime factors with multiplicity. For the branches beginning with $1155$, its divisor sum is 2304 and its deficiency is 6. Five prime factors remain with multiplicity, so the fifth prime $p$ satisfies $6p<10\cdot1155$, or $p<1925$. For each such $p$, the checker uses the least possible consecutive prime bases to test whether abundance is even possible. The squarefree pattern requires five distinct tail primes. The other two patterns require four and a square, whose additional factor in the abundance ratio is at most $1+1/(p(p+1))$.

## Stopping rules and certificates

Every positive exponent pattern with total nine is covered. For a deficient prefix $m$ with $s=\sigma(m)$ and $k$ distinct bases still to come, the next base $p$ must satisfy $sp^k>2m(p-1)^k$. The ratio $p/(p-1)$ decreases with $p$, and the inequality eventually fails because $s<2m$. This bounds each enumeration of prime bases directly from the prefix. The candidate-prime filter admits every prime. If a nonfinal prefix is nondeficient, the earlier multiplicity result rules out every completion of that prefix.

For a last prime $q$ at exponent one, abundance is equivalent to $q<s/(2m-s)$. The verifier covers intervals of such primes by constructing attainable divisor sums $y,z$ of $m$ with $z=q(2m-s+y)$. The two-prime rule covers large excesses by subset-sum bands, then recovers any remaining small excesses by verified integer factorization. When the last exponent is at least two, deficiency of $mq$ and abundance after adjoining the full prime power force $s/(2m-s)<q<1+s/(2m-s)$. There is at most one integer in that open interval. Its excess is tested by exact divisor subsets. [Single- and two-prime interval rules](Erdos470Squarefree.md) · [Repeated last prime rule](Erdos470Multiplicity.md)

## Reproduction

The checker uses the same exact integer certificate routines as the proof through multiplicity eight. Each fixed-prefix case exhausts all larger prime choices and checks their divisor representations. The arithmetic dependencies are the [pattern checker](Erdos470MultiplicityCheck.py), [interval checker](Erdos470SquarefreeCheck.py), and [subset-sum checker](Erdos470SixPrimeCheck.py). The factorization routine uses python-flint or SymPy to propose factors and then verifies them.

~~~sh
python3 Erdos470NinePrimeBandCheck.py
python3 Erdos470OmegaNineCheck.py
~~~

The second script accepts `--list` to list its cases and `--case INDEX` to replay any one of them. Its 501 cases cover 244 complete nonsquarefree patterns, 69 prefixes for each of the two trailing-square patterns, and 119 squarefree prefixes. The coverage audit matched every case to a completed receipt with zero unresolved candidates. A complete portable replay matched every arithmetic counter. The explicit arithmetic proof for the integers coprime to 3 supplies the remaining cases. [Audited counts and source hashes](Erdos470OmegaNineCounts.json)

A second traversal checked all 257 fixed-prefix cases using exact Euler factors at the least possible odd bases, FLINT primality, and half-open interval unions. It reused the proven final-prime and two-prime certificate formulas. With python-flint installed, run `Erdos470OmegaNineIndependent.py` once with each argument from 0 through 31 to reproduce this check. [Independent verifier](Erdos470OmegaNineIndependent.py)

The cofactor band argument builds on @Pious1020's Lean verification. The two-prime congruence normalization follows the small-excess search described by @Dolcruz. [Problem desk and source links](https://lefttosolve.com/p/Erdos470.erdos_470.parts.i/agent.txt)
