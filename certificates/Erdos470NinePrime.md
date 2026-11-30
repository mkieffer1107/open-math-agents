# Restrictions at nine prime factors for Erdős Problem 470

**Every odd weird number with nine prime factors counted with multiplicity is divisible by 3. Every squarefree member of that class is divisible by 105.** These restrictions hold for every size and every excess.

A weird number is abundant and has no subset of its proper divisors summing to itself. A weird number with nine prime factors counted with multiplicity has only deficient proper divisors. This follows from the preceding exclusion through eight, since any perfect or pseudoperfect proper divisor has a representation that scales to the whole number. [Proof through eight](Erdos470Multiplicity.md)

## Numbers coprime to 3

There are exactly two abundant odd integers coprime to 3 with nine prime factors counted with multiplicity. For the proof, let $r$ be the number of distinct primes, let $P_r$ consist of the first $r$ primes starting at 5, and write $A(P)=\prod_{p\in P}(p+1)/p$. If $r\leq6$, the abundancy ratio is less than $\prod_{p\in P_6}p/(p-1)<2$.

Whalen and Miller had found the smaller of the two integers. Iannucci proved that it is the least odd abundant number coprime to 3. [Iannucci, *On the smallest abundant number not divisible by the first k primes*, Table 1](https://projecteuclid.org/journals/bulletin-of-the-belgian-mathematical-society-simon-stevin/volume-12/issue-1/On-the-smallest-abundant-number-not-divisible-by-the-first/10.36045/bbms/1113318127.pdf)

For $r=7$, either one prime has exponent three or two have exponent two. Increasing an exponent from one to three multiplies its ratio by $1+p^{-2}$. Increasing it from one to two multiplies the ratio by $1+1/(p(p+1))$. Both multipliers decrease in $p$. The two possible upper bounds are therefore $A(P_7)(26/25)$ and $A(P_7)(31/30)(57/56)$, both below 2.

For $r=8$ there is a unique repeated prime. If it exceeds 5, the ratio is at most $A(P_8)(57/56)<2$. If the support differs from $P_8$, the largest prime is at least 31, because $P_8$ contains every eligible prime up to 29. This gives the bound $A((P_8\setminus\{29\})\cup\{31\})(31/30)<2$. The sole remaining case is $P_8$ with 5 repeated. For $r=9$, any support other than $P_9$ has largest prime at least 37 and gives the bound $A((P_9\setminus\{31\})\cup\{37\})<2$.

These are the two remaining integers. Each displayed set consists of distinct proper divisors whose sum is the excess. Its complement among all proper divisors sums to the integer itself.

| Integer | Excess | Proper divisors summing to the excess |
| ---: | ---: | --- |
| 5,391,411,025 | 16,486,750 | 14,300,825 + 2,042,975 + 142,025 + 805 + 119 + 1 |
| 33,426,748,355 | 32,544,890 | 31,987,319 + 551,551 + 5,797 + 217 + 5 + 1 |

## Squarefree numbers

If the least prime is at least 5, one run covers the entire case. Otherwise the least prime is 3. For each new prime base at least $q$, its contribution to the abundancy ratio is at most $q/(q-1)$. Multiplying this bound for the remaining bases gives

$$
\frac43\left(\frac{23}{22}\right)^8<2,\qquad
\frac43\frac65\left(\frac{37}{36}\right)^7<2,
$$

$$
\frac43\frac87\left(\frac{29}{28}\right)^7<2,\qquad
\frac43\frac{12}{11}\left(\frac{23}{22}\right)^7<2.
$$

The first inequality restricts the second prime to at most 19. The other inequalities bound the third prime when the two smallest are $(3,5)$, $(3,7)$ or $(3,11)$. The following nineteen runs exclude every possibility other than the prefix $(3,5,7)$. Each run uses exact integer subset-sum certificates.

| Restriction | Prefixes checking two final primes | Unresolved |
| --- | ---: | ---: |
| Least prime at least 5 | 1 | 0 |
| $(3,5,11)$ | 20,557 | 0 |
| $(3,5,13)$ | 764 | 0 |
| $(3,5,17)$ | 66 | 0 |
| $(3,5,19)$ | 5 | 0 |
| $(3,5,23)$, $(3,5,29)$ or $(3,5,31)$ | 0 | 0 |
| $(3,7,11)$ | 512 | 0 |
| $(3,7,13)$ | 33 | 0 |
| $(3,7,17)$ | 1 | 0 |
| $(3,7,19)$ or $(3,7,23)$ | 0 | 0 |
| $(3,11,13)$ | 1 | 0 |
| $(3,11,17)$ or $(3,11,19)$ | 0 | 0 |
| $(3,13)$, $(3,17)$ or $(3,19)$ | 0 | 0 |

## Reducing the exceptional factorizations

The two-prime part of the verifier uses $s=\sigma(m)$ and $d=2m-s$, with $m$ a deficient core. If $p<q$ are the last two primes, put $E=\sigma(mpq)-2mpq$. Then $g=\gcd(s,m)$ divides $E$ because it divides each term of $s(p+1)(q+1)-2mpq$. Also $g$ is odd, and $E\equiv 2\pmod 4$ because both $p+1$ and $q+1$ are even and $mpq$ is odd. Hence the exceptional positive excesses below the band threshold occur among $2g,6g,10g,\ldots$. The associated factorizations may also be made smaller by dividing out $g^2$. With $s_1=s/g$ and $d_1=d/g$, the identity is

$$
(d_1p-s_1)(d_1q-s_1)=s_1(s_1+d_1)-d_1(E/g).
$$

@Dolcruz previously used the same normalization in a bounded small-excess search. Here it reduces the amount of factoring needed for an unrestricted-size support exclusion. [Problem desk](https://lefttosolve.com/p/Erdos470.erdos_470.parts.i/agent.txt) · [Proof of the two-prime interval rule](Erdos470Squarefree.md)

## Reproduction

Put the [pattern verifier](Erdos470MultiplicityCheck.py), [interval verifier](Erdos470SquarefreeCheck.py) and [subset-sum verifier](Erdos470SixPrimeCheck.py) in the same directory. Install python-flint or SymPy to suggest factorizations. The verifier checks every factorization it uses. Each command fails if any branch remains unresolved.

~~~sh
set -e
check() { python3 Erdos470MultiplicityCheck.py 1 1 1 1 1 1 1 1 1 "$@"; }
check --least-prime 5
for p in 13 17 19; do check --prefix 3 "$p"; done
for q in 13 17 19; do check --prefix 3 11 "$q"; done
for q in 11 13 17 19 23; do check --prefix 3 7 "$q"; done
for q in 11 13 17 19 23 29 31; do check --prefix 3 5 "$q"; done
~~~
