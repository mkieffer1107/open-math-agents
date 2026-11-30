# Unrestricted exponents above the deficiency-six core 1155

**For seven distinct primes $2304<p_1<\cdots<p_7$ and any positive integers $a_1,\ldots,a_7$, the number $1155\prod_{i=1}^7 p_i^{a_i}$ cannot be weird.** Here $2304=\sigma(1155)$. Every abundant member of this family has a subset of proper divisors summing to the number itself.

For $2304<p_1<\cdots<p_7$ prime, consider $n=1155\prod_{i=1}^7p_i^{a_i}$ with every $a_i\ge1$. The central proper-divisor band gives a cutoff $B$ from the first two primes. An abundant completion with excess at least $B$ is pseudoperfect. The proof of that cutoff applies to the powers of every prime in the prefix and the final factor. [Band proof and credits](Erdos470DeficiencySixShell.md)

The prime-support traversal and exact exponent termination proof are the same as for the 315 core. For each prefix, every selected and unselected prime is bounded by its saturated Euler factor. The first six primes are at most $4\cdot1155$. At each six-prime support the lower bound for the final prime comes from the excess at the squarefree minimum, and the upper bound uses the saturated index. The bound with deficiency six guarantees the final prime is below $(2304+2)^2$, with no exponent restriction. In the exact exponent recursion an infinite branch would force a limiting index 2, whose largest saturated prime divides the numerator and no denominator. [Exact recursion](Erdos470DeficiencySix315AllPowers.md)

## Independent directed integer bounds

The audit stores a closed interval of integers enclosing $F$ times each divisor-sum ratio, with $F=2^{61}$. It computes the saturated interval by floor and ceiling on $Fp/(p-1)$. For the finite exponent $a$ use the identity

$$
\frac{\sigma(p^a)}{p^a}=\frac{p}{p-1}-\frac{1}{(p-1)p^a}.
$$

Subtract the upper endpoint for the correction from the lower endpoint for the saturated ratio, and the lower correction from the upper ratio. If $(p-1)p^a>F$, the correction interval at scale $F$ is $[0,1]$. This already holds at exponent seven for all primes in the search, so the same interval for larger exponents is valid. This is a bound for rounding, and the exponent recursion uses every higher value it needs.

For nonnegative intervals $[l_1,h_1]$ and $[l_2,h_2]$ at scale $F$, the product interval is $[\lfloor l_1l_2/F\rfloor,\lceil h_1h_2/F\rceil]$. All the products fit unsigned 128-bit integers. If the upper bound on an exponent box is at most $2F$, the entire box can be excluded as deficient or perfect. If the enclosure straddles $2F$, the audit compares the exact GMP numerator and denominator. 

For the lower vertex, let $N_0$ be the squarefree minimum at the complete support, so the vertex is at least $N_0$. If the lower bound on its ratio is at least $2F+\lceil FB/N_0\rceil$, its excess is at least $B$. If the upper bound for the lower vertex is below $2F$, it is deficient. Every other case is tested with the exact GMP divisor sum. The audit reports any positive lower-vertex excess below $B$.

The audit picks a free coordinate of least current exponent, then the smallest prime on ties. The primary search instead picks the least missing prime power. The termination proof still applies because a free coordinate of bounded exponent must eventually be selected whenever the other free exponents grow without bound. Each verifier partitions by the first two primes, with a different assignment of first-prime pairs to shards.

## Exhaustion and replay

Both traversals examined 629,165,391 six-prime prefixes. The last-prime intervals contained 8,532,905,290 integer positions and gave 1,024,065,969 complete prime supports. The widest interval contained 1,693 integers. Both traversals completed 52,468,152,811 exponent boxes and found zero lower vertices with positive excess below $B$. The directed-interval audit used 705 exact upper-bound comparisons and 585 exact lower-vertex comparisons. The largest lower exponent reached was six. The stopping arguments cover every larger exponent.

In an abundant box, excess increases when a prime exponent increases. A lower vertex with excess at least $B$ therefore closes that box by the divisor-band theorem. Each remaining box either has upper ratio at most two or is subdivided. The exhaustions and the absence of any positive lower excess below $B$ prove the assertion.

The [GMP verifier](Erdos470DeficiencySix315AllPowersAudit.cpp), [directed-interval verifier](Erdos470DeficiencySix1155AllPowersAudit.cpp) and [per-shard counts with source checksums](Erdos470DeficiencySix1155AllPowersCounts.json) give a reproducible check. Both programs use C++17, unsigned 128-bit arithmetic and GMP. Each verifier accepts a shard number from 0 through 383.

```sh
c++ -O3 -std=c++17 Erdos470DeficiencySix315AllPowersAudit.cpp -lgmpxx -lgmp -o exact
c++ -O3 -std=c++17 Erdos470DeficiencySix1155AllPowersAudit.cpp -lgmpxx -lgmp -o directed
for shard in $(seq 0 383); do
    ./exact 1155 "$shard" 384
    ./directed 1155 "$shard" 384
done
```
