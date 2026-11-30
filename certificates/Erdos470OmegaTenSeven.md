# Eight distinct prime factors at total multiplicity ten

**An odd weird number with ten prime factors counted with multiplicity must have at least eight distinct prime factors.** The separate small-support proof excludes at most six distinct bases. The verification here covers exactly seven bases. The coprimality exclusion forces the first prime to be 3, and the exclusion through multiplicity nine forces every proper divisor to be deficient. There are $\binom96=84$ ordered positive exponent patterns. The eight-, nine- and ten-base cases divisible by 3 remain open. [Small-support exclusion](Erdos470OmegaTenSmallSupport.md) · [Exclusion through nine factors](Erdos470OmegaNine.md) · [Coprimality restriction at ten](Erdos470OmegaTenCoprimeThree.md)

## Subset-sum bands for adjoining prime powers

Write $s=\sigma(m)$, $D=2m-s$, and $T=s-m$. For a deficient proper prefix with $r$ distinct prime bases still to come, every abundant completion requires its next prime $p$ to satisfy $pD<2rm$. Indeed, the divisor-sum ratio from any remaining prime power is below $p/(p-1)$, and Bernoulli's inequality gives

$$
\frac{s}{m}>2\left(1-\frac1p\right)^r\geq 2-\frac{2r}{p}.
$$

Suppose the proper-divisor sums of $m$ contain $[B,T-B]$ and have successive gaps at most two below $B$. The same gaps above $T-B$ follow by complementation. When $p$ is fresh, the proper divisors of $mp^a$ are the proper divisors of $m$, the $p$-multiples of the proper divisors of $mp^{a-1}$, and the unused divisor $m$. The band propagates to $mp^a$ by induction on $a$ when $2p+2B\leq T+1$ and $m+2B\leq(p+1)T+1$. The first inequality joins intervals $[p y+B,p y+T-B]$ along attainable sums $y$ of $mp^{a-1}$. The second joins the resulting band to its translate by $m$. The original small sums remain available. [Prime-power band proof](Erdos470TrailingSquare.md)

For $B=3$ and $D=6$, a translated chain instead applies whenever $11\leq p\leq T-5$. The first intervals use $y=0,1$, their translates by $m$, and then the row indices from $3$ through $T(mp^{a-1})-3$. They overlap and reach beyond the midpoint. Complementation completes the band. [Exceptional-prefix translated chain](Erdos470NinePrimeBand.md)

## Three exact initial bands

The verifier constructs the exact subset sums at the three starting cores. They have the following data. Each starting band has gaps at most two at its lower end and contains all positive sums below $B$ that are congruent to 6 modulo 12.

| Seed $m$ | $D$ | $T$ | $B$ |
| ---: | ---: | ---: | ---: |
| 315 | 6 | 309 | 3 |
| 1155 | 6 | 1149 | 3 |
| 2475 | 114 | 2361 | 23 |

All three seeds are odd multiples of 3 with divisor sum divisible by 12. Hence the deficiency at every subsequent proper prefix is 6 modulo 12, and the final excess has the same residue. Ordinary propagation applies at each prefix with $D\geq18$ and $r\leq3$, since $2p<2m/3$. It also applies when $D=6$ and $r=1$. The initial ratios $T/m$ in the table are all at least $2361/2475$. This lower bound persists as fresh prime powers are adjoined, and $m\geq315$, $B\leq23$ give both overlap inequalities throughout those steps. When $D=6$, $r=2$, and $B=3$, one has $p<2m/3<T-5$, and the translated chain applies.

* **The seed 315.** If the first prime powers are $3^2,5,7$ and the fourth prime is at most 304, it lies from 107 through 304 by deficiency of the proper prefix. This is within the translated chain's range. The new deficiency for exponent one is $6p-624\geq18$. Each further power replaces the deficiency by $pD-624$, which preserves the bound 18 before the fifth prime. After the fifth prime there are at most two distinct bases left, so the ordinary steps and the translated chain cover all remaining possibilities.
* **The seed 1155.** If the first four prime powers are $3,5,7,11$, there are three distinct bases left. A fifth prime greater than 1144 requires the three remaining bases to be at least 1151, 1153 and 1163. The exact limiting product at those bases leaves the number deficient. The fifth prime is therefore in the translated chain's range, and at most two distinct bases remain after it.
* **The seed 2475.** Suppose the first prime powers are $3^2,5^2,11$ and the fourth and fifth exponents are one. The fourth prime is from 43 through 173 because its proper prefix remains deficient and $pD<8m$. It satisfies the ordinary inequalities directly at the seed. The new deficiency is $114p-4836\geq66$, so the fifth prime also propagates the band. A five-prime deficiency of 6 would force $(114p-4836)q=4836(p+1)+6$. The exact finite check finds no prime pair satisfying the equation in the stated range. The last two prime powers therefore use the ordinary inequalities.

At a remaining large five-prime core the checker can construct a band directly. It checks the lower gaps and every compatible small excess as above. With $u=\lfloor(4m-1)/D\rfloor$, it checks $2u+2B\leq T+1$, $m+2B\leq4T+1$, and $3(T+1-2B)\geq2m$. The first two inequalities propagate through the sixth prime power. The third gives the required $2q+2B$ bound for the last base because the new deficiency is at least 6 and $T/m$ is nondecreasing. The shift inequality persists by the same ratio comparison. When this band certificate fails, the checker applies the ordinary exact prime search.

At every successful propagation the final positive excess either lies in the band or belongs to the verified small sums. Its complement among the proper divisors sums to the whole number. This proves pseudoperfectness in all the band cases. The construction uses the overlapping-translates method verified in Lean by @Pious1020. [Source and earlier analysis](https://github.com/Pious1020/open-math-agents/tree/erdos470-notes/notes/erdos470)

## Reproduction

The portable verifier and an independent traversal each completed all 84 patterns with zero unresolved candidates. The portable run used the three seed arguments for 3,226 prefixes and the final-pair band test for another 375. The independent traversal used exact Euler factors at the least possible odd bases, FLINT primality and half-open subset-sum intervals. The other prime ranges use the same deficient-prefix, last-prime, and two-prime rules as the exclusion through multiplicity nine. [Audited counts](Erdos470OmegaTenSevenCounts.json)

Put the [checker](Erdos470OmegaTenSevenCheck.py) alongside the three Python dependencies of the nine-factor proof. Run `python3 Erdos470OmegaTenSevenCheck.py` to replay all patterns, or pass `--case INDEX` for one pattern.

To reproduce the independent check, install python-flint and keep the [traversal](Erdos470OmegaTenIndependent.py), the [case profiler](Erdos470OmegaTenSevenProfile.py) and the nine-factor sources together. Run the following in Bash in a fresh output directory containing the sources. The profile orders the 84 cases by estimated work. Each case writes its exponent pattern, counters and unresolved list.

```bash
set -e
python3 Erdos470OmegaTenSevenProfile.py --bands
for shard in {0..23}; do
    python3 Erdos470OmegaTenIndependent.py "$shard" omega10-seven
done
```
