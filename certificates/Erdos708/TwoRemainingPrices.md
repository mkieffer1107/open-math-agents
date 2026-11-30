# A coefficient-two comparison from pairs of rough prices

Let $P=M^{o(1)}$, and give every prime a nondecreasing valuation profile $f_p$ starting at zero and taking values in $[0,1]$. Write $S(v)=\sum_p f_p(v_p(v))$. Suppose the following condition holds on each pair of distinct bases $P<p<q$:

$$ p^i q^j\le M\quad\Longrightarrow\quad f_p(i)+f_q(j)\le1\qquad(i,j\ge1). $$

Then uniformly over shifted intervals $I$ of length $M$,

$$ \sum_{a\le M}(S(a)-2)_+\le\sum_{b\in I}(S(b)-1)_++o(M). $$

This includes every profile with rough contributions bounded by one half, with arbitrary profiles on the small primes. It also allows larger rough contributions whenever their possible partners have sufficiently small prices. This is a restriction on a dual profile. The general prize problem requires the bound for all dual prices.

## Two remaining prime factors

Truncate all increments at powers above $M$. At reciprocal mass at least $36/25$, the initial mean of $\min(S,2)$ exceeds one by the second-moment argument in the [heavy-price comparison](HeavyPricesAllLengths.md). Every target interval has at least the initial number of multiples of each prime power, so the asserted inequality follows in this case.

At bounded reciprocal mass, compare the initial levels $S>2+t$ and the target levels $S>1+t$. For each initial site above its level, order its active prime bases increasingly. Record the exact prime powers up to and including the first crossing of $1+t$. Write $Q$ for the last base recorded, $D$ for the product of those powers and $X=M/D$.

If $Q>P$, the prefix before $Q$ has score at most $1+t$. The crossing contribution has value at most one. With just one more active base $q$, the two contributions would sum to at most one, since their actual powers divide the initial site and have product at most $M$. With no further active base the crossing contribution alone is at most one. Thus there are at least two distinct active prime bases above $Q$. The source and shifted counts of these labels satisfy exactly the two-remaining-prime comparison used in the [unrestricted coefficient-three proof](ThreeSitesAllLengths.md#sifted-quotients-with-two-remaining-primes).

If $Q\le P$, fix any large constant $U$. For $X<Q^U$, every prime factor of the source is at most $P^U$: those in $D$ are at most $P$, and the entire remaining factor is less than $P^U$. These sources have density tending to zero, uniformly in $t$. Indeed, the average logarithm of the part supported on primes at most $P^U$ is $O(1+U\log P)=o(\log M)$, whereas every such smooth source above $\sqrt M$ contributes at least $(\log M)/2$. For $X\ge Q^U$ the upper and lower sieve functions are arbitrarily close to one when $U$ is large. Comparison in these labels does not require any remaining prime factors. Fixed bounded $Q$ are covered by finite inclusion-exclusion, as in the unrestricted proof.

The shifted labels are disjoint at each threshold. The large-$Q$ two-prime comparison includes the small-exponent and close-prime boundary estimates from the same proof. Finally integrate the threshold comparisons and truncate the initial tail using the bounded second moment. This proves the assertion.

More generally, fix $C\in[2,3]$ and allow the two rough contributions above to sum to at most $C-1$. In the same argument the initial threshold is $S>C+t$; zero or one subsequent active base still cannot reach it. The high-mass reduction for threshold two is sufficient for any $C\ge2$. This proves the corresponding comparison with $(S-C)_+$ on the left.
