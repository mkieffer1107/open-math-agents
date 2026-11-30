# The nine-input bound through maximum 140

Assume $g(7)\le9$ and $g(8)\le11$. The [small-maximum proof](FiniteNineSmall.md) extends to all $M\le140$, giving $\tau(A,I)\le12$ for every nine-input instance in that range. The new interval-independent check settles each maximum from 89 through 140. [Hu's seven-input bound](https://github.com/huqingzhen8-lgtm/erdos-708-g7) · [Hernandez's eight-input claim](https://aixiv.online/abs/2611.03357)

## Candidate products

The [extended enumerator](FiniteNineSmall/enumerate_extended.cpp) uses the same upward closure, prime incidence and three-factor incompatibility as the earlier calculation. For a fixed $M$, it first keeps values whose product with $M$ fails the three-factor test. It then repeatedly deletes a value if some prime at least $13$ dividing that value occurs in fewer than three of the remaining values. Every member of a counterexample containing $M$ survives, because each such prime occurs in at least three inputs in the counterexample. The descending enumeration checks every pair and verifies upward closure. For a partial set it also checks whether the remaining compatible integers can supply the missing occurrences of each prime at least $13$. Each integer can supply at most one such distinct prime for $M\le180$, because $13\cdot17>180$, so the sum of the missing occurrences is a lower bound on the number of additional integers required.

At a fixed $M$ the desired divisibility property depends only on the target product. The code checks each product once, using the first set that produces it. The zero-, one- and two-anchor tests and cumulative-GCD extensions eliminate all but 147 of 2,623,512 distinct products. They arise from 58,379,683 candidate sets across the 52 maxima. [Per-maximum verification table](FiniteNineSmall/through140.tsv)

## Grouped prime covers

Write $D_p$ for the target exponent of prime $p$. Pick a group of primes $P$ and reserve $D_p$ distinct multiples of each $p\in P$, provided $D_p\le\lfloor M/p\rfloor$. For some primes $q\notin P$, allocate the entire demand $D_q$ in prescribed anchors across the groups. In the $p$ group, list the anchor exponents for $q$ in nonincreasing order $e_1,e_2,\ldots$, and require $\lfloor M/(p q^{e_j})\rfloor\ge j$. Nested sets of multiples give distinct sites for these anchors within that $q$ list. For different $q$ the anchors can share a site because their valuations are independent. Require the sum of the anchor list lengths in the $p$ group to be at most $D_p$. If the anchors use fewer sites, fill the group to $D_p$ with arbitrary distinct multiples of $p$.

Let $s$ be the number of sites saved when taking the union of the groups, compared with their total size $\sum_{p\in P}D_p$. For one prescribed prime $q$, let $V_q$ be the largest of the sums of its anchor exponents within any one group. Let $\mu_q$ be the second largest of the maximum $q$-anchor exponents across the groups, including zero for a group with no $q$ anchor. If a site is used by several groups, it pays at least the largest $q$ exponent assigned there. Every other exponent assigned there is at most $\mu_q$. Consequently the $q$ deficit in the union is at most $s\mu_q$. It is also at most $D_q-V_q$, since the union contains every anchor of each individual group. When $\mu_q=0$, all of $D_q$ has already been paid.

Put $F=\prod_q q^{\mu_q}$ and $R=\max_{q:\mu_q>0}\lceil(D_q-V_q)/\mu_q\rceil$, taking $R=0$ if there is no such prime. At most $\min(s,R)$ fresh multiples of $F$ repair all prescribed deficits. To guarantee their availability it suffices to check

$$
\left\lfloor M/F\right\rfloor-\sum_{p\in P}\min\left(D_p,\left\lceil M/(pF)\right\rceil\right)\ge R.
$$

The term for $p$ bounds occupied multiples of $F$ in its group because $p$ is coprime to $F$ and the sites are spaced by $pF$. After repair the cover still uses at most $\sum_{p\in P}D_p$ sites. Any prime outside the groups and the prescribed anchors can be covered by choosing its highest-valuation sites independently. All these demands have disjoint prime supports.

The [grouped-prime checker](FiniteNineSmall/grouped_primes.py) enumerates the groups and permissible anchor exponents and verifies this bound. It clears 145 of the last 147 targets. The two remaining sets are both at $M=114$, with common inputs $\{68,76,85,95,100,102,112,114\}$ and ninth input either $34$ or $38$. The [arbitrary-divisor anchors](FiniteNineSmall/anchors.cpp) cover both. No residue scan is needed in this extension.

The replay inspects each maximum independently and checks its counts against the recorded table. It uses Python 3.8 or later and a C++17 compiler with unsigned 128-bit integers, such as GCC or Clang.

```sh
python3 FiniteNineSmall/replay_extended.py --workers 8
```
