# The small-maximum nine-input calculation

Let $A$ be a nine-element set of distinct integers at least two, let $M=\max A$, and let $I$ have $M$ consecutive integers. Using the small-order upper bounds through $g(8)\le11$, we prove $\tau(A,I)\le12$ for every $M\le88$. The nine-input result for large maxima uses only the bounds through seven. [Large-maximum proof](FiniteNineRange.md) · [Hernandez's eight-input claim](https://aixiv.online/abs/2611.03357)

## Counterexample restrictions

Intervals containing zero have a one-site cover and negative intervals reflect to positive intervals. For $M\le12$, the entire interval fits the budget, because the target product divides $M!$ and $M!$ divides the product of any $M$ consecutive positive integers.

For a remaining maximum $M$, fix an interval with a counterexample and choose a counterexample set maximizing the sum of its inputs. That set is upward closed under multiples at most $M$. If one of its inputs had a proper multiple at most $M$ outside the set, replacing the input by that multiple would preserve the maximum, enlarge the sum and multiply the target. Its inputs also all exceed $\lfloor M/12\rfloor$, since an input at most this cutoff can be appended in a fresh site to an eleven-site cover of the other eight inputs.

Every prime $p\ge13$ that occurs must divide at least three distinct inputs. For a prime appearing once, cover the others in eleven sites. The cumulative GCD of their product with the omitted input is at most $\lfloor M/p\rfloor\le\lfloor M/12\rfloor$, so the cumulative-GCD extension adds it in one site. For a prime appearing twice, cover the other seven in nine sites. Choose distinct multiples of the two required $p$-powers in the interval, with the multiple of the larger power also covering its full input. There are at least two multiples of the smaller power because the original inputs are distinct. The second cofactor takes one fresh site as it is at most $M/p$. If the first chosen multiple overlaps the cover, pay its cofactor in the saved slot. This completes the cover in twelve sites.

Finally any pair of input values $a,b$ must fail the three-factor test. If $ab$ factors into three integers bounded by $\lfloor M/10\rfloor,\lfloor M/11\rfloor,\lfloor M/12\rfloor$, append them successively in fresh sites after covering the other seven in at most nine sites. These restrictions are all checked in the [descending enumeration](FiniteNineSmall/enumerate.cpp).

## Bounds independent of the interval shift

For a prime $p$ let $D_p$ be the exponent in the target. Given anchor sites with at least $c_j$ guaranteed multiples of $p^j$ among them, adjoining $s_p$ unselected sites of largest $p$-adic valuation yields at least

$$
\sum_{p^j\le M}\max\{c_j,\min(c_j+s_p,\lfloor M/p^j\rfloor)\}
$$

units of valuation at $p$. This follows by counting how many selected sites reach each valuation layer $j$. If all primes can be paid and the total number of anchors plus $\sum_p s_p$ fits twelve, the union is a cover. Primes use independent budgets, so their supplemental sites can overlap.

The enumerator uses zero, one or two input anchors, then tests cumulative-GCD extensions. An input whose GCD with the product of all other inputs is at most $\lfloor M/12\rfloor$ can be added to an eight-input cover. For an ordered pair $a,b$ of inputs, it tests adding the pair to a seven-input cover. One step has one slot and the other has two. If a multiple of the input is already selected, the two-slot step pays the cumulative GCD with two fresh factors. A final factor search attempts to express the whole target as a product of at most twelve successive divisors whose cumulative GCD at position $j$ is at most $\lfloor M/j\rfloor$.

The arbitrary [divisor-anchor check](FiniteNineSmall/anchors.cpp) allows any divisor of the target at most $M$. Two anchors can be chosen at distinct sites when the smaller anchor is at most $M/2$. Otherwise the check handles both distinct sites and the case where they coincide at a multiple of their least common multiple. Three anchors can be chosen distinct when the second is at most $M/2$ and the third at most $M/3$. These cases use the same valuation-layer inequality.

| Maxima | Candidate sets after pruning | Reached factor search | Reached arbitrary anchors |
| --- | ---: | ---: | ---: |
| 13–24 | 1,223 | 4 | 4 |
| 25–40 | 32,120 | 1 | 1 |
| 41–56 | 277,340 | 43 | 29 |
| 57–72 | 870,254 | 57 | 0 |
| 73–88 | 2,667,880 | 1,538 | 44 |

The arbitrary-anchor bound covers 63 of those 78 sets, leaving fifteen at maxima $44,78,85,88$.

## Grouped prime multiples for maxima of 85 and 88

Eleven of the fifteen remaining sets have $85\le M\le88$ and target support contained in $\{2,3,5,7,11,13,17\}$, with $D_2\le11$, $D_3\le2$, and $D_7\le1$. They split into two patterns checked directly by the replay driver.

- When $D_{11}=D_{13}=D_{17}=3$ and $D_5\le3$, choose three distinct sites divisible by each of $11,13,17$. In the $11$ group prescribe a multiple of each of $77,55,33$. In the $13$ group prescribe a multiple of each of $65,39$. In the $17$ group prescribe a multiple of $85$. Within each group fill to three distinct sites, using fewer than three prescribed sites if some coincide. The union pays the large primes and covers $7$. Each repeat of a prescribed $3$ or $5$ site across groups can lose one unit of the corresponding exponent, while freeing one site from the total budget of nine. The deficit of either prime is at most the number of saved sites, and at most two. Adjoin at most two fresh multiples of $15$ to pay both deficits. There are at least five multiples of $15$ in the interval and at most one in each group, because $15\cdot11$, $15\cdot13$ and $15\cdot17$ exceed $M$. This keeps the union within nine sites.
- When $D_{17}=0$, $D_{11}\in\{5,6\}$, $D_{11}+D_{13}=9$ and $D_5\le2$, prescribe a multiple of $77$, a multiple of $55$ and two distinct multiples of $33$ in the $11$ group. Prescribe a multiple of $65$ in the $13$ group. Fill each group to its required number of distinct sites. The union pays $7$ and both units of $3$. If the two prescribed multiples of $5$ coincide, the overlap saves one of the nine sites and a fresh multiple of $5$ pays the possibly missing unit. There are at least seventeen multiples of $5$ in the interval, so this is possible.

In each case, choosing a multiple of $64$ and a different multiple of $32$ adds at most two sites and pays eleven units of valuation at $2$. Thus eleven sites suffice for all these sets.

## Exact residue replay

The last four sets have maxima $44$ and $78$. For each put $L=\prod_{p\mid\prod A}p^{\min(D_p,\lfloor\log_p M\rfloor)}$. A site is credited only with its valuation truncated at the corresponding exponent of $L$. These truncated valuations are periodic modulo $L$, and any product-cover they certify is a genuine product-cover. To check a window starting at a residue $x$, calculate its capped valuation at every offset. The [residue checker](FiniteNineSmall/residues.cpp) chooses a subset of at most twelve offsets and validates that the exponents paid by the subset meet every demand. The code tries greedy choices first, then branches on a deficient prime and potential sites paying that prime. The proof of coverage uses the verified subsets directly.

If the leftmost chosen offset is $d$, a cover for the window at $x$ remains a cover for every window starting at $x,x+1,\ldots,x+d$. The checker advances to the next residue after this covered block. A full period of start residues suffices even for windows of arbitrarily large positive integers. The four periods contain a total of $27581400$ residue classes, all covered.

The [replay driver](FiniteNineSmall/replay.py) builds the three standard C++17 programs, derives the residual targets, and checks independently assigned residue blocks. It takes a worker count and optional block size to parallelize the necessary residue checks.

```sh
python3 FiniteNineSmall/replay.py --workers 6
```
