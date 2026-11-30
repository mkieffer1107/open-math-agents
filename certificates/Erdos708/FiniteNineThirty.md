# The twelve-site bound for maxima of 30,000

Assume $g(1),\ldots,g(7)\le1,2,4,5,6,8,9$. Then every nine-input instance with $M\ge30000$ has a cover of size at most twelve. The explicit example with $M=84281$ shows that twelve is needed in this range. [Earlier nine-input proof and example](FiniteNine.md)

For $30000\le M<36000$, the [supported-shape verifier](FiniteNine/verify_supported_shape.cpp) checks 3,846,209 candidate pairs. Its partner counts leave 806 cases, all eliminated by the deletions in the [sparse cutoff argument](FiniteNineSparse.md#partner-support-around-the-maximum). As before, a hypothetical counterexample has nine inputs $c_i p_iq_i$ with $1\le c_i\le9$, each large prime in $(\sqrt{M/10},M/12]$ and in at least three distinct inputs. Beyond this range use the [36,000 cutoff](FiniteNineRange.md).

## Leaving a prime from the first pair

Recall the first-batch construction that pays a specified cofactor $c_i$ in an initial batch on $(p_i,q_i)$. When $c_i\ge4$, both endpoints are at most $\sqrt{10M}/c_i<\sqrt M$. Across 68,439 connected graphs, the [marked-first-pair checker](FiniteNine/verify_marked_first_pair.py) verifies that any such ordered pair can start its component's sequence while leaving one occurrence of at least one endpoint unpaid. For components of $e=3,4,5,6,7,9$ edges the respective batch totals are $2,3,3,4,4,6$. An $e=2$ component is just two loops on one vertex and one square pair suffices while leaving a copy of that vertex's prime unpaid.

Use the ordinary targets $\lceil2e/3\rceil$ in all other components. Compared with the ordinary target, the marked component uses one less pair only for $e=2,5,7$. In each of these cases $\lceil2e/3\rceil-1+\lceil2(9-e)/3\rceil=6$. Thus in every case we can stop once the total batch size is six, preserving the unpaid endpoint from the first pair. Its prime is at most $\sqrt{10M}/c_i$. The smallest of the six residual squared prime ratios is then at most $10/c_i^2$. Replace the smallest of the six order-statistic bounds by the minimum of that bound and $10/c_i^2$. The other five bounds still apply. For a first cofactor less than four, the ordinary first-batch proof gives the same six bounds without marking an endpoint.

At $M_0=30000$, the [marked profile verifier](FiniteNine/verify_marked_cofactors.py) checks all $24310$ cofactor multisets, trying each first cofactor and the corresponding six exact capacities. The only exceptions have all cofactors either one or seven, with respectively four, five, six or nine copies of seven.

## Two cofactor-seven inputs in the first two sites

In each exceptional case, use two input moduli with cofactor seven as the first two slots. Their unordered prime pairs must be different, so their cumulative GCD is at most seven times the largest endpoint, and hence at most $\sqrt{10M}\le M/12$. The cumulative-GCD extension pays both whole inputs in at most two slots, recording both large-prime pairs and two factors of seven.

A pair $(p,q)$ from any cofactor-seven input has at least seven distinct multiples of $pq$ available. The same holds for each pair dominated by it in the coordinatewise order. A batch of size $\ell$ on any pair also works whenever its guaranteed capacity is at least the sum of $\ell$ and the number of earlier slots. That guarantees $\ell$ fresh sites regardless of the earlier uses of the two primes. This is an additional option alongside the usual collision repairs.

For four and five cofactor-seven inputs, the [two-anchor checker](FiniteNine/verify_two_seven_anchors.py) verifies six paired slots starting on two different cofactor-seven inputs. It records the cofactor on each input edge. Distinct inputs give at most one edge of each cofactor on a fixed unordered pair. Any edge of cofactor seven has both endpoints small. At each vertex the degree minus its number of loops is the number of inputs that contain its prime, so it is at least three. These tests suffice to enumerate the ordered graphs. The checker applies the two-slot initial step and the usual or fresh-multiple rules thereafter. It verifies that at least two or three of the six remaining occurrences, respectively, lie at primes at most $\sqrt M$. Every such prime $w$ can carry one remaining factor of seven in a fresh slot, since $7w\le 7\sqrt M\le M/12$. The other remaining large prime occurrences can use fresh multiples on their own. The checker passes all 194,130 graphs in the four-cofactor case and all 188,666 in the five-cofactor case.

For six or nine cofactor-seven inputs, use six of their pairs as the paired slots. After the first two whole-input selections, each of the other four pairs can use a fresh site. If there are six such inputs and every remaining prime is at most $\sqrt M$, the four outstanding factors of seven can go to four separate tail sites. If a remaining prime $z$ exceeds $\sqrt M$, it appears in all three cofactor-one inputs, because it must occur at least three times and cannot occur with cofactor seven. Each of the other prime factors of these three inputs belongs to some cofactor-seven input. Otherwise that other prime would also need to appear in all three cofactor-one inputs, forcing those three distinct inputs to coincide. Thus the six residual occurrences include three primes at most $\sqrt{10M}/7$. Use one of these in slot seven with two factors of seven, since $49w\le7\sqrt{10M}\le M/7$. Use each of the other two with one factor of seven. If there are nine cofactor-seven inputs, all six residual primes have this smaller bound. Assign two factors of seven in slot seven and one in each other tail slot, paying the seven outstanding factors.

In all four exceptional cases the six paired slots and six tail slots pay the whole product.

The shape and three new finite checks can be replayed from the directory containing this note.

```sh
c++ -std=c++17 -O3 FiniteNine/verify_supported_shape.cpp -o verify_supported_shape
./verify_supported_shape 30000 35999
python3 FiniteNine/verify_marked_first_pair.py
python3 FiniteNine/verify_marked_cofactors.py
python3 FiniteNine/verify_two_seven_anchors.py
```
