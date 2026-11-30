# The twelve-site bound for maxima of 31,360

The [nine-input bound for $M\ge36000$](FiniteNineRange.md) extends to $31360\le M<36000$ under the same small-order assumptions, $g(1),\ldots,g(7)\le1,2,4,5,6,8,9$. The new restrictions are the available prime occurrences around a candidate input and the scarcity of possible pairs sharing a large cofactor.

## Partner support around the maximum

The prime removals in the earlier proof apply throughout this range. Every input exceeds $M/10$, every prime factor at least $13$ lies in $(\sqrt{M/10},M/12]$ and occurs in at least three inputs, and there are at most two such large prime factors per input counted with multiplicity. The prime $11$ is excluded. For a fixed counterexample interval, choose the set maximizing its sum of inputs. Replacing an input by a larger multiple at most $M$ outside the set would preserve the maximum and multiply the target product, so this set is upward closed under multiples at most $M$.

For each candidate $a$, use the earlier interval $[L(a),U(a)]$ of admissible maxima, restricted to the current range. For every candidate with at most one large prime factor, check its possible partners as follows. A candidate with no large prime must have eight other distinct inputs whose products with it fail the three-factor test. A candidate with just one large prime $p$ must have at least two such partners divisible by $p$, since every $p$ occurs in at least three inputs. For each relevant partner $b$, restrict to the overlap of admissible maxima for $a,b$. It is enough to test the prefix of this overlap on which $ab$ fails packing, because the three capacities increase with $M$. The [supported-shape verifier](FiniteNine/verify_supported_shape.cpp) computes the endpoint by exact integer binary search, using the three-bin recursion from the earlier verifier. It counts partners only at integer maxima that are themselves eligible inputs.

For any remaining case $(a,M)$, start a pool with $a,M$ and every eligible input $b$ whose products with both anchors fail the three-factor test. Repeatedly remove a value that has a required multiple absent from the pool or that uses a large prime occurring in fewer than three pool values. A counterexample containing $a,M$ would remain inside the pool after every one of these deletions. Thus a pool that loses either anchor or falls below nine elements rules out the case.

The verifier rules out every such case throughout $31360\le M\le35999$. Thus any counterexample in the range has exactly two large prime factors per input and the form $c_i p_iq_i$ with $1\le c_i\le9$.

## Sparse cofactor profiles

Use the [first-batch pairing check and six-slot argument](FiniteNineRange.md) with $M_0=31360$. The [cofactor-profile verifier](FiniteNine/verify_sparse_profiles.py) derives the same six order-statistic bounds and checks their exact capacities after allowing the first batch to pay one occurrence of any chosen cofactor. The only profile that fails is $(1,1,1,9,9,9,9,9,9)$.

An input with $c_i=9$ must use two primes in $(56,67)$. In fact $p_i,q_i>\sqrt{M/10}\ge56$, and each of them is less than $\sqrt{10M}/9<67$ because its partner exceeds $\sqrt{M/10}$. The only primes in that interval are $59,61$. They give three possible unordered prime pairs, counting squares. This permits at most three distinct inputs with cofactor nine, so the exceptional profile cannot occur. The paired slots and six tail slots give a cover of size at most twelve.

Run the two additional checks from the directory containing this note.

```sh
c++ -std=c++17 -O3 FiniteNine/verify_supported_shape.cpp -o verify_supported_shape
./verify_supported_shape 31360 35999
python3 FiniteNine/verify_sparse_profiles.py
```
