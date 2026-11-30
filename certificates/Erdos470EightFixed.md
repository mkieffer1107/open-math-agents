# Explicit divisor sums for 14,014 odd integers

An odd weird number would be abundant and would have no representation as a sum of distinct proper divisors. The [compressed table](Erdos470EightFixed.tsv.gz) supplies such a representation for each of 14,014 candidate integers encountered while examining odd numbers with eight distinct prime bases and ten prime factors counted with multiplicity. All 36 possible ordered exponent patterns occur. The earlier results cover [up to nine prime factors](Erdos470OmegaNine.md) and [ten factors on up to seven bases](Erdos470OmegaTenSeven.md).

For each row, take the products of the listed base powers with exponents running independently from zero to the given maximum. Sort these products in increasing order and remove the number itself. For the product at zero-based position $j$, include it in the sum exactly when bit $j$ of the hexadecimal mask is zero. The chosen numbers are distinct proper divisors and sum to the specified integer. Each representation can therefore be verified without a primality test or a search for subset sums.

The case, shard and row columns locate the candidate in the search. The table includes every individual integer left for the fixed-value check across 288 search shards. The smallest is 253,725,889,131 and the largest is 25,145,001,599,203,074,848,510,712,615. Other branches describe whole ranges of possible prime values and remain under investigation. This table proves the 14,014 individual exclusions.

With the archive beside the [standalone checker](Erdos470EightFixedCheck.py), run:

```sh
python3 Erdos470EightFixedCheck.py
```

The SHA-256 of the 519,489-byte compressed table is `cb8052f27848a9989371bf1310cb64caa1b15d2c1a0c8b3edb81a5b6fba234dc`.
