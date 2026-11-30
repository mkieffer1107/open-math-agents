# A finite sieve for the maximum of nine interval-cover inputs

Let $A$ be a set of nine distinct integers at least two, with maximum $M$. A failed cover would be an interval of $M$ consecutive integers in which no selection of at most twelve sites has product divisible by $\prod A$. The [verifier](FiniteNine/verify_middle.cpp) checks one maximum at a time. Its rows marked **proved** certify every set and every shift at that maximum. A row marked **open** leaves the maximum undecided.

**Combined result.** Under the reported small-order bounds specified below, a counterexample to the twelve-site bound for nine inputs must have one of 3,469 explicitly listed maxima. The smallest is 182 and the largest is 29,999. Every maximum through 181 and every maximum from 30,000 onward is covered. At maximum 84,281 there is an interval which needs all twelve sites. [Remaining maxima](FiniteNine/remaining-maxima.txt) · [Large maxima](FiniteNineThirty.md) · [Sharp example](FiniteNine.md#an-instance-of-cost-twelve)

The first sweep certified 10,888 of the 13,169 maxima from 141 to 13,309. The remaining 2,281 are open in this sweep. The five subranges 141–1,000, 1,001–3,000, 3,001–6,000, 6,001–9,000 and 9,001–13,309 contributed respectively 398, 1,316, 2,596, 2,675 and 3,903 certified maxima. [Full per-maximum table](FiniteNine/middle-maxima.tsv.gz)

The second sweep certified 15,369 of the 16,690 maxima from 13,310 to 29,999, leaving 1,321 open. The four subranges 13,310–17,999, 18,000–21,999, 22,000–25,999 and 26,000–29,999 contributed respectively 4,277, 3,691, 3,704 and 3,697 certified maxima. Together the two baseline sweeps prove the bound at 26,257 maxima between 141 and 29,999. The independent small-range method settles the 20 former exceptions through 180. [Upper-range table](FiniteNine/upper-maxima.tsv.gz) · [Small-range completion](FiniteNineSelected180.md)

For $141\le M<352$ the conditional inputs are the reported upper bounds $g(1),\ldots,g(8)\le1,2,4,5,6,8,9,11$, in order. The last bound is used specifically when appending a single input to a cover of eight. For $M\ge352$ only the seven smaller bounds are needed. The cofactor-credit theorem then excludes every input whose cumulative gcd with the rest is at most $M/12$, in particular an input with a private prime at least 13. This supplies every use of the eight-input bound below. From $M=630$ it also excludes every prime greater than $M/12$. [Small orders and nine-input lemmas](FiniteNine.md) · [Large-prime and gcd proof](FiniteNinePrime.md) · [Hernandez, eight-input preprint](https://aixiv.online/abs/2611.03357)

Fix a counterexample at a maximum and a shift. Among the counterexamples at this maximum and shift, choose one with largest product. If $a\in A$, then every positive multiple of $a$ up to $M$ belongs to $A$. Otherwise replace $a$ by a missing multiple. Its product is a strictly larger multiple of the original product, so the failure persists. In particular every input exceeds $M/10$.

If the product of two inputs can be written as three positive factors bounded respectively by $\lfloor M/10\rfloor,\lfloor M/11\rfloor,\lfloor M/12\rfloor$, cover the other seven in nine sites. The three factors can each be placed on a fresh multiple in order. Thus no pair of inputs in a counterexample passes this packing test. The test depends only on their product and is monotone in $M$. Within a range the verifier stores the first maximum admitting each tested product. It tries every assignment of its prime factors to the three slots.

Suppose a product $H$ is covered, and a further factor $a\le M$ is to be paid. Choose a multiple of $a$ in the interval. A fresh multiple pays the whole factor. If it was already selected, the current product is divisible by $\operatorname{lcm}(H,a)$, so only the factor $\gcd(H,a)$ remains. This can be paid in one fresh slot if it fits, or by splitting that gcd across the available fresh slots.

Every prime $p\ge13$ dividing an input of a counterexample divides at least three distinct inputs. If it occurs once, the cumulative gcd at that input is at most $M/p\le M/12$, so the eight-input bound suffices. If it occurs twice, apply the two-input prime-power argument in the linked proof. Two multiples of $p$ also rule out $p^2\le M/10$ by the pair test on $p^2,a/p,b/p$. Consequently $3p\le M<10p^2$.

For the remaining primes with $p>M/12$, the ratio $t=\lfloor M/p\rfloor$ is at most eleven and $p^2>M$ throughout this range. All the inputs divisible by $p$ are $pc$ for distinct $c$ in $\{1,\dots,t\}$. Suppose their number is $d\ge3$ and their greatest cofactor is $h$. Cover the other $9-d$ inputs and choose $d$ different multiples of $p$, including one multiple of $ph$. Their union pays all $d$ new copies of $p$. If the chosen multiple of $ph$ was fresh, it also pays $h$. If it overlapped the existing cover, the saved slot buys a fresh multiple of $h$, since $h\le11$ and $M\ge141$. In either case at most $j=g(9-d)+d$ sites have paid the prime powers, the previous inputs and $h$. Pack the prime factors of the other cofactors into slots $j+1,\ldots,12$, using capacity $\lfloor M/i\rfloor$ at slot $i$. Every successful packing rules out that cofactor subset. The verifier checks all subsets of the eleven possible cofactor positions and retains only the surviving ones consistent with the candidate pool and the obligatory input $M$.

For each $M$, start with all eligible integers that fail the pair test with $M$, together with $M$ itself if eligible. Delete a candidate if a compulsory multiple is missing, if two of its compulsory multiples pass the pair test, if too few multiples of one of its primes survive, or if one of its large-prime cofactor positions has been ruled out. Also delete $a$ when $\gcd(a,\prod_{b\ne a}b)\le M/12$, taking the product over the entire remaining pool. The gcd bound remains valid for every proposed eight-input subset of that pool. The verifier computes the gcd by capped prime exponents. Repeat deletions to a fixed point.

Finally enumerate decreasing selections of nine candidates that contain $M$, are closed upwards under divisibility, and fail every pair test. For each selection check the prime incidences and the exact cumulative gcds again. One further rejection removes ordered last inputs $a,b$ if $a$ can be appended in slot ten, and the final gcd of $b$ splits into factors for slots eleven and twelve. The first seven inputs cost at most nine sites. If the bounded enumeration reaches its node limit or finds a surviving selection, it returns **open**. It can certify a maximum only by exhausting the possibilities. Each terminal gcd uses the product of the other inputs reduced modulo the input under test. The implementation also applies the exclusion of the prime 11 for $M\ge13310$. Its proof uses the prime incidence restriction above and $11^3\le M/10$. [Prime 11 exclusion](FiniteNine.md#two-large-prime-factors-per-input)

Compile the source with a C++17 compiler. Pass the first and last maxima as two arguments. Any subdivision of the supported range gives the same mathematical implication for each certified maximum.

## Reconciling the independent sweeps

The grouped-prime calculation closed all twenty baseline exceptions from 141 through 180. The refined sieve closed another 113 above 180, comprising 61 closed by pruning alone and 52 by exhaustive search of the remaining pool. Together the checks certify 26,390 of the 29,859 maxima from 141 to 29,999. The large-maximum theorem handles every higher maximum and the small-maximum proof handles every maximum below 141. [Grouped-prime proof](FiniteNineSelected180.md) · [Refined sieve and pruning arguments](FiniteNineRefined.md)

| Maximum | Certified | Left open |
| --- | ---: | ---: |
| 141–351 | 130 | 81 |
| 352–13,309 | 10,891 | 2,067 |
| 13,310–29,999 | 15,369 | 1,321 |

The [table merger](FiniteNine/summarize_ranges.py) checks consecutive coverage by the two baseline tables, incorporates the two supplementary proof tables, and generates the sorted list of remaining maxima. Run the following from the directory containing this note.

~~~sh
python3 FiniteNine/summarize_ranges.py \
    --additional FiniteNineSmall/selected141-180.tsv \
    --additional FiniteNine/middle-refined-proved.tsv \
    --write-remaining remaining-replay.txt
cmp remaining-replay.txt FiniteNine/remaining-maxima.txt
~~~
