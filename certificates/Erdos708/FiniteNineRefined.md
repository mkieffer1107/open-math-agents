# A second pass over the undecided nine-input maxima

The second pass proves a twelve-site cover for every nine-input instance at 113 previously undecided maxima. It targets the 2,261 open rows above 180 in the baseline ledger. The fixed-point sieve clears 61 maxima, and exhaustive searches of smaller candidate pools clear 52 more. The 102 proved maxima at least 352 use only the bounds through seven inputs. The eleven below 352 also use $g(8)\le11$. [Baseline sieve](FiniteNineMiddle.md) · [Prime and cumulative-GCD bounds](FiniteNinePrime.md) · [Proof-only TSV](FiniteNine/middle-refined-proved.tsv)

## Necessary conditions and pool deletions

Fix a length-$M$ interval with a failure and a counterexample set of largest product. Its maximum $M$ is compulsory. Every positive multiple at most $M$ of an input is again an input. Replacing an input by a missing larger multiple would preserve a failure and increase the product. Therefore each input exceeds $M/10$. We work with positive intervals by reflection, and an interval containing zero is covered by that site.

Write $C=\lfloor M/12\rfloor$. Each input has cumulative gcd greater than $C$ with the product of the other eight. This follows from the single-input extension and $g(8)\le11$, or from the seven-input argument at $M\ge352$. A prime $p\ge13$ appearing in just one input violates this gcd condition. A prime appearing twice is ruled out by the two-input prime-power construction using $g(7)\le9$. If two inputs divisible by $p$ are $a,b$ and $10p^2\le M$, the factors $p^2,a/p,b/p$ give a forbidden three-slot packing. Hence each $p\ge13$ occurring in the set divides at least three inputs and satisfies $10p^2>M$. At $M\ge630$ all primes greater than $M/12$ are also excluded. [Two-input construction and extension lemmas](FiniteNine.md#removing-inputs-and-primes) · [Large-prime exclusion](FiniteNinePrime.md)

Any product of two, three or four inputs that fits respectively into slots $10$–$12$, $9$–$12$ or $7$–$12$ certifies a cover. Cover the other inputs in at most nine, eight or six sites, then place each factor in a fresh site. The capacity of slot $s$ is $\lfloor M/s\rfloor$. The program places individual prime factors recursively in bins with those integer capacities. The tests use exact product keys, with pair results cached by the first maximum at which the packing works. Each packing is monotone in $M$.

For $p>M/12$ the input multiples of $p$ are $pc$ with distinct $1\le c\le11$, since $M>180$ implies $p^2>M$. For each possible cofactor subset of size $d\ge3$, the program tries every divisor $q$ of its least common multiple. With $j\le g(9-d)$ earlier sites, the cofactor-credit lemma pays $p^dq$ in at most $d$ additional sites when $(j+1)q\le M$, with no repair threshold when $j=0$. The remaining product of the cofactors divided by $q$ must pack into slots after $j+d$. The program uses the stated upper bound on $g(9-d)$ for $j$ and computes the first successful maximum for each subset. A live cofactor position must appear in some subset still unexcluded at the current maximum, with the cofactor of $M$ compulsory if $p\mid M$. [Cofactor-credit lemma](FiniteNinePrime.md#crediting-several-cofactors-in-one-group)

The starting pool enforces the preceding single-input restrictions and compatibility with $M$. Each sieve pass drops inputs with a missing compulsory multiple, or with a forbidden pair or triple among their compulsory multiples and $M$. It also drops inputs with insufficient prime incidences, with an excluded large-prime cofactor position, or with a cumulative gcd at most $C$ even against the full remaining pool excluding that input. The pool gcd is an upper bound on the gcd in any chosen set. Repeat to a fixed point. A pool of fewer than nine inputs or one missing $M$ proves the bound immediately.

## Branching and final cover tests

Each branch retains a selected upward-closed set containing $M$ and compatible candidates. An unmet requirement identifies a set of candidates of which some member must be selected. For a selected prime $p\ge13$ occurring fewer than three times, this set contains the remaining multiples of $p$. There must be enough of them, and the sum of the missing prime incidences must be at most twice the number of remaining slots. An input has at most two primes at least 13 counted with multiplicity, since $13^3>M$ for $M\le1000$, and $(M/10)^{3/2}\ge M$ for larger $M$.

If a selected input $a$ has current cumulative gcd $h\le C$, a completion must contain a candidate sharing a prime with $a/h$. Multiplying in the contributions of all eligible candidates gives a capped upper bound on the attainable gcd. The branch closes if that upper bound is at most $C$. The search uses the shortest of these necessary candidate lists, or all candidates when no requirement is pending. It branches on the first selected member in that list, dropping the earlier members and adding all compulsory multiples of the chosen member. This covers every completion. It then drops candidates forming a forbidden pair or triple with the expanded selection.

For a full selection the program checks the exact prime incidences and cumulative gcds, and looks for a six-slot packing of any four-input product. It also tries sequential extensions starting from any subset of at most seven covered inputs. If the paid product is $H$ and a multiple of the next input $a$ is already selected, the occupied product contains $\operatorname{lcm}(H,a)$. A packing of $\gcd(H,a)$ into the next slots then pays $Ha$. A fresh multiple of $a$ already suffices on its own. The search over subsets of inputs records the smallest certified cost for each paid subset. The early ordered two-input extension is a special case of this rule.

The final power test tries zero, one or two input multiples as initial sites. For a prime $p$, let $a_e$ be the number of initial sites known to be divisible by $p^e$. Choosing up to $r$ further sites of largest $p$-valuation guarantees at least $\max(a_e,\min(a_e+r,\lfloor M/p^e\rfloor))$ sites at this layer. Summing over $e$ gives the guaranteed total valuation for $p$. The numbers of further sites required for the different primes can be added to the initial count. Two prescribed multiples can be made distinct if the smaller modulus is at most $M/2$. Otherwise the program requires the test to succeed both for separate sites and for a single site divisible by their least common multiple.

An exhausted search proves a row only after excluding every completion. A surviving selection or a node cap leaves a row open. The receipt contains only proved rows, with the node budget used for each. Budget zero means the fixed-point sieve alone closed that row.

## Replay

Run the following in Bash from the directory containing this note. The C++17 compiler must support unsigned 128-bit integers for the product of nine inputs. Each replay uses the recorded budget and requires the corresponding row to be proved. [Verifier source](FiniteNine/verify_middle_refined.cpp)

```bash
set -euo pipefail
c++ -std=c++17 -O3 FiniteNine/verify_middle_refined.cpp -o verify_middle_refined
while IFS=$'\t' read -r maximum method budget; do
    if [ "$maximum" = maximum ]; then continue; fi
    printf '%s\n' "$maximum" | ./verify_middle_refined "$budget" |
        awk -F '\t' -v maximum="$maximum" '
            NR == 2 && $1 == maximum && $2 == "proved" { accepted = 1 }
            END { exit !(accepted && NR == 2) }
        '
done < FiniteNine/middle-refined-proved.tsv
```
