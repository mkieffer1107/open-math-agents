# Crediting cofactors at a repeated large prime

Let $A$ be nine distinct integers at least two, $M=\max A$, and $I$ any interval of $M$ consecutive integers. A cover is a set of sites whose product is divisible by $\prod A$. Assume the reported bounds $g(1),\ldots,g(7)\le1,2,4,5,6,8,9$ and write $g(0)=0$. A large prime here means $p>M/12$. The removal of large primes will also let many finite maximum checks use only these seven small-order bounds. [Definitions and sources](FiniteNine.md)

**Theorem.** If $M\ge630$ and some member of $A$ has a prime factor greater than $M/12$, $I$ admits a cover of at most twelve sites. In a counterexample with $M\ge630$, every input also has cumulative gcd greater than $M/12$ with the product of the other eight.

If $M\ge352$, a prime greater than $M/10$ already gives a twelve-site cover. The cumulative gcd restriction also holds from 352 onward.

## Crediting several cofactors in one group

Suppose $M\ge144$, and $p$ divides exactly $d\ge2$ inputs. They are $pc_1,\ldots,pc_d$ with distinct $c_i\le11$, since $p^2>M$. The other inputs have target product $H$ coprime to $p$. Let $B_0$ cover them using at most $j=g(9-d)$ sites. For any positive divisor $q$ of $\operatorname{lcm}(c_1,\ldots,c_d)$ satisfying $(j+1)q\le M$, there is a set of at most $j+d$ sites paying $H p^d q$. If $j=0$, every divisor of the least common multiple is allowed.

For each prime power in the factorization of $q$, assign that whole power to an input cofactor it divides. Prescribe a multiple of $pc_i$ in $I$ for each cofactor receiving an assignment. Take a set $T$ of $d$ distinct multiples of $p$ containing all these prescribed sites. This is possible because $I$ contains at least $\lfloor M/p\rfloor\ge d$ multiples. Collect the assignments at each prescribed site $z$ in a product $q_z$. These products are pairwise coprime, divide their respective sites, and multiply to $q$. A prescribed site outside $B_0$ supplies its assigned factor in addition to the target already paid by $B_0$. All $d$ positions in $T$ supply a factor $p$, which is coprime to $Hq$.

It remains to recover $q_z$ for each prescribed $z$ already in $B_0$. Each such overlap saves one site in $B_0\cup T$. Process these products in decreasing order, ignoring ones. For the $i$th product $u$, the preceding $i-1$ factors are all at least two, so $2^{i-1}u\le q$. Hence $(j+i)u\le(j+1)q\le M$. If $u\ge12$, at most one multiple of $p$ in $I$ is also a multiple of $u$, since $p$ and $u$ are coprime and $pu>M$. That multiple is the original overlapped site, already in $B_0$. Thus among the at least $j+i$ multiples of $u$ in $I$, at most $j$ were used by $B_0\cup T$ and at most $i-1$ by previous repairs. One fresh site pays $u$. If $u\le11$, there are at least twelve multiples, and the saved slot still ensures fewer than twelve sites have been used. This completes every repair within the budget $j+d$. When $B_0$ is empty there are no overlaps to repair.

Write $D=\prod_i c_i$. If $D/q$ splits into factors $f_{j+d+1},\ldots,f_{12}$ with $s f_s\le M$ at each slot $s$, every factor can be appended at a fresh site. The [integer verifier](FiniteNine/verify_prime_credit.py) tests all cofactor subsets from $\{1,\ldots,11\}$. For every divisor $q$ of their least common multiple, it tries exact factorizations of $D/q$ among the remaining slots. Its minimax recurrence chooses a divisor $v$ for slot $s$, then uses the better of the resulting factorizations of the quotient according to the objective $\max_s s f_s$. Each reported bound checks the resulting product, divisibility and slot capacities directly.

| Inputs divisible by $p$ | Cofactor subsets checked | Sufficient maximum for the packing and repair inequalities |
| ---: | ---: | ---: |
| 2 | 55 | 120 |
| 3 | 165 | 360 |
| 4 | 330 | 245 |
| 5 | 462 | 363 |
| 6 | 462 | 630 |
| 7 | 330 | 297 |
| 8 | 165 | 384 |
| 9 | 55 | 132 |

The common geometric requirement $M\ge144$ also applies to these inequalities. Thus at $M\ge630$ every repeated large prime gives a twelve-site cover.

## A private large prime and the eight-input bound

If all occurring large primes belong to individual inputs and at least two inputs have such primes, omit two of these inputs. Cover the other seven in at most nine sites and append the two omitted inputs in turn. For an omitted input $a$ with private prime $p$, its cumulative gcd with the earlier target is at most $a/p\le M/12$. The one-site gcd extension therefore applies at each step. [Extension lemma](FiniteNine.md#removing-inputs-and-primes)

If there is just one exceptional input $a$, select another input $b=uv$ with $10u\le M$ and $11v\le M$. Cover the seven excluding $a,b$, append $u,v$ in fresh sites, and append $a$ by its cumulative gcd. It is enough that at most seven possible values of $b$ with prime factors at most $M/12$ fail the split. The same argument eliminates any $a$ with cumulative gcd at most $M/12$ once large primes have been excluded.

For $M\ge1452$, every input with prime factors at most $M/12$ splits into two factors at most $M/12$. Indeed a prime factor at least 12 can be separated at once. If all prime factors are at most 11, multiply them until first reaching 12. The divisor obtained is at most $11^2\le M/12$ and its complement is at most $M/12$. If the input is smaller than 12, use the factor 1. For $144\le M<1452$ any input with a prime factor in $[13,M/12]$ splits at that prime. The verifier enumerates the remaining $11$-smooth integers and checks the two ordered slot bounds by exact divisors.

The check gives at most seven exceptions for every $M\ge144$. At $M\ge630$, the repeated-prime and private-prime arguments exhaust all cases. Once every input has prime factors at most $M/12$, the same splitting argument applies to the eight alternatives to any gcd-small input. This proves both conclusions. Run the verifier with Python 3.9 or later.

## The smaller cutoff for the cumulative gcd

For a prime $p>M/10$, its input cofactors are distinct members of $\{1,\ldots,9\}$. Applying the same repair and packing inequalities to these smaller subsets gives the respective cutoffs $96,252,147,240,352,180,180,66$ for $d=2,\ldots,9$. Thus $M\ge352$ suffices for every repeated such prime. These values and all factorizations are checked by the same program.

When large primes in the sense $p>M/10$ are private, the two-private-input argument is unchanged. If just one input has such a prime, every alternative $b$ with a prime factor $r\ge13$ splits as $u=r$, $v=b/r$, since $r\le M/10$ and $v\le M/13$. The other alternatives are $11$-smooth, and at most seven of their possible values fail the two-slot split. At least one of the eight alternatives therefore splits, and the private input can be appended by its gcd. This leaves every prime at most $M/10$ in a counterexample. The identical split of an alternative $b$ now excludes any input whose gcd with the other eight is at most $M/12$. The upper bound through seven inputs suffices throughout.
