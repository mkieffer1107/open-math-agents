# Extending the nine-input bound to maxima of 36,000

For a set $A$ of nine distinct integers at least two, let $M=\max A$ and let $I$ be any interval of $M$ consecutive integers. As in the [first nine-input bound](FiniteNine.md), assume $g(1),\ldots,g(7)\le1,2,4,5,6,8,9$, respectively. Then $\tau(A,I)\le12$ whenever $M\ge36000$. The sharp lower examples in that proof also apply here.

## The two-prime representation

It suffices to handle $36000\le M\le64679$. The earlier prime-removal arguments apply in this range. The factor-of-two split uses $\lfloor M/12\rfloor\ge121$, the high-prime groups use $\lfloor M/12\rfloor\ge720$, and the exclusion of the prime $11$ uses $M/10\ge1331$. Thus a hypothetical counterexample uses only primes at most $7$ and primes in $(\sqrt{M/10},M/12]$. Call the latter primes large. They occur in at least three distinct inputs each, and any input contains at most two large prime factors counted with multiplicity.

Every input $a$ in a counterexample also satisfies $a>M/10$. If $a\le M/10$, remove $a$ and any other input $b$ and cover the remaining seven in nine sites. Append a fresh multiple of $a$, then pay $b$ in two fresh slots by splitting it into two factors at most $\lfloor M/12\rfloor$ as in the earlier argument.

For every candidate $a\in[2,64679]$, factor it and discard it if it contains the prime $11$ or more than two large prime factors. The potential maxima for it are the integers in the interval

$$
\begin{aligned}
L(a)&=\max\bigl(\{36000,a\}\cup\{12p:p\mid a,\ p\ge13\}\bigr),\\
U(a)&=\min\bigl(\{64679,10a-1\}\cup\{10p^2-1:p\mid a,\ p\ge13\}\bigr).
\end{aligned}
$$

These constraints express $a\le M<10a$ and $12p\le M<10p^2$. Discard empty intervals. For distinct candidates $a,b$ whose intervals overlap, with at least one of them having at most one large prime factor, test the smallest common maximum $m=\max(L(a),L(b))$. The [shape verifier](FiniteNine/verify_shape.cpp) checks that $ab$ always packs into three factors of sizes at most $\lfloor m/10\rfloor,\lfloor m/11\rfloor,\lfloor m/12\rfloor$. It uses the earlier greedy inequality when the largest small prime $r$ in $ab$ satisfies $1320r^2ab\le m^3$. If $ab$ has no small prime its at most three prime factors already fit in separate slots. The remaining pairs are checked by recursively assigning each prime factor to a bin, dividing that bin's remaining capacity by the factor and rounding down. An assignment at $m$ applies throughout the overlap, since the three capacities are nondecreasing.

The program checks 199,902,114 overlapping pairs, with 11,723,519 exact assignments. In a counterexample any two inputs must fail this three-factor test, since a cover of the other seven would extend in three slots. Hence every input has exactly two large prime factors and can be written $c_i p_iq_i$ with $1\le c_i\le9$.

## Paying a cofactor in the first batch

Use the ordered multigraph with the same guaranteed capacities $K(u,v)$ as before. The [first-pair verifier](FiniteNine/verify_first_pair.py) checks a stronger property on the same 68,440 connected multigraphs. Any pair that occurs as an input edge can serve as the first batch of a sequence of total size $\lceil 2e/3\rceil$, for a component with $e$ edges. The search fixes that pair first and tries each permitted initial batch size, then checks the usual transitions in the remaining degree and size budgets.

Choose any specified input $c_i p_iq_i$. Begin with its component and its pair $(p_i,q_i)$, and select one multiple of $c_i p_iq_i$ as one of the positions in that first batch. Such a site exists because $c_i p_iq_i\le M$. If the batch has size $\ell$, fill the remaining $\ell-1$ positions with distinct other multiples of $p_iq_i$, using the same guaranteed capacity. The first batch starts with no previously chosen sites, so this pays $c_i$ alongside the promised prime demands. Proceed through the remaining batches and components until six pairs have been paid. The earlier collision repairs guarantee those large prime payments and never remove the site carrying $c_i$.

## Choosing the first cofactor

The earlier order-statistic argument bounds the six remaining large prime occurrences by the six largest $\beta_j$ among the eighteen bounds $R_i,S_i$ computed from the **original** cofactor multiset. For $M_0=36000$, a large prime with squared ratio at most $\beta$ can carry a cofactor at most $\lfloor\sqrt{M_0/(k^2\beta)}\rfloor$ in slot $k$, for $7\le k\le12$. These bounds depend only on membership in the input moduli and apply after every choice of first pair.

The [cofactor verifier](FiniteNine/verify_first_cofactor.py) checks every one of the 24,310 nine-cofactor multisets with values in $\{1,\ldots,9\}$. It uses the same six exact slot capacities across all choices of the first cofactor. For eleven multisets, packing succeeds once one occurrence of a suitable cofactor is paid in the first batch. Every other multiset packs without that payment. Therefore choose such a cofactor when needed, apply the first-batch construction, and append a fresh multiple for each of the six tail slots. This pays every large prime occurrence and the full small cofactor product in twelve sites.

Use any C++17 compiler and Python 3.8 or later with the standard library. From the directory containing this note, run

```sh
c++ -std=c++17 -O3 FiniteNine/verify_shape.cpp -o verify_shape
./verify_shape
python3 FiniteNine/verify_first_pair.py
python3 FiniteNine/verify_first_cofactor.py
```
