# A sharp twelve-site bound for large nine-input instances

Let $A$ be a set of nine distinct integers at least two with maximum $M$, and let $I$ be an interval of $M$ consecutive integers. Write $\tau(A,I)$ for the least cardinality of a subset of $I$ whose product is divisible by $\prod_{a\in A}a$. As usual, $g(j)$ is the worst such cost over all $j$-input instances.

**Theorem.** Assume $g(1),\ldots,g(7)\le 1,2,4,5,6,8,9$, respectively. If $M\ge 64680$, then $\tau(A,I)\le12$. Nine-input instances attaining twelve sites exist with arbitrarily large $M$.

The proof uses the cumulative-GCD extension and a multigraph pairing rule from Hu's work on seven inputs. The small-order bounds through five come from Erdős and Surányi and Tripodo. Hu's preprint gives computer-assisted bounds for six and seven, with its analytic reductions formalized in Lean and separate finite-search certificates. [Erdős and Surányi](https://users.renyi.hu/~p_erdos/1959-07.pdf) · [Tripodo](https://hexagonmath.org/2611.00694v1) · [Hu](https://github.com/huqingzhen8-lgtm/erdos-708-g7)

## Removing inputs and primes

An interval containing zero has the one-site cover $\{0\}$. Reflecting an entirely negative interval changes the product of a selection only by a sign, so take $I$ positive. For any positive integer $d$, the interval contains at least $\lfloor M/d\rfloor$ multiples of $d$. Write $H$ for a positive integer dividing the product of an already selected set $B\subseteq I$.

- Covering any $j$ inputs costs at most $g(j)$ sites, since $I$ contains an interval of length equal to the largest of those inputs. We use $g(0)=0$.
- If $d\le\lfloor M/12\rfloor$ and $|B|\le11$, a fresh multiple of $d$ extends the cover from $H$ to $Hd$. The same argument applies with $12$ replaced by the budget for the new set.
- If $d\le M$, $\gcd(H,d)\le\lfloor M/j\rfloor$, and $|B|\le j-1$, append a multiple of $d$ if one is fresh. Otherwise $B$ contains a multiple of $d$, so $\operatorname{lcm}(H,d)$ divides its product. Appending a fresh multiple of $\gcd(H,d)$ completes the extension to $Hd$.

Put $C=\lfloor M/12\rfloor$. Any input with all prime factors at most $C$ is a product of two integers at most $C$. For an input at most $C$, append a factor of one. For a larger input, any prime factor at least $12$ can serve as the first factor, leaving a complementary factor at most $C$. If all prime factors are at most $11$, multiply them until first reaching $12$. This produces a divisor between $12$ and $121\le C$, with complementary divisor at most $C$.

Suppose that $\tau(A,I)>12$. First consider any prime $p>M/12$ that divides $d\ge2$ inputs $pc_1,\ldots,pc_d$. Here $p^2>M$, the $c_i$ are distinct integers at most $11$, and we take $h=\max_i c_i$. Cover the $9-d$ other inputs with a set $B_0$ of size at most $g(9-d)$. There are at least $d$ distinct multiples of $p$ in $I$, one of which can be chosen divisible by $ph$ because $ph\le M$. Add these $d$ positions to $B_0$. If the chosen multiple of $ph$ already belongs to $B_0$, at most $d-1$ sites were added, and we can append a fresh multiple of $h$ in the saved slot. In either case $g(9-d)+d$ slots pay for the other inputs and the factor $p^dh$. The remaining $d-1$ cofactors are distinct and at most $10$. Pack them in groups of at most three, so the product of each group is at most $10\cdot9\cdot8=720\le C$. For $d=2,\ldots,9$ there are at least $1,1,2,2,2,3,3,3$ spare slots, respectively, from the assumed bounds on $g(9-d)$. These groups fit, giving the desired cover.

Thus each prime $p>M/12$ that occurs is private to one input. If at least two inputs have such primes, cover the other seven with at most nine sites and extend by these two inputs in succession. Each cumulative GCD is at most $M/p\le C$ because the prime is private. If exactly one input has such a prime, remove that input and any other one. Cover the remaining seven in nine sites, pay for the other removed input in two fresh slots by splitting it into two factors at most $C$, and then append the private-prime input in one slot by the GCD argument. Thus every prime dividing $\prod A$ is at most $C$.

Next, any prime $p\ge13$ dividing the product must occur in at least three distinct inputs. If $p$ occurs once, remove that input and any other one, then use the preceding two-factor and GCD argument. If $p$ occurs twice, write those inputs as $p^{e_1}c_1$ and $p^{e_2}c_2$, with $e_1\ge e_2\ge1$. Cover the seven inputs outside this pair in nine slots. Choose distinct multiples in $I$, one $y$ divisible by $p^{e_1}c_1$ and one divisible by $p^{e_2}$. Such a second multiple exists because the two original inputs are distinct multiples of $p^{e_2}$ at most $M$. Their union with the existing cover pays both powers of $p$. If $y$ is fresh, it also pays $c_1$. If $y$ overlaps, the saved slot pays $c_1$ via a fresh multiple. A further slot pays $c_2$. The cofactors are at most $M/p\le C$, so the cover uses at most twelve sites.

## Two large prime factors per input

For any two distinct $a,b\in A$, the product $ab$ cannot factor into three integers bounded by $M/10,M/11,M/12$, respectively. Otherwise cover the other seven inputs in at most nine sites and append fresh multiples of these factors in that order. For $p\ge13$ appearing in $A$, choose two of its multiples $a,b\in A$. If $p^2\le M/10$, then $p^2,a/p,b/p$ give such a factorization. Therefore every prime at least $13$ occurring in $A$ lies in $(\sqrt{M/10}, M/12]$. Call these the large primes in the proof. Each input has at most two large prime factors counted with multiplicity, since $(M/10)^{3/2}\ge M$ for $M\ge1000$.

The prime $11$ cannot occur either. If it occurs in one input $a$, cover the seven outside $a$ and another input $b$. Split $b$ into two factors at most $C$, placing one before and one after $a$. At the middle step the cumulative GCD for $a$ is at most $a/11\le M/11$, so this extends the cover to twelve sites. If $11$ divides distinct inputs $a,b$, then $b/11$ has at most one large prime factor because $11(\sqrt{M/10})^2>M$. If $b/11\le C$, the three factors $11^2,a/11,b/11$ fit in the forbidden bins. If $b/11>C$, it cannot consist of one large prime alone because every prime is at most $C$. Thus some prime $r\le11$ divides $b/11$. Place $11^2r,a/11,b/(11r)$ in the three bins. They fit since $11^2r\le1331\le M/10$ and $b/(11r)\le M/22$.

If some input $a$ has at most one large prime factor, pick any other $b\in A$. The at most three large prime factors of $ab$ fit in separate bins of capacities $\lfloor M/10\rfloor,\lfloor M/11\rfloor,\lfloor M/12\rfloor$. Initialize those bins with the large factors and with ones where necessary, then try placing each other prime factor in any bin where it fits. If a prime $r\le7$ fails, with current bin loads $P_1,P_2,P_3$, then $rP_j> M/(9+j)$ for $j=1,2,3$. Consequently

$$
ab\ \ge\ rP_1P_2P_3\ >\ \frac{M^3}{10\cdot11\cdot12\cdot r^2}\ \ge\ M^2
$$

by $M\ge 10\cdot11\cdot12\cdot7^2=64680$. This contradicts $a,b\le M$. Thus the bins succeed, and the forbidden factorization would exist. Every input therefore equals $c_i p_i q_i$ with $1\le c_i\le9$ and $p_i,q_i$ large, since $p_iq_i>M/10$.

## Packing the large primes in six paired slots

Treat each unordered pair $p_iq_i$ as an edge of a multigraph, each square as a loop, and each occurrence of a prime as one unit of demand. The degree $D(v)$ of a vertex $v$ counts its loops twice. Every degree is at least three because each large prime occurs in at least three distinct inputs. In this graph, call a vertex small if its prime is at most $\sqrt M$. The non-small vertices are independent and have no loops, because any edge corresponds to a product at most $M$.

If a pair $x,y$ occurs $m(x,y)$ times, the corresponding inputs have $m(x,y)$ distinct cofactors. Their largest cofactor is at least $m(x,y)$, so $m(x,y)xy\le M$. For any $u\le x$ and $v\le y$ this supplies at least $m(x,y)$ multiples of $uv$ in $I$. The interval also contains a multiple of $uv$ whenever both vertices are small. Within each component, order the vertices by increasing prime and write each pair with its smaller endpoint first. The guaranteed number of multiples of $uv$ is at least

$$
K(u,v)=\max\bigl(\{m(x,y):x\ge u,\ y\ge v,\ x\le y\}\cup \{\mathbf{1}_{v\text{ small}}\}\bigr).
$$

Here $u=v$ is allowed and corresponds to a square. We realize ordered batches of pairs while recording the vector $U$ of already paid demands, starting at zero. A batch of size $\ell$ on $(u,v)$ must have $1\le\ell\le K(u,v)$, and must stay within the degrees after adding $\ell$ at each endpoint. For distinct endpoints at least one of $U(u),U(v)$ must be zero. For equal endpoints $U(u)$ must be at most one, and the batch adds $2\ell$ at $u$.

Each such batch costs at most $\ell$ sites. For distinct endpoints suppose $U(u)=0$ and select $\ell$ distinct multiples of $uv$. If $k$ of these are already selected, their union still pays the whole new demand at $u$ and leaves a deficit of at most $k$ at $v$. Add $k$ fresh multiples of $v$ to repair it. For a loop batch with $U(u)=0$, selecting $\ell$ square multiples suffices. With $U(u)=1$ the same selections suffice if none overlap. If any overlap, the union pays the new demand of $2\ell$ and appending one fresh multiple of $u$ repairs the earlier unit, using one of the saved slots. Every large prime has at least twelve multiples in $I$, so fresh sites always exist while using up to six paired slots.

Every connected component has at least two edges, since each degree is at least three. An eight-edge component is impossible because the ninth edge cannot form a component on its own. The [finite verifier](FiniteNine/verify_pairs.py) checks that every connected $e$-edge multigraph of this kind, with $e\in\{2,3,4,5,6,7,9\}$ and all degrees at least three, permits batches of total size $\lceil 2e/3\rceil$. It enumerates $1\le v\le\lfloor 2e/3\rfloor$ ordered vertices, all nonempty sizes of the small vertex class, each ordered degree tuple summing to $2e$, and all admissible multiplicities with these degrees. For each of the 68,440 connected multigraphs, it searches for a sequence of batches whose total size is the required ceiling. Each step checks the degree and capacity constraints. Both verifiers run with Python 3.8 or later and use only the standard library.

The connected components have disjoint demands, and the sum of their ceilings is at least $\lceil 2\cdot 9/3\rceil=6$. Stop after six paired slots, truncating the last batch if necessary. The resulting cover has size at most six and pays twelve of the eighteen large prime occurrences.

## Six remaining sites

Sort the cofactors as $c_1\le\cdots\le c_9$, taking $p_i\le q_i$ within each input. Each large prime $w$ appears in at least three distinct inputs, so some input $c_i w z$ has $c_i\ge c_3$. Since $z>\sqrt{M/10}$ and $c_iwz\le M$, it follows that $w\le\sqrt{10M}/c_3$. The same argument for a specified input $c_i p_i q_i$ bounds its two primes by $\sqrt{10M}/c_i$. The smaller prime also satisfies $p_i^2\le p_iq_i\le M/c_i$. Therefore

$$
q_i^2/M\le R_i:=\frac{10}{\max(c_i,c_3)^2},\qquad
p_i^2/M\le S_i:=\min\{R_i,1/c_i\}.
$$

Let $\beta_1\ge\cdots\ge\beta_6$ be the six largest entries of the multiset of all $R_i,S_i$. List the remaining large prime occurrences as $w_1\ge\cdots\ge w_6$, assigning each occurrence to a distinct input factor of that value. Each of the first $j$ occurrences has a corresponding entry among the eighteen bounds at least $w_j^2/M$. It follows that $w_j^2/M\le\beta_j$.

Write $M_0=64680$. Pairing a bound $\beta_j$ with slot $k$ ($7\le k\le12$) permits a cofactor $f\le\lfloor\sqrt{M_0/(k^2\beta_j)}\rfloor$. Indeed then $(w_j f)^2\le M M_0/k^2\le M^2/k^2$, so there are at least $k$ multiples of $w_jf$ in $I$. The [cofactor verifier](FiniteNine/verify_cofactors.py) tests all $\binom{17}{9}=24310$ nine-element cofactor multisets from $\{1,\ldots,9\}$. It permutes the six bounds across the slots, using integer square roots of rational capacities, and places the prime factors of $\prod_i c_i$ into the corresponding six factors. The capacities are evaluated at $M_0$ and are valid for every $M\ge M_0$. Appending a fresh multiple in each slot completes a twelve-site cover.

## An instance of cost twelve

Take $P=\{251,257,263,269,271\}$, $Q=\{293,311\}$, and $A=\{pq:p\in P,\ q\in Q\}\setminus\{251\cdot293\}$. Then $M=271\cdot311=84281$ and $h=(M-1)/2=42140$. The centre $t=8240148465875740949743603569175819600891786031$ satisfies $t\equiv p^2-p\pmod{p^3}$ for $p\in P$ and $t\equiv q(q-1)/2\pmod{q^2}$ for $q\in Q$. Set $I=[t-h,t+h]\cap\mathbb Z$.

Every support prime has valuation one at $t$. The product of any two distinct support primes is larger than $h$, so an off-centre site carries at most one support prime. For $q\in Q$, the distance from $t$ to the nearest multiple of $q^2$ is $(q^2-q)/2>h$. Thus the two primes in $Q$ require four and five distinct sites, respectively, when the centre is omitted. All five primes in $P$ each require at least one further site, giving at least fourteen. When the centre is included, four of the primes in $P$ still require one site each and the primes in $Q$ require three and four sites, giving at least twelve sites including the centre. These demands are attained using $t$, the four sites $t+p$ with $p\in P\setminus\{251\}$, the three sites $t+j\cdot293$ for $1\le j\le3$, and the four sites $t+j\cdot311$ for $1\le j\le4$.

The same $K_{5,2}$ construction with one edge omitted is available at arbitrarily large prime scales, so the bound is sharp in the stated range. [Semiprime attainment](AllSizes.md#attainment)
