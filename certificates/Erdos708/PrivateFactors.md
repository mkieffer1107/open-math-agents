# Exact covering numbers when extra inputs have one shared base

Let $u_1,\ldots,u_v\ge2$ be pairwise coprime integers. Consider sets of $n$ distinct inputs of the following kinds.

* Core inputs are $u_i u_j$, with $i=j$ allowed.
* An additional input has the form $u_i^e w$, $e\ge1$. The positive cofactors $w$ are pairwise coprime across the additional inputs and are coprime to all the bases. Private cofactors may equal one. Put every bare square $u_i^2$ in the core.
* One may also include integers greater than one that are coprime to all the other inputs, bases and private cofactors.

**Theorem.** For every $n\ge1$, the largest minimum interval-product cover in this class is exactly the [semiprime extremum $g_2(n)$](AllSizes.md). In particular, the additional inputs may have arbitrarily many prime factors and arbitrarily large exponents.

Let $M$ be the maximum input. Write $k$ for the number of core inputs. In an interval of $M$ consecutive positive integers choose the mixed sites $T$ of the core forest $F$ from the [all-sizes argument](AllSizes.md), using the core maximum to determine its small bases. Let $H$ denote its square-eligible vertices, including all the loops. For each base $u$ let $d$ denote its total core exponent, $\ell$ its core loop indicator, and $K_u$ the distinct selected sites for forest edges incident to $u$. The core argument gives

$$
\sum_u |K_u|-|T|\ge |F|,\qquad
|K_u|\le d-2\mathbf1_{u\in H},\qquad
2k-|F|-|H|\le g_2(k).
$$

When $k=0$, take these sets empty and put $g_2(0)=0$.

For each additional input $u^e w$, choose any site divisible by the whole input. This exists since the input is at most $M$. Write $D_u$ for the set of sites so chosen for a fixed base, with repeated sites counted once. All the private cofactors will be paid as long as these sites are retained.

At $u$ make a list of required exponents, with one entry $e$ for each of its $r$ additional inputs, one entry 2 if $u\in H$, and $d-2\mathbf1_{u\in H}$ entries 1. An entry $j$ can be matched to any site divisible by $u^j$. The entries have a matching to distinct sites. To prove this, for each threshold $j$ count the entries of size at least $j$.

* For $j\ge3$ there are at most $\lfloor M/u^j\rfloor$, since the corresponding distinct source inputs are multiples of $u^j$.
* For $j=2$, all the corresponding additional inputs are distinct multiples of $u^2$ strictly greater than $u^2$. If $u\in H$, the unused source multiple $u^2\le M$ supplies room for the extra entry. If $u\notin H$, the additional inputs alone give the bound.
* For $j=1$ the list length is $r+d-\mathbf1_{u\in H}$. The original inputs include at least $r+d-\ell$ distinct multiples of $u$, and $\ell\le\mathbf1_{u\in H}$.

Every interval of length $M$ contains at least $\lfloor M/u^j\rfloor$ multiples of $u^j$. The neighborhoods are nested, so assigning entries in descending order proves the matching assertion.

There is also a partial matching that already covers every site of $K_u\cup D_u$. At each site of $D_u$, match one of the additional inputs that chose that site. Distinct sites choose distinct input entries. At each site of $K_u\setminus D_u$, match one of the entries of size one from the core. The bound on $|K_u|$ gives enough entries. Augment this partial matching to maximum size. At each augmentation every previously occupied site remains occupied, even when its matched entry changes. The resulting matching uses a set $W_u$ of $r+d-\mathbf1_{u\in H}$ sites containing $K_u\cup D_u$.

The selected product now contains every required power of $u$. The private parts divide it as well, since their designated sites are occupied. Their pairwise coprimality and their coprimality to all bases allow these divisibility statements to be multiplied. An isolated input can be paid by one site divisible by it. The total number of sites used is at most

$$
|T|+\sum_u (|W_u|-|K_u|)+\#\{\text{isolated inputs}\}
\le (n-k)+2k-|F|-|H|
\le (n-k)+g_2(k)\le g_2(n).
$$

The last step follows since each successive value of $g_2$ increases by at least one. The matching semiprime examples remain in this class. Reflection and the single site zero handle the other integer intervals.

For an illustration in prime factorization terms, mark each prime that occurs in two or more inputs. This theorem applies whenever every input either contains at most one marked prime, with arbitrary multiplicities, or is exactly the product of two distinct marked primes. Taking all $w=1$ recovers the [prime-power extension](PrimePowers.md).
