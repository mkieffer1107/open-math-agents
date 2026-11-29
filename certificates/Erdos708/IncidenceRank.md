# An incidence-graph bound for arbitrary interval products

Let $A$ be a set of $n\ge1$ distinct integers greater than one and $I$ an interval of $\max A$ consecutive integers. Form the bipartite graph $\Gamma$ whose vertex classes are the inputs and their support primes, with an edge from $a$ to $p$ whenever $p\mid a$. Let $\beta$ be its cycle rank, that is, its number of edges minus its number of vertices plus its number of connected components. Write $\tau(A,I)$ for the least size of a subset of $I$ whose product is divisible by $\prod A$.

**Theorem.** For unrestricted inputs,
$$
\tau(A,I)\le n+\beta.
$$
In particular, a forest of factor incidences gives a cover with at most $n$ sites. The three-input centered prime triangle [attains the bound](Small/SmallSizes.md) with $\beta=1$ and cost four.

The [constructive implementation](incidence_cover.py) returns selected sites and the cycle-rank bound for any finite input set and positive interval start. It also checks integer divisibility and the claimed site count. The implementation was tested on 6,465 intervals.

**Corollary.** If each input involves at most two primes that occur in other inputs, then $\tau(A,I)\le2n$. All exponents are arbitrary, and each input may have any number of additional private prime factors. The leading constant two is sharp even within the subclass of semiprimes, by the [exact semiprime formula](AllSizes.md). Thus the conjectured leading constant in Erdős–Surányi holds for this entire class. [The unrestricted question](https://www.erdosproblems.com/708)

## Matching the powers of each prime

Put $M=\max A$. It suffices to use a positive interval, since negative intervals reflect and an interval containing zero has a one-site cover. Fix a prime $p$. Each input divisible by $p$ contributes one token labelled by the positive exponent $v_p(a)$. A token labelled $j$ can occupy any multiple of $p^j$ in the interval. At most $\lfloor M/p^j\rfloor$ tokens have label at least $j$, since the corresponding original inputs are distinct multiples of $p^j$ in $[1,M]$. The interval $I$ contains at least that many multiples. Since the sets of possible sites are nested, assigning tokens in descending order gives a matching of all tokens to distinct sites. In particular one can augment any partial matching to a full one while keeping every already occupied site occupied.

## Saving sites along a spanning forest

Choose a spanning forest $F$ of $\Gamma$. For each input $a$, choose any site divisible by $a$, and write $T$ for the set of all chosen sites. Let $K_p\subseteq T$ be the sites chosen by inputs $a$ with $ap$ an edge of the bipartite forest, where $ap$ here denotes an incidence. At each distinct site of $K_p$ assign the token of one such input. An input chooses only one site, so these assignments define a partial matching for $p$. Augment it to a full matching, whose occupied sites $W_p$ contain $K_p$ and pay the entire exponent of $p$ in $\prod A$. Therefore $\bigcup_p W_p$ covers the product.

For a site $t\in T$, let $J_t$ be the nonempty set of inputs assigned to it. Let $P_t$ be their set of neighboring primes along $F$, and $F_t$ the edges of $F$ incident to inputs in $J_t$. Being a forest on $J_t\cup P_t$, it has at most $|J_t|+|P_t|-1$ edges. Summing gives
$$
\sum_p |K_p|-|T|=\sum_{t\in T}(|P_t|-1)\ge |F|-n .
$$
If $\Gamma$ has $v$ prime vertices, $E$ edges and $c$ components, then $|F|=n+v-c$ and $\sum_p |W_p|=E$. It follows that
$$
\tau(A,I)\le |T|+\sum_p(|W_p|-|K_p|)
\le E-v+c=n+\beta .
$$

For the corollary, work by connected component. A component with one input has bound one. In a component with $n_i\ge2$ inputs there is at least one shared prime. Each private prime contributes equally to $E$ and $v$, so the component bound is its number of shared incidences minus its number of shared primes plus one. This is at most $2n_i$ under the hypothesis. Summation proves the claim. More generally, the same argument directly proves the $2n$ bound for every instance with $\beta\le n$.

## Combining primes with nested factors

More generally partition all support primes into blocks $C$ such that, for each block, the integers $d_C(a)=\prod_{p\in C}p^{v_p(a)}$ for $a\in A$ form a divisibility chain. Replace the prime vertices by these blocks and retain the incidences with $d_C(a)>1$. The bound $n+\beta$ holds for the cycle rank of this smaller graph as well. Indeed each token now requires a multiple of $d_C(a)$. Its possible sites are nested by the chain condition, and the number of tokens requiring a multiple of a given chain element $d>1$ is at most $\lfloor M/d\rfloor$, by counting their distinct original inputs. The forest counting argument applies unchanged, and disjoint prime supports allow the block contributions to multiply. For example, if all inputs are powers of the same composite integer, one block suffices and the bound gives $n$.
