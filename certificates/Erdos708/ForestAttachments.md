# Attaching arbitrary inputs along a forest preserves the exact extremum

Let a set of $n$ distinct positive integers greater than one have a designated **core** consisting of $k$ semiprimes. Call the primes in the core old. The other inputs may have arbitrary factorizations, subject to these conditions.

1. In the bipartite incidence graph between the additional inputs and their prime factors, each connected component is a tree and contains at most one old prime.
2. A bare square of an old prime, if present, belongs to the core.

**Theorem.** For every such set and every interval of length $\max A$, the minimum product-cover size is at most $(n-k)+g_2(k)$, with $g_2(0)=0$. The worst case at size $n$ over this class is exactly $g_2(n)$. Thus an attached input can have arbitrarily many shared primes as well as arbitrary exponents whenever the stated forest condition holds. [Semiprime formula and first ten values](AllSizes.md)

Choose the core forest $F$ and square vertices $H$ as in the [core proof](AllSizes.md), taking both empty if $k=0$. Make an anchor for each edge of $F$ and for each additional input. Anchor an edge at any multiple in the interval of its semiprime input, and an additional input at any multiple of the entire input. Let $T$ be the union of the anchor sites. The bipartite graph of anchor incidences consists of the subdivided forest $F$ and the additional incidence components. Each added tree meets the old vertices in at most one point, so the combined graph is a forest.

At prime $p$, let $d$ be its total core exponent and $\delta=\mathbf1_{p\in H}$. Take $d-2\delta$ tokens of exponent one and $\delta$ tokens of exponent two. Add one token labelled $v_p(a)$ for every additional input $a$ divisible by $p$. These tokens have a matching to distinct sites divisible by their stated powers. For exponents at least three the threshold count follows from the original distinct multiples. At threshold two the extra inputs divisible by $p^2$ are distinct, and when $\delta=1$ none is the bare square $p^2$. That square is available in $[1,\max A]$ as an additional multiple. At threshold one a core loop reduces the number of distinct core multiples by one, and every core loop receives a square credit. Thus every threshold count is at most the number of corresponding multiples in the interval. Assigning tokens in descending exponent order proves the assertion.

Write $K_p$ for the set of sites of anchors incident to $p$. First match each distinct core-anchor site at $p$ to one of its core ordinary tokens, of which there are enough by the eligibility condition in the core proof. For every remaining site in $K_p$, match one additional input anchored there and divisible by $p$. This partial matching has distinct tokens and occupied sites. Extend it by augmentation to a full matching whose set of occupied sites $W_p$ contains $K_p$. The union pays the product of all inputs.

At each site, the forest of anchor incidences there gives at least as many distinct incident primes minus one as incidences minus anchors. Summing this [forest count](IncidenceRank.md) shows

$$
\sum_p |K_p|-|T|\ \ge\ |F|+\sum_{\text{additional } a}(\omega(a)-1),
$$

where $\omega(a)$ counts distinct prime factors. There are $2k-|H|+\sum_a\omega(a)$ matched tokens, with the sum over the additional inputs. The cover size is at most $|T|+\sum_p(|W_p|-|K_p|)$, hence at most $2k-|F|-|H|+(n-k)\le g_2(k)+(n-k)$. This is at most $g_2(n)$ since each increment of $g_2$ is at least one. All semiprime inputs may be placed in the core, so the extremal examples give equality over the class. This includes the prime-basis case of the [private-factor result](PrivateFactors.md), and also allows additional inputs to share new primes with one another along trees.
