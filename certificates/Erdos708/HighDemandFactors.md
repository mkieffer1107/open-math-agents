# A high-demand prime criterion for interval covers

Let $A\subseteq\{2,\ldots,M\}$ have $n$ elements, let $I$ be an interval of $M$ consecutive integers, and set

$$
D_p=\sum_{a\in A}v_p(a),\qquad
h(d)=\prod_{\substack{p\mid d\\ D_p>v_p(d)\lfloor M/d\rfloor}}p^{v_p(d)}.
$$

Suppose each input admits a factorization into at most two coprime factors such that every factor $d$ satisfies at least one of the following conditions.

- $h(d)\le\lfloor M/(2n)\rfloor$.
- $h(d)$ is a prime power or equals one.

Then $\tau(A,I)\le2n$. The criterion allows a factor with a single demanding prime to use its full power even when that power exceeds $M/(2n)$. The factor-dependent threshold uses the valuation actually provided by exhausting the multiples of $d$. [Hu's high-demand criterion, Theorem 3](https://aixiv.science/pdf/aixiv.261127.000002v1.0.pdf)

## Placing the factors

An interval containing zero has a one-site cover, and a wholly negative interval can be reflected. If $M<2n$, the entire interval works since its product is a multiple of $M!$. Assume $I$ is positive and $M\ge2n$.

Ignore unit factors and list the remaining factors with multiplicities. Their number is at most $2n$. Process the list in any order, keeping a growing set $B$ of selected sites. For each prime keep track of which of its required prime powers have been assigned to which sites. These assignments are injective for each fixed prime, while assignments for different primes may use the same site.

If there is a fresh multiple of $d$, select it and assign every prime power of $d$ to it. Otherwise every multiple of $d$ already belongs to $B$. There are at least $\lfloor M/d\rfloor$ such multiples, so $B$ already meets the entire demand $D_p$ for each prime $p\mid d$ omitted from $h(d)$. Those demands remain met as $B$ grows.

If $h(d)=1$, this finishes the step. For $1<h(d)\le\lfloor M/(2n)\rfloor$, select a fresh multiple of $h(d)$ and assign each of its prime powers to that site. A fresh multiple exists because fewer than $2n$ factors have been processed and $h(d)$ has at least $2n$ multiples in $I$. In the remaining case $h(d)=p^e$ is a single prime power, and we leave its assignment for the end. Thus processing a factor either adds one site, leaves one assignment for the end, or finishes with no new site.

## Completing the prime-specific assignments

Consider a prime $p$ whose demand is still unmet. Each required power of $p$ has either been assigned to a selected site or left for the end, because an omitted power in any earlier step would have meant that the whole demand $D_p$ was already met. Also, all required $p$-powers came from different inputs, by coprimality of the pieces in each input. Therefore for every exponent $e$ the number of required powers of exponent at least $e$ is at most $\lfloor M/p^e\rfloor$. The candidate sites for these powers form nested sets of multiples of $p^e$, with at least $\lfloor M/p^e\rfloor$ sites for exponent $e$. Hall's theorem shows that all the powers of $p$ can be assigned distinct candidate sites in $I$.

Starting with the existing assignments for $p$, augment the matching once for each outstanding power. In each augmentation the set of sites matched for $p$ gains just the last site of the augmenting path. It may belong to $B$ already. Keep all previously selected sites and adjoin the newly matched site if necessary. This costs at most one new site per deferred power and preserves every valuation already paid for other primes. The size bound follows by charging at most one site to each factor in the list.

For an arbitrary list of $f$ factors from at most two coprime pieces per input, the same proof gives the quantitative bound

$$
\tau(A,I)\le f+\sum_{\substack{d\text{ in the factor list}\\h(d)>\lfloor M/(2n)\rfloor}}\bigl(\omega(h(d))-1\bigr)_+,
$$

where $\omega$ counts distinct primes and the sum includes multiplicities. At an exhausted factor with large $h(d)$, defer each of its prime powers. The prime-specific augmentations then add at most $\omega(h(d))$ sites for that factor. In particular an asymptotic counterexample with cover cost exceeding $(2+\eta)n$ would force the displayed sum to exceed $\eta n$ for every such decomposition.

## A criterion expressed with whole inputs

Call $p$ high-demand when $D_p>\lfloor M^{1/3}\rfloor$. The hypotheses hold if for each input $a$ either at most one high-demand prime divides $a$, or the product of the full prime powers of $a$ at the high-demand primes is at most $\lfloor M/(2n)\rfloor$.

To see this, start with the pairwise coprime prime-power factors of $a$. If one exceeds $M^{2/3}$, leave it as a pure prime-power factor and use its cofactor, which is at most $M^{1/3}$. Otherwise merge any pair whose product is at most $M^{2/3}$ until no such pair remains. Three remaining factors would have product exceeding $M$, so at most two are left. Each factor $d\le M^{2/3}$ has $\lfloor M/d\rfloor\ge\lfloor M^{1/3}\rfloor$, hence all primes in $h(d)$ are high-demand. The pure prime-power factor is always admissible.
