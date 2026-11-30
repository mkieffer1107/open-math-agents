# A support restriction for sparse interval dual profiles

Fix $\alpha,\varepsilon>0$. Let $n=o(M)$ and let $I$ be a positive interval of $M$ consecutive integers. Let $S(v)=\sum_p f_p(v_p(v))$, with finitely many nonzero nondecreasing profiles $f_p$ in $[0,1]$, each zero at exponent zero. Assume each first positive activation is at least $M^\alpha$, and assume the target penalty $\sum_{b\in I}(S(b)-1)_+$ is $O(n)$. The argument below isolates a subfamily of activation levels with total reciprocal mass tending to zero. Every source with score greater than $2+2\varepsilon$ uses one of those levels. [Union estimate for prime-power tuples](SeparatedPolynomialScales.md)

## Rounding and separating the activation levels

Set $K=\lfloor1/\alpha\rfloor$. A source at most $M$ has at most $K$ positive contributions, since their activation powers use distinct bases and have product at most $M$. The case $K=0$ is immediate. Truncate the profiles at their highest exponents with powers at most $M$. This preserves source scores and can only lower the target penalty. Round each score down to a fixed grid of spacing at most $\varepsilon/K$ and write $S'$ for the rounded sum. This changes source scores by at most $\varepsilon$.

Set $u=\max(M^{-\alpha/2},(n/M)^{1/(2K)})$, which tends to zero. For each positive grid level $w$, list the first prime powers at which the respective prime's rounded score reaches $w$, omitting powers above $M$. Order them by size. Call the largest initial segment of the list with reciprocal sum less than $u$ rare at that level. All other entries are common. Every common entry has at least $u$ reciprocal mass on entries of the same level no larger than itself. The sum of the reciprocals of all rare entries, counting entries from multiple levels separately, is $O_{\alpha,\varepsilon}(u)$.

At a source $a$ a positive rounded contribution at prime $p$ is labeled rare or common using its own level $w=f'_p(v_p(a))$ and the entry for $p$ at that level. The relevant activation power divides $a$ and is no larger than its full $p$-power in $a$.

## Common activations with space for one more power

Consider any list of $k\le K$ common entries $u_1,\ldots,u_k$ at respective grid levels $w_1,\ldots,w_k$. They need not come from the same source. Suppose their sizes satisfy

$$ (\textstyle\prod_i u_i)\max_i u_i\le M. \tag{1} $$

For each $i$ take the activation powers at level $w_i$ that are at most $u_i$. This group has reciprocal mass at least $u$. There is a choice of disjoint prime-base subgroups, one for each $i$, still with reciprocal mass at least $u/(2k)$ per subgroup. To see this, assign each prime base independently a uniform color from $1$ to $k$, and keep just color $i$ in group $i$. For a group of mass $\mu_i$, the retained mass has mean $\mu_i/k$ and variance at most $M^{-\alpha}\mu_i/k$, since the largest reciprocal of an activation in the group is at most $M^{-\alpha}$. By Chebyshev's inequality the probability that any of the $k$ groups falls below half its mean tends to zero, since $u\ge M^{-\alpha/2}$.

Every tuple from these subgroups satisfies (1). The union estimate applies without the roughness condition, by setting the rough counting factor to one in its proof. It gives at least $c_{\alpha,K}M u^k$ target sites divisible by one such tuple. Each has score at least $\sum_i w_i$. If this sum exceeds $1+\varepsilon$, the target penalty is at least $\varepsilon c_{\alpha,K}M u^k\ge\varepsilon c_{\alpha,K}\sqrt{Mn}$. This contradicts the assumed penalty for all sufficiently large $M$, since $n=o(M)$. Therefore every tuple of common entries satisfying (1) has weight at most $1+\varepsilon$.

For a source $a$, delete the largest full power among its common positive contributions. The other common entries satisfy (1) because their product times the deleted full power divides $a$. Consequently their total rounded score is at most $1+\varepsilon$. The deleted common contribution is at most one. A source with $S(a)>2+2\varepsilon$ must therefore have a rare entry. If it has just one rare entry, the full power of that prime is smaller than the largest full common power. Otherwise the entire common tuple satisfies (1), in which case the common weight plus the one rare weight is at most $2+\varepsilon$ after rounding.

## The remaining comparison with one rare base

For a source with just one rare entry of rounded value $w_r$, let $w_c$ be the value at the largest full common power. Its excess above $2+\varepsilon$ for the rounded score is at most $(w_r+w_c-1)_+$. For arbitrary nonnegative site scores with each prime capped at one, put $u=\max_c w_c$ over the common primes. At each site,

$$ \sum_r\max_c(w_r+w_c-1)_+ =\sum_r(w_r-(1-u))_+\le\left(\sum_r w_r+u-1\right)_+\le(S'-1)_+, $$

with a zero sum when there is no common prime. Here the labels are evaluated at the site's active rounded levels. Thus a comparison of the corresponding maximum common-neighbor score inside each rare progression would pay these source charges without summing the same target penalty twice. The support restriction alone leaves the source multiplicities in these shorter intervals uncontrolled.
