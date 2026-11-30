# Coefficient two for heavy rough prices with an arbitrary smooth score

Let $P=M^{o(1)}$. On bases at most $P$ take arbitrary capped nondecreasing profiles, and on the other bases take nondecreasing profiles whose positive values are in $[3/4,1]$. All profiles start at zero. Write $T$ and $R$ for the two sums. For every positive interval $I$ of $M$ consecutive integers,

$$ \sum_{a=1}^M(T(a)+R(a)-2)_+\le\sum_{b\in I}(T(b)+R(b)-1)_++o(M). \tag{1} $$

The estimate is uniform as $\log P/\log M\to0$. Multiple levels are allowed. This extends the [unit-price result with a smooth part](UnitPricesWithSmoothPart.md) using the pair and triple estimates for [heavy prices](HeavyPricesAllLengths.md).

## The heavy comparison conditioned on a smooth score range

Take a smooth label whose indicator $W\in\{0,1\}$ is the difference of two nested divisor-closed conditions on the $P$-smooth part. Its smooth-model probability is denoted by $\mu$. In both the initial and the shifted interval, the [relative smooth estimate](ShiftedSmoothDownsets.md) gives

$$ \sum_{v:\,d\mid v}W(v)=(\mu+o(1))M/d \tag{2} $$

for any rough modulus $d$ on bases above $P$ with $d\le M^{1-\delta}$, for fixed $\delta>0$. This is the difference of the two quotient counts. The uniform additive error inside the parentheses is sufficient even for labels of arbitrarily small probability. The empty condition and the entire interval are allowed.

We claim that the heavy-price comparison also holds with multiplier $W$ on both intervals when the reciprocal sum of the first activations is bounded. Here are the changes to its proof. Fix $0<\delta<\gamma/2$ with $\gamma>0$ small. Remove bases exceeding $M^{1-\gamma}$ and all higher powers exceeding $M^{\gamma/4}$. Also remove bases whose first activation lies in $(M^{(1-\delta)/3},M^{1/3}]$. The deleted initial score is $O((\gamma+\delta)M)+o(M)$ by Mertens' estimate and the negligible sum of reciprocals of large higher powers. All remaining increments are at most $M^{1-\gamma}$.

One can discard from a source upper moment of degree two or three all modulus products between $M^{1-\delta}$ and $M$, at a cost $O(\delta M)+o(M)$. Indeed, at least one modulus is at least $M^{(1-\delta)/3}$. Given the others, its allowable logarithmic exponent interval above this point has width at most $\delta$. By Mertens' estimate its reciprocal mass is $O(\delta)+o(1)$ uniformly. The sum over higher powers in the range is negligible. The other moduli have bounded reciprocal mass, including if we use all active higher levels on those bases, since the full sum over higher powers converges and the first activations have bounded mass. All the weights in the pair and triple expansions are bounded and nonnegative. The source count in a divisibility class is at most $M/d$ when estimating these omitted terms.

In the low-mass case use the exact small-group moments and large-anchor comparison of the heavy-price proof. The small moduli are now at most $M^{(1-\delta)/3}$, so all small-group pairs and triples satisfy the cutoff in (2). For a large activation $p$ with $X=M/p$, shrink the eligible small witnesses to $q\le\sqrt{XM^{-\delta}}$. The removed witness band up to $\sqrt X$ has reciprocal mass $O(\delta/\gamma)+o(1)$ uniformly by the exponent window estimate, since $X\ge M^\gamma$. As in the [unit-price smooth proof](UnitPricesWithSmoothPart.md#comparing-the-small-and-large-contributions), source triples using a witness lost to this shrink cost at most $O((\delta/\gamma)M)+o(M)$. For each eligible small base every higher increment is also below the new cutoff, since $M^{\gamma/4}\le\sqrt{XM^{-\delta}}$. Thus (2) applies to all target singleton and pair terms in the Bonferroni calculation for the union in the large-anchor quotient. It also applies to the source pair and triple terms retained after the product cutoff above.

Every divisibility main term in the heavy-price proof is therefore multiplied by $\mu$. In particular the conditional mean prices at small bases and the bound on the expected minimum of the two credit values are unchanged. All errors from (2) sum to $o(M)$, because the relevant reciprocal sums of bounded-degree products are bounded. In the reserve calculation the eligibility shrink still omits only $o(1)$ of the square sum at each large anchor, since every small first activation at most $M^{(\gamma-\delta)/2}$ is eligible for all anchors. The target budgets remain pointwise valid after multiplication by $W$. The heavy-price scalar inequality covers the new main terms and gives the conditioned comparison with error $O((\gamma+\delta/\gamma)M)+o(M)$.

For the high-mass case, if the retained rough mass is at least $H=36/25$, scale its profiles to mass $H$, writing $R_0$ for the scaled score and $R$ for the retained score. By (2), $\sum_{a\le M}W(a)R_0(a)=\mu H M+o(M)$. Its initial second moment with multiplier $W$ is at most $\mu(H+H^2)M+O(\delta M)+o(M)$, discarding the near-boundary pairs as above. Thus

$$ \sum_{a\le M}W(a)\min(R(a),2)\ge\mu M-O(\delta M)-o(M) $$

by $(x-2)_+\le x^2/8$ and $H-(H+H^2)/8>1$. Also (2) transfers the first moments of $R$ between the intervals within $o(M)$, and the target label has size $\mu M+o(M)$. This again gives the conditioned comparison. Sending $\delta/\gamma$ and $\gamma$ to zero proves

$$ \sum_{a\le M}W(a)(R(a)-2)_+\le\sum_{b\in I}W(b)(R(b)-1)_++o(M). \tag{3} $$

All these arguments apply to the retained rough profiles uniformly. The deletions above depend only on their supported levels and first activations. In particular the same deletions work after an upward rescaling and capping of their positive scores.

## Absorbing the bounded smooth offset

The global high-mass second-moment bound first handles total reciprocal mass at least $36/25$, as in the [heavy-price proof](HeavyPricesAllLengths.md). In the other case the reciprocal mass of the first rough activations is at most $(4/3)(36/25)$, because each first positive price is at least $3/4$. For each choice of $\gamma,\delta$ make the common rough deletions described above before applying any of the bin comparisons. Restore them at cost $O((\gamma+\delta)M)+o(M)$ in the initial hinge. Put $E=(T-1)_+$ and $U=\min(T,1)$. By the smooth interval transfer and its [weighted tail bound](SmoothCoversAllLengths.md#weighted-tails-in-a-divisor-closed-cell), the sums of $E$ agree within $o(M)$ on the two intervals. Pointwise, the full source hinge is at most $E+(U+R-2)_+$ and the target hinge is exactly $E+(U+R-1)_+$. It suffices to compare the remaining terms.

On a fixed smooth bin of lower endpoint $x\in[0,1)$ and width at most $1/J$, put $t=1-x>0$. This bin has a label of the type used in (2), since $U$ is monotone in the smooth exponents. Round the offset on the source down to $x$ at cost at most $1/J$ per site, and use $x$ for a lower bound at the target. We therefore need to compare $(R-1-t)_+$ to $(R-t)_+$ in this label.

Scale every rough profile by $1/t$ and cap it at one. The new positive capped prices are still in $[3/4,1]$, so (3) applies to them. The excess above the cap is a sum of nonnegative increments on rough prime powers, and its first moments compare by (2) on retained levels. The target hinge before capping is exactly its capped hinge plus that excess. The initial hinge above two before capping is at most its capped hinge plus the excess. Consequently (3), multiplied by $t$, pays $(R-2t)_+$ in the initial label with $(R-t)_+$ in the target label. This also pays $(R-1-t)_+$ because $2t\le1+t$.

On the label $U=1$, use the rough first-moment comparison directly to pay the source $(R-1)_+$ from the target $R$. The bins and this label partition both intervals, so the target budgets have no overlap. For each fixed $J$, the deletion and transfer errors can be made arbitrarily small multiples of $M$ for this finite set of bins, and the initial offset rounding costs $M/J$. Finally enlarge $J$. This proves (1).
