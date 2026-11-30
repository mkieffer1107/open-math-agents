# A coefficient-two hinge for equal nonzero large-prime prices

Fix $0<w\le1$ and $\alpha>0$. For finitely many prime bases choose one activation power $q_p=p^{j_p}\ge M^\alpha$ per base, and set $S(v)=w\sum_p\mathbf 1_{q_p\mid v}$. If $A\subseteq[1,M]$ consists of $n=o(M)$ distinct inputs and $I$ is a positive interval of $M$ consecutive integers, then

$$ \sum_{a\in A}S(a)-\sum_{b\in I}(S(b)-1)_+\le 2n+o(n). $$

This tests equal nonzero prices in the dual, with one activation per base. The full valuation program allows arbitrary prices. [Sparse-profile support lemma](SparseDualSupport.md)

## Rare and common activations

Write $L=\sum_I(S-1)_+$ and omit activation powers above $M$, which preserves the source score and can only decrease $L$. All source scores are bounded by $1/\alpha$, so assume $L=O(n)$. Set

$$ k=\lfloor1/w\rfloor+1,\qquad e=kw-1>0. $$

If $k>\lfloor1/\alpha\rfloor$, no source reaches $k$ activations and its score is at most one. Assume otherwise.

Apply the rare and common support lemma with a grid on which $w$ is exact and with $\varepsilon<e$. Both labels are now fixed at each base. The rare reciprocal mass $\mu_R$ is $o(1)$. Every common activation exceeds $M^{1/(k+1)}$. Otherwise one could take $k$ copies of its common level, replace them with distinct bases no larger than that activation, and exceed the common tuple budget on a product times its maximum at most $M$. An input therefore has at most $k$ common activations. If an input has $k$ common activations, its largest common activation is larger than every rare activation in that input. A larger rare activation would be a spare factor and show that the common tuple obeys the product-times-maximum cutoff.

Write $C(v),R(v)$ for the numbers of common and rare activations. All ordering in this proof uses activation powers themselves, without requiring exact valuations. For common powers of size at most $M^b$, the reciprocal mass is at most $\log((k+1)b)+o(1)$ whenever $b\ge1/(k+1)$. This follows from Mertens' prime sum and the negligible reciprocal sum of higher powers above $M^{1/(k+1)}$.

## Counting long enough prime-power unions

We use two simple counts repeatedly. If a set of powers on different bases lies in $[M^c,\sqrt X]$ for a fixed $c>0$ and $X\le M$, write $H$ for its reciprocal mass. In any interval of $\lfloor X\rfloor$ integers, the union of their multiples has size at least

$$ (1-H/2-o(1))XH\quad\hbox{and}\quad \frac{XH}{1+H+o(1)}. \tag{1} $$

Indeed, the sum of singleton counts is $(1+o(1))XH$, and the sum of ordered pair counts is at most $XH^2+o(XH)$. The floor errors are relative $o(1)$ because the number of powers is $O_c(\sqrt X/\log M)$ and each reciprocal is at least $1/\sqrt X$. Bonferroni and Cauchy–Schwarz give the two bounds, respectively. In an initial interval, the number of integers with at least $j$ activations of reciprocal mass $H$ is at most $XH^j/j!$, by summing the counts over $j$ distinct bases. In either case, dividing by an already required, coprime power simply changes the quotient length.

For a list of the first $j$ rare activations at an initial site, let $D$ be their product, $Q$ their maximum and $X=M/D$. If that source has a spare power at least $Q$ outside the list, then $X\ge Q$. In the target quotient by $D$, exclude the other rare activations at most $Q$. They cost $o(X)$ sites, since their reciprocal sum is $\mu_R$ and there are $O(X/\log M)$ of them. The target then has the same first $j$ rare activations, so these sets are disjoint across lists of the same length. The same exclusions are possible after also requiring a common power $p$ if $X/p\ge Q$. In that case they cost $o(X/p)$, uniformly, so the first-moment lower bound in (1) holds with the exclusions and the pair upper bound still holds.

## Paying the exceptional rare counts

Sources with $R\ge k+1$ cost only $o(L)$ in total excess. Use their first $k$ rare powers as a label. The next rare power is larger than the maximum $Q$ of that label. In the initial quotient the presence of another rare power bounds the number of sources by $X\mu_R$, while the target label retains $(1-o(1))X$ sites with penalty at least $e$. Sum over labels, using the fixed bound on score per source.

When $k=2$, handle the remaining positive source excess as follows. If $C=2$, charge at most $e$ for each rare activation, since $R\le2$ and $(w(2+R)-2)_+\le eR$. Conditional on one rare power, let $X$ be the quotient bound. The smaller of the two common activations is at most $\sqrt X$, and the other common activation is between $M^{1/3}$ and $M^{2/3}$. If $H$ is the reciprocal mass of the possible smaller common powers, the source count is at most $(\log2+o(1))XH$. The target union has size at least $(1-\tfrac12\log(3/2)-o(1))XH$ by (1), strictly larger by a fixed relative margin. Summing over rare powers, the target credit is $eR\mathbf 1_{C\ge1}\le(S-1)_+$.

If $C=1$ and the source has positive excess, it has at least two rare powers. In the quotient by its common power, charge each rare power except the largest. Each chosen rare power is at most $\sqrt X$ and leaves another rare activation, so the source count is at most $XH\mu_R$, where $H$ is the reciprocal mass of the eligible rare powers. The target union has $(1-o(1))XH$ sites. The target credit $eC\mathbf 1_{R\ge1}$ is bounded by the penalty, so this source class costs $o(L)$. With $C=0$ and $R\le2$ there is no source excess. The fixed margin for $C=2$ absorbs the $o(L)$ terms.

## The remaining classes when $k\ge3$

With $R\le k$, positive excess requires either $R=k-1$ and $C=k$, or $R=k$ and $C\ge k-1$.

For the first class, label the source by its first $k-1$ rare activations. Use the smallest common activation as an additional witness $p$. The largest common activation is a spare at least $Q$ and at least $p$, so $p\le\sqrt X$ and $X/p\ge Q$. Given $p$, the source has $k-1$ additional common activations, all at most $M^{k/(k+1)}$ since $p>M^{1/(k+1)}$. Their reciprocal mass is at most $\log k+o(1)$. The source count summed over candidate $p$ is at most

$$ XH\left(\frac{(\log k)^{k-1}}{(k-1)!}+o(1)\right), $$

where $H$ is the reciprocal mass of common activations at most $\min(\sqrt X,X/Q)$. The target keeps the same first rare label and hits any one of those common powers. By (1), it has at least $XH$ times a strictly larger constant. For $k=3$, compare $(\log3)^2/2$ with $1-\log 2/2$. For $k\ge4$, use $(\log k)^{k-1}(1+\log((k+1)/2))/(k-1)!<1$. The latter expression is less than one at four, and its successive ratio is at most

$$ \frac{\log(k+1)}{k}\exp(1/\log k)\left(1+\frac1{(k+1)(1+\log((k+1)/2))}\right)<1 $$

for $k\ge4$, since the three positive factors decrease and the bound is below one at four. Each source in this first class owes at most $e$ since $(k-1)w\le1$.

For a source with $R=k$ and $C\ge k-1$, if the largest activation is rare, omit that largest rare activation and use the same first $k-1$ rare label and one common witness. The omitted rare factor gives the bounds $p\le\sqrt X$ and $X/p\ge Q$, and contributes an extra factor $\mu_R$ to the source upper bound in this class. Thus its entire bounded excess fits within the fixed margin of the preceding union count. If the largest activation is common, retain all $k$ rare activations as a second type of label, with that common activation as spare. All source excesses in this type are bounded by $e\binom{C}{k-1}$. In fact the excess for $C=k-1$ is at most $e$, and for $C=k$ it is $2e$. The total in a label is therefore at most

$$ e X\left(\frac{(\log(k+1))^{k-1}}{(k-1)!}+o(1)\right), $$

while the target label retains $(1-o(1))X$ sites with $k$ rare contributions. The displayed constant is less than one for $k\ge3$. It is less than one at three and decreases thereafter, by the same successive-ratio bound without the last factor, using $\log(k+2)$ and $\log(k+1)$ in place of $\log(k+1)$ and $\log k$. For the first ratio, from three to four, one can use the sharper exponential factor $\exp(1/(2\log4))$.

For either type of label pay $e$ per accepted target site. Labels within a type are disjoint by their first rare powers. If both types use a site, it has at least $k$ rare powers and one common power. Then its penalty is at least $(k+1)w-1\ge2e$. Thus the two types together do not overpay the penalty. Their fixed margins absorb the $o(L)$ contributions from $R\ge k+1$.

We have bounded the total initial excess above two by the shifted penalty, in the only case where the latter is $O(n)$. Restricting the initial excess to the distinct inputs proves the stated dual inequality.
