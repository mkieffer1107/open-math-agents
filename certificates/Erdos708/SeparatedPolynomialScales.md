# Interval covers for two separated polynomial prime scales

Fix $0<\delta<1$, $\alpha>0$, and $\epsilon>0$. There is a $\beta_0>0$ such that, for every fixed $0<\beta<\beta_0$, the following holds. Suppose $A$ is a set of $n$ distinct integers in $[2,M]$, with $n\le M^{1-\delta}$. Suppose every full prime power in an input either has base at most $M^\beta$ or has size at least $M^\alpha$. Every interval of $M$ consecutive integers has a product cover of at most $(2+\epsilon+o(1))n$ sites. The errors are uniform in the inputs and the shift. In particular the coefficient tends to two if $\alpha$ is fixed and the small-prime cutoff is $M^{o(1)}$.

The proof reserves one largest power on a large base in each mixed input. It fractionally covers the remaining large powers within each exact small-part class, keeping the mass at each site small. These covers can then be added to the smooth-input cover. [Smooth-input dual transfer](SmallPrimeDualTransfer.md) · [Earlier separated-scales proof](SeparatedPrimeScales.md)

## A union estimate for prime-power tuples

Write $P=M^\beta$, $L_0=M^\alpha$, and $V=\prod_{p\le P}(1-1/p)$. An integer is rough here if it has no prime factor at most $P$. Mertens' bound gives $V\asymp 1/\log(2+P)$. The interval sieve gives two uniform estimates. An interval of $X+O(1)$ integers with $L_0\le X\le M$ contains at least $c V X$ rough integers if $\beta$ is sufficiently small in terms of $\alpha$. An interval of at most $X+1$ integers with $X\ge1$ contains at most

$$ C\frac{X}{\log(2+\min(P,X))} $$

rough integers. The lower estimate uses the fundamental lemma with $\log X/\log P\ge\alpha/\beta$. For the upper estimate, apply the sieve at $\min(P,X^{1/10})$, using the trivial bound for bounded $X$. The constants can be absolute. [Fundamental lemma for intervals, Theorem 1.4.2](https://dms.umontreal.ca/~andrew/PDF/Book.To1.4.pdf)

We first bound the pair intersections of rough multiples. Let $J$ have length $\lfloor X\rfloor$, $1\le X\le M$. Let $\mathcal U$ be a set of prime powers in $[L_0,\sqrt X]$, one per base, with bases above $P$. Put $\mu=\sum_{u\in\mathcal U}1/u$. For $x\in J$ let $N(x)$ count the powers from $\mathcal U$ dividing $x$. Then

$$ \sum_{x\in J,\ x\,\mathrm{rough}} N(x)(N(x)-1)\ll_\alpha V X\mu. \tag{1} $$

Indeed, place each $u$ in bin $j\ge0$ with $2^{-j-1}\sqrt X<u\le2^{-j}\sqrt X$, and denote the reciprocal mass of the bin by $\mu_j$. The number of prime powers up to $Y$ is $O(Y/\log(2Y))$, by Chebyshev's prime bound and the estimate $O(\sqrt Y\log Y)$ for higher powers. Thus $\max_j\mu_j\ll_\alpha1/\log M$ and $\mu\ll_\alpha1$. For distinct powers $u,v$ the quotients of their common multiples by $uv$ form an interval of at most $X/(uv)+1$ integers. Roughness is preserved. If the bins are $j,k$, then $X/(uv)\ge2^{j+k}$. Applying the upper sieve to those quotients bounds the pair sum by

$$ O\left(V X\left[\mu^2+\log(2+P)\sum_{j,k\ge0}\frac{\mu_j\mu_k}{1+j+k}\right]\right). $$

The double sum is at most $2(\max_j\mu_j)\mu$, by summing over $k\le j$ first and using $(j+1)/(j+1)=1$. This proves (1), including pairs whose quotient intervals have bounded length.

Now let $\mathcal U_1,\ldots,\mathcal U_k$ be sets of prime powers at least $L_0$, with one power per base in each set and disjoint bases across the sets. All bases exceed $P$. For $1\le z\le X\le M$, $X\ge L_0$, retain tuples $\mathbf u=(u_1,\ldots,u_k)$ satisfying

$$ (\textstyle\prod_i u_i)\max(z,u_1,\ldots,u_k)\le X. \tag{2} $$

Denote their reciprocal product sum by $\mathcal H$. If $J$ is any interval of at least $\lfloor X\rfloor$ integers, the number of rough sites divisible by the product of a retained tuple is at least

$$ c_{\alpha,k}V X\mathcal H. \tag{3} $$

For $k=0$ this is the lower rough-count estimate, using the empty product and the assumption $z\le X$. For the induction, restrict $J$ to $\lfloor X\rfloor$ sites. For a rough site $x$, let $Y(x)$ count possible first powers $u_1$ of retained tuples dividing $x$. Given $u_1=u$, the remaining tuples satisfy (2) with parameters $X/u$ and $\max(z,u)$. If the branch is nonempty then $X/u\ge\max(z,u)\ge L_0$. The quotient interval contains at least $\lfloor X/u\rfloor$ sites. The induction hypothesis summed over all branches gives

$$ T:=\sum_{x\,\mathrm{rough}}Y(x)\ge c_{\alpha,k-1}V X\mathcal H. $$

For the second moment, if a site is counted for first powers $u<v$, choose a remaining tuple that works with $v$, of product $d$. The same tuple works with $u$ since (2) is monotone in the first power. For this fixed tuple let $\mathcal U_d$ consist of its possible first powers. All such powers are at most $\sqrt{X/d}$. Divide the sites by $d$ and apply (1) to $\mathcal U_d$. The quotient interval may have one additional site beyond $\lfloor X/d\rfloor$, which (1) allows by its proof. Summing the resulting bound over remaining tuples gives

$$ \sum_{x\,\mathrm{rough}}Y(x)(Y(x)-1)\ll_\alpha V X\sum_d \frac1d\sum_{u\in\mathcal U_d}\frac1u=O_\alpha(V X\mathcal H). $$

Here $d$ indexes the remaining tuples, with the bound valid even if their products repeat. When $\mathcal H>0$, the second moment is $O_{\alpha,k}(T)$, and Cauchy–Schwarz gives (3). The case $\mathcal H=0$ is immediate.

## Reserving the largest power in each mixed input

For each input let $s$ be its full part on prime bases at most $P$. Call an input mixed if its quotient by $s$ exceeds one. The hypothesis says that this quotient is a product of full powers at least $L_0$ on bases above $P$. In each mixed input reserve one largest such power, breaking ties by numerical prime base, and call the product of the other large powers $d_a$. Each mixed input uses at most $K=\lfloor1/\alpha\rfloor$ large powers. If $\alpha>1$ there are no mixed inputs, so assume $\alpha\le1$.

In the class of exact small part $s$, put $X=M/s$ and let $m_s$ count the mixed inputs. Dividing the multiples of $s$ in $I$ by $s$ gives an interval of at least $\lfloor X\rfloor$ sites. Its rough sites correspond exactly to the sites of $I$ with small part $s$. We may keep a block of $\lfloor X\rfloor$ quotients for the construction. We will find a fractional assignment on these rough sites with mass at most $(1+\eta)m_s$, for an arbitrary fixed $\eta>0$, paying each of the large prime-power levels of $d_a$ and with mass at least $m_s$ to pay the small demands. Its weight at any site is at most $\kappa=O_{\alpha,\eta}(\beta)$.

For use in counting the source multiplicities, the number of products at most $Y\le M$ of between one and $K$ prime powers at least $L_0$ is $O_\alpha(Y/\log M)$. For a fixed number of powers, sum over all but the last power. The reciprocal sum for a single power in $[L_0,M]$ is $O_\alpha(1)$ by the dyadic estimate used in (1), and the last power has $O_\alpha(Y/(\log M))$ choices after dividing by the other powers. Counting ordered products suffices for the upper bound. In particular $m_s=O_\alpha(X/\log M)$, using the distinct input quotients. For a prime $p$ and level $p^e$ needed in an unreserved product $d_a$, its demand in this class is $O_\alpha(X/(p^e\log M))$. Indeed, the input quotient contains some full power $p^f$ with $f\ge e$ together with at least the reserved power. Count the other powers by the product bound and sum $p^{-f}$ over $f\ge e$. A nonzero demand implies $X/p^e\ge L_0$. The lower rough count thus gives at least $c V X/p^e$ sites meeting this level.

## A small-cap fractional cover within a class

Give the large levels arbitrary nonnegative prices and let $W_p(e)$ sum the prices for levels at most $e$ of prime $p$. Put $W(x)=\sum_p W_p(v_p(x))$ and $S(x)=\sum_p\min(1,W_p(v_p(x)))$. We claim that

$$ \sum_{a:\,s(a)=s,\,a\,\mathrm{mixed}}(S(d_a)-1-\eta)_+
\ll_{\alpha,\eta}\beta\sum_{b\,\mathrm{rough}}(S(b)-1)_+, \tag{4} $$

where the target sum is over the selected block of quotients. Round each capped prime score down to a grid of step at most $\eta/K$, and write $S'$ for the resulting score. Then $(S(d_a)-1-\eta)_+\le(S'(d_a)-1)_+$ by the bound on the number of powers in $d_a$.

Fix $t\ge0$ and count inputs with $S'(d_a)>1+t$. Color the prime bases independently and uniformly with $K$ colors. For any qualifying input, the positive-price bases of $d_a$ have distinct colors with probability bounded below by a positive constant depending only on $K$. For any coloring, classify the inputs with distinct colors on those bases by the occupied colors and their positive rounded scores. There are only $O_{\alpha,\eta}(1)$ types. In a type, for each occupied color take the group of minimal powers at least $L_0$ of bases of that color that meet the specified score. Omit bases with no such power at most $M$. There is only one power per base in each group and the groups have disjoint bases.

The minimal powers corresponding to an input form a tuple satisfying (2) with $z=1$. Its product divides $d_a$, and the reserved power is at least each original full power. For a given tuple $\mathbf u$, the number of possible source inputs is at most

$$ C_\alpha\frac{X}{\log M\,\prod_i u_i}. $$

Indeed allow any full powers at least the minimal powers on their respective bases. The remaining cofactor is a product of between one and $K$ large powers because the reserved power remains. Apply the product count and sum the reciprocal geometric series for the allowed full powers. Distinctness of the original inputs of this class bounds their number by the number of resulting quotients. Summing over tuples bounds the type count by $C_\alpha X\mathcal H/\log M$.

By (3) the target has at least $c_{\alpha,K}V X\mathcal H$ rough sites divisible by one of these tuples. Every such site has score greater than $1+t$ because the type scores sum to more than $1+t$. The type count is therefore at most $O_\alpha(\beta)$ times the target count for $S>1+t$. Sum over types and average over the coloring to remove the distinct-color restriction. Integration proves (4).

Set $E=W-S$. The identity $(W-1)_+=(S-1)_++E$ holds pointwise. The excess $E$ is a nonnegative linear combination of prime-power indicators, so the level multiplicity bound and rough supply above give $\sum_a E(d_a)\le O_\alpha(\beta)\sum_b E(b)$. Take $\kappa=O_{\alpha,\eta}(\beta)$ large enough for this bound and (4). The level-cover linear program with site cap $\kappa$ is feasible by the individual level bounds, since the uniform selection of weight $\kappa$ meets them. Its dual objective for prices $W$ is

$$ \sum_a W(d_a)-\kappa\sum_b(W(b)-1)_+\le(1+\eta)m_s. $$

This proves the claimed mass bound. Increasing $\kappa$ by an $O_\alpha(\beta)$ amount if necessary, the rough supply has total capacity at least $m_s$ since $m_s\ll_\alpha X/\log M$. Pad the mass to $m_s$ if it is smaller. This pays all small-prime levels of the mixed inputs, since each of these sites has the same small part $s$.

## Combining the covers and rounding

Reflect a wholly negative interval and use zero if the interval contains it. The [near-quadratic theorem](NearQuadratic.md) covers $n\le\sqrt M$, so assume $n>\sqrt M$. The weights $y$ from the exact small-part classes are supported on disjoint sets of original sites. Together they have cap $\kappa$ and total mass at most $(1+\eta)n_m$, where $n_m$ is the number of mixed inputs. They pay all levels of the unreserved powers of those inputs. For the $n_s=n-n_m$ smooth inputs, the [smooth dual transfer](SmallPrimeDualTransfer.md) gives a level cover by weights $x$ of cap one and mass at most $(2+O_\delta(\beta)+o(1))n_s$. Its fractional argument applies also when $n_s$ stays bounded, since its estimates are uniform as $M\to\infty$.

Use $y+(1-\kappa)x$, which has cap one. The total mass is at most $(1+\eta)n_m+(2+O_\delta(\beta)+o(1))n_s$. For every prime power the level counts covered are at least all unreserved mixed demands and a fraction $1-\kappa$ of the smooth demands. Impose just these global level bounds and round up a minimum-mass vertex. Every retained prime base is at most $4n$. Indeed, a smooth base is at most $P<\sqrt M<n$ for small $\beta$, and an unreserved large base above $4n$ would have to occur together with a still larger reserved power, whose product with it exceeds $M$. There are $o(n)$ level rows, by the first-power bound $\pi(4n)=o(n)$ and the higher-power bound $O(\sqrt M/\log M)$. Thus rounding costs $o(n)$ sites.

For each prime, pair the requested unreserved powers in descending order with the selected site valuations in descending order, padding the lists with zeros as needed. Credit the smaller exponent of each pair. At level $e$ this pays the lesser of the requested count and the selected count. Thus the total logarithm of the unpaid portions from the unreserved claims is at most $\kappa n\log M$, by summing the level deficits with weights $\log p$. Keep the resulting partial powers as claims matched to distinct sites for each prime.

Augment these matchings to pay the $n_m$ reserved whole powers. The subsets of sites meeting powers of a given prime are nested, and the full original requirements at each level count distinct inputs, so all full demands admit matchings in $I$. The same holds when some claims remain truncated. Each augmentation adds at most one site, retaining the previous sites. Next, if an unpaid exponent portion from the unreserved claims exceeds $H=\lfloor M/(4n)\rfloor$ as a prime power, raise its truncated claim to the original exponent. Release its earlier match and augment for the stronger claim. This adds at most one site per raised claim, of which there are $O_\delta(\kappa n)$ since $\log H\ge(\delta-o(1))\log M$.

Merge the remaining unpaid prime powers while any pair has product at most $H$. The resulting factors are at most $H$ and, unless there is just one, their pairwise products exceed $H$. The sum of their logarithms is at most $\kappa n\log M$, so there are $O_\delta(\kappa n)+1$ factors. Put each on a fresh multiple. There are at least $4n$ candidates per factor and fewer than $4n$ sites used throughout for sufficiently small $\eta,\beta$. The count is bounded by

$$ (2+\eta+O_{\delta,\alpha,\eta}(\beta)+o(1))n. $$

Taking $\eta<\epsilon/2$ and then $\beta$ small enough proves the theorem. For a cutoff $M^{o(1)}$, each desired accuracy follows from a fixed sufficiently small $\beta$, and the same large-power hypothesis continues to hold for all sufficiently large $M$.
