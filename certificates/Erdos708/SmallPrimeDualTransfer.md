# Interval covers for polynomially small prime factors

Fix $0<\delta<1$. There is a constant $C_\delta$ such that, for all sufficiently small fixed $\beta>0$, the following holds as $n\to\infty$. If $A$ is a set of $n$ distinct integers in $[2,M]$, if $n\le M^{1-\delta}$, and if every prime factor of an input is at most $M^\beta$, then every interval $I$ of $M$ consecutive integers has a product cover of size at most

$$ (2+C_\delta\beta+o(1))n. $$

The error is uniform in $A$ and the shift for fixed $\delta,\beta$. More generally, fix $\alpha>0$. For each input take the product of its full prime powers on bases above $M^\beta$. The bound $(2+O_{\delta,\alpha}(\beta)+o(1))n$ holds if each such product is one, is a single prime power at least $M^\alpha$, or belongs to $[M^\alpha,M^{\delta/2}]$. The proof transfers unions of multiples with smooth moduli. A bounded dual penalty lets us shorten the witnesses for these unions. [Relative transfer for divisor-closed sets](NearQuadratic.md) · [Capped additive weights and linear programming](LargePrimeHinge.md)

## Relative transfer at a polynomial cutoff

Let $\gamma>0$ be fixed, $P=M^\beta$, and $0<\beta\le\gamma/16$. Uniformly for $M^\gamma/2\le\ell\le M$, let $\mathcal D$ be a divisor-closed set of $P$-smooth integers. Put

$$ V=\prod_{p\le P}(1-1/p),\qquad \mu=V\sum_{d\in\mathcal D}1/d,\qquad S_{\mathcal D}=\{v:s_P(v)\in\mathcal D\}, $$

where $s_P(v)$ is the largest $P$-smooth divisor of $v$. The [divisor-closed estimates](NearQuadratic.md) give, for any interval $J$ of $\ell$ positive integers,

$$
|J\cap S_{\mathcal D}|\ge (1-O(\beta/\gamma)-o(1))\ell\mu,
\qquad
|[1,\ell]\cap S_{\mathcal D}|\le (1+O(\beta/\gamma)+o(1))\ell\mu. \tag{1}
$$

Here the constants in $O(\beta/\gamma)$ are absolute. In the model tail and the initial-interval tail, the proofs give an error $O(\log(2P)/\log\ell)$ by truncating the smooth part at $\ell^{1/4}$. The term $O(P\sqrt\ell)$ in the initial logarithmic moment is $o(\ell\mu)$ since $P\le\ell^{1/8}$ for large $M$ and nonempty $\mathcal D$ has $\mu\ge V$. In the count of each exact smooth part $d\le\ell^{1/4}$, the quotient length is $X=\ell/d+O(1)\gg\ell^{3/4}$. The fundamental lemma gives relative error $O(u^{-u/2})=O(\beta/\gamma)$ with $u=\log X/\log P\ge\gamma/(2\beta)$. Its absolute remainder is $o(XV)$ uniformly in this range. An empty $\mathcal D$ gives zero on both sides. [Fundamental lemma for intervals, Theorem 1.4.2](https://dms.umontreal.ca/~andrew/PDF/Book.To1.4.pdf)

Let $\mathcal F$ be any set of $P$-smooth moduli at most $M^{1-\gamma}$, and let $U_J(\mathcal F)$ be the union of their multiples in $J$. Order $\mathcal F$ and assign each site to the first modulus dividing it. In the cell for $d$, divide by $d$. The quotients avoid the integers $e/\gcd(d,e)$ for preceding moduli $e$. This is a divisor-closed condition on their $P$-smooth parts. The initial quotient interval has length $\ell=\lfloor M/d\rfloor\ge M^\gamma/2$. The shifted quotient interval contains a block of that length. Applying (1) and summing the disjoint cells gives

$$ |U_I(\mathcal F)|\ge(1-O(\beta/\gamma)-o(1))|U_{[1,M]}(\mathcal F)|. \tag{2} $$

This relative bound is independent of the number of moduli in $\mathcal F$.

## Shortening a witness for a capped score

For each prime $p$ let $W_p$ be a nondecreasing nonnegative function of the exponent, with $W_p(0)=0$ and with only finitely many nonzero profiles. Put $S(v)=\sum_p\min(1,W_p(v_p(v)))$ and $L=\sum_{b\in I}(S(b)-1)_+$. It suffices to consider $L\le n\log_2 M$, since $\sum_{a\in A}S(a)\le n\log_2 M$. Set $H=M^{\delta/2}$. For every integer $d\le H$, monotonicity under divisibility and the at least $\lfloor M/d\rfloor$ multiples of $d$ in $I$ show that

$$ S(d)\le 1+\frac{L}{\lfloor M/d\rfloor}\le 1+2M^{-\delta/2}\log_2 M. $$

For sufficiently large $M$ the last expression is at most two. For each $a\le M$, isolate the full prime powers above $H$ and merge the remaining powers while a pair has product at most $H$. There are at most $2/\delta$ isolated powers. If there are $k\ge2$ remaining parts, their pairwise products exceed $H$, so their product exceeds $H^{k/2}$ and $k\le4/\delta$. The same upper bound holds when $k\le1$. The score on each isolated power is at most one and the score on each merged part is at most two. The parts have disjoint prime bases, so $S(a)\le B_\delta=\lceil12/\delta\rceil$ uniformly for all $a\le M$.

Put $\rho=2M^{-\delta/2}\log_2 M$ and choose $\gamma=\min(\alpha,1/(8(B_\delta+1)))$ in the mixed case, or $\gamma=1/(8(B_\delta+1))$ in the smooth case. If a smooth $a$ exceeds $M^{1-\gamma}$ and a full prime power dividing it is at least $M^\gamma$, discarding that power costs at most one unit of score and leaves a divisor at most $M^{1-\gamma}$. Otherwise group its full powers into blocks, closing a block as soon as its product reaches $M^\gamma$. Each closed block has product less than $M^{2\gamma}$ and the remainder has product less than $M^\gamma$. If $a>M^{1-\gamma}$, there are more than $1/(2\gamma)-1>B_\delta$ closed blocks. At least one block has score at most one because their scores sum to at most $B_\delta$. Discard that block. A smooth $a\le M^{1-\gamma}$ is already short enough.

In the mixed case, the whole part on prime bases above $P$ has score at most $1+\rho$, either by the single-prime cap or by the bound for $d\le H$. Its product is at least $M^\alpha$, so discarding it leaves a smooth divisor at most $M^{1-\gamma}$. Thus every qualifying input has a smooth divisor of this size with score at least $S(a)-1-\rho$.

For each qualifying input we may also work with a divisor $a^*\mid a$ that retains a subset of its full prime powers and meets the same support condition. The shortening argument then applies to $a^*$. For $F\subseteq A$ and each real $t\ge0$, apply (2) to all smooth $d\le M^{1-\gamma}$ with $S(d)>1+t$. The initial union contains every original $a\in F$ for which $S(a^*)>2+\rho+t$, since the smooth witness divides $a^*$. The shifted union contains only sites with $S(b)>1+t$. Consequently, for a uniform $\theta=O(\beta/\gamma)+o(1)$,

$$ |\{b\in I:S(b)>1+t\}|\ge (1-\theta)|\{a\in F:S(a^*)>2+\rho+t\}|. $$

Integrating this inequality and using $S(a^*)\le B_\delta$ yields

$$ \sum_{a\in F}S(a^*)-L\le (2+\rho)|F|+\theta B_\delta n. \tag{3} $$

This also holds in the case $L>n\log_2 M$ disposed of above.

## Paying the prime powers

An interval containing zero has a one-site cover, and a wholly negative interval can be reflected. If $n\le\sqrt M$, the [near-quadratic theorem](NearQuadratic.md) gives $2n+o(n)$ for the original inputs. Assume $n>\sqrt M$ and $I$ is positive. Choose $F$ to consist of the inputs whose retained divisors $a^*$ have all prime bases at most $4n$, and set $r=n-|F|$. The program for $F$ minimizes $\sum_b x_b$ with $0\le x_b\le1$. For each prime-power level $p^k$ ask for weight at least $|\{a\in F:p^k\mid a^*\}|$ on its multiples in $I$. The full interval meets these constraints by distinctness of the original inputs.

For nonnegative dual level prices $z_{p,k}$ write $W_p(e)=\sum_{k\le e}z_{p,k}$ and $W(b)=\sum_p W_p(v_p(b))$. With $E=W-S$ one has $(W-1)_+=(S-1)_++E$. Also $E$ is a nonnegative linear combination of prime-power divisibility indicators. It follows that $\sum_{b\in I}E(b)\ge\sum_{a\in F}E(a)\ge\sum_{a\in F}E(a^*)$. The dual objective is bounded by (3). Round up an optimum vertex. There are at most $\pi(4n)$ first-power rows, and the number of higher-power rows is at most $\pi(\sqrt M)+\pi(M^{1/3})\log_2 M=O(\sqrt M/\log M)$. Thus the number of potentially fractional coordinates is $o(n)$.

The rounded level bounds give a matching of the retained whole powers for each prime to distinct selected sites. Indeed the sets of multiples of the successive powers are nested, and each level has at least as many sites as the number of requests at that level or above. For each of the $r$ excluded inputs take a full prime power of the original input on a base above $4n$. Match these powers to distinct multiples for each prime in the same way using the full interval, since these bases occur in none of the retained requests from $F$. This adds at most $r$ sites. Each remaining cofactor of an excluded input is less than $M/(4n)$, so place it on a fresh multiple. The number of sites used through this step is at most $2n+(\rho+\theta B_\delta)n+o(n)<4n$ for sufficiently small $\beta$. When $a^*=a$ for all inputs, this proves both bounds.

The same argument allows discarded powers whose total logarithm satisfies $\sum_{a\in A}\log(a/a^*)\le\varepsilon n\log M$. Set $K=\lfloor M/(4n)\rfloor$, so $\log K\ge(\delta-o(1))\log M$. For the remaining discarded powers greater than $K$, extend the existing matchings in the full interval. Such an extension exists at each prime by the distinct original inputs and nested neighborhoods. Each added claim requires at most one extra selected site by following an augmenting path and retaining the previously selected sites. There are $O_\delta(\varepsilon n)$ such claims. Merge the discarded powers at most $K$ while some pair has product at most $K$. If more than one merged factor remains, their pairwise products exceed $K$, so their number is at most twice their total logarithm divided by $\log K$. Place each of these $O_\delta(\varepsilon n)+1$ factors on a fresh multiple. There are at least $4n$ candidates for each, and for sufficiently small $\beta,\varepsilon$ fewer than $4n$ sites are used. This gives the bound $(2+O_{\delta,\alpha}(\beta+\varepsilon)+o(1))n$ under the support condition on the retained divisors.
