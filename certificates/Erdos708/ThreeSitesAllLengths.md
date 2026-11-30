# Three sites per input at every interval length

For the Erdős–Surányi interval-product function,

$$g(n)\le (3+o(1))n.$$

The new ingredient is a counting comparison for arbitrary shifts, with error small relative to the interval length. Combined with the [two-site theorem at vanishing input density](SparseTwoSites.md), it gives an error small relative to the number of inputs at every interval length.

## Sifted quotients with two remaining primes

Let $Q$ be a prime cutoff. For some bases $p\le Q$, forbid divisibility by one power $p^{j_p}$ at each base. Write

$$ V=\prod_{p\text{ tested}}(1-p^{-j_p}). $$

Take $X=Q^u$, with $2+\delta\le u\le U$ for fixed $\delta>0$ and $U<\infty$. As $Q\to\infty$, the number of integers up to $X$ that pass these tests and have at least two prime factors larger than $Q$ is at most $(f(u)+o(1))XV$. Every interval of $X+O(1)$ consecutive integers has at least $(f(u)-o(1))XV$ integers passing the tests. The errors are uniform over the tests, shifts and this range of $u$. Here $f$ is the lower function of the dimension-one linear sieve.

For the initial count write each integer as $d z$, where $d$ contains exactly the prime factors at most $Q$, including multiplicity. Then $d$ passes the tests and $z$ is composite with every prime factor larger than $Q$. Write $Y=X/d=Q^v$. A nonempty contribution needs $v\ge2$. Buchstab's estimate for rough integers and the prime number theorem show that the number of eligible $z$ is at most

$$ \frac{Y}{\log Q}\left(\omega(v)-\frac1v+o(1)\right),\qquad 2\le v\le U. $$

Indeed, subtract one and the primes in $(Q,Y]$ from the count of $Q$-rough integers. The error is uniform on the displayed compact range. Including or excluding $Q$ itself in the rough-number estimate changes the normalized count by $o(1)$. [Buchstab’s estimate, Theorem 11](https://personal.science.psu.edu/rcv4/568s20/568chapter7.pdf)

At a forbidden power $p^{j_p}$ the Euler product for $d$ retains precisely the exponents from zero to $j_p-1$, and other bases up to $Q$ retain every exponent. Thus

$$ \sum_{d\text{ admissible and }Q\text{-smooth}}\frac1d
 = V\prod_{p\le Q}(1-1/p)^{-1}
 = (e^\gamma+o(1))V\log Q. $$

To compare the functions, let $F$ be the upper function of the linear sieve. The initial conditions for $1\le v\le2$ are $F(v)=2e^\gamma/v$, $f(v)=0$ and $\omega(v)=1/v$. The delay equations then give $F(v)+f(v)=2e^\gamma\omega(v)$ for $v\ge1$. For $v>2$ they give

$$ \frac{d}{dv}\bigl(v(F(v)-f(v))\bigr)=-(F(v-1)-f(v-1))\le0. $$

Since $v(F-f)=2e^\gamma$ initially and $f$ is nondecreasing, this proves

$$e^\gamma(\omega(v)-1/v)\le f(v)\le f(u)\qquad(2\le v\le u).$$

Substitution into the preceding sum proves the initial upper bound.

For the interval lower bound, index each squarefree family of forbidden tests by the product $d'$ of their **prime bases**. The density of their intersection is $g(d')=\prod_{p\mid d'}p^{-j_p}$. Its actual count is $Xg(d')+O(1)$, as this intersection is one divisibility condition. The sieve therefore applies to the product of the bases of all tests failed by a site. Its dimension condition follows from $g(p)\le1/p$ and Mertens' estimate. At level $D=X/(\log Q)^4$ the sum of the absolute remainders is $O(D)=o(XV)$, since $V\gg1/\log Q$. The parameter $\log D/\log Q$ is $u-o(1)$. The lower sieve gives the claimed count by continuity, and $f(u)\ge f(2+\delta)>0$ permits relative comparison of the two counts. The same sieve gives initial upper and shifted lower bounds with coefficients $F(U)$ and $f(U)$, up to $o(1)$, for *all* $X\ge Q^U$ by taking level $Q^U/(\log Q)^4$. The ratio $F(U)/f(U)$ tends to one as $U\to\infty$. [Iwaniec, *Rosser’s sieve*](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/en/publishing-house/journals-and-series/acta-arithmetica/all/36/2/102606/rosser-s-sieve)

## Applying the comparison to prime scores

Give each prime a nondecreasing score $f_p(e)\in[0,1]$ for its exponent, with $f_p(0)=0$. Delete increases at powers greater than $M$, which preserves source scores and may only decrease target scores. Write $S(a)=\sum_p f_p(v_p(a))$ and let $I$ be a positive interval of $M$ integers. We claim uniformly over the scores and the shift that

$$\sum_{a=1}^M(S(a)-3)_+\le\sum_{b\in I}(S(b)-1)_++o(M). \tag{1}$$

Let $h$ be the sum of all score increments divided by their activation powers. If $h\ge H=11/10$, scale to mass $H$ and call the new score $S_0$. Its initial mean is at least $H-\pi(M)/M$. For component scores in $[0,1]$, $(S_0-3)_+$ is at most the fourth elementary symmetric polynomial in those scores. The difference is separately concave, so it suffices to check the inequality on Boolean inputs, where $(j-3)_+\le\binom j4$. Expanding into increments on four distinct prime bases bounds its mean by $H^4/24$. Thus the mean of $\min(S,3)$ exceeds one for large $M$, since $H-H^4/24>1$. Every interval contains at least the initial multiple count of every prime power, so its sum of $S$ is at least the initial sum. This proves (1) in this case. This high-mass reduction also appears at other thresholds in [Tripodo's coefficient-six proof](https://hexagonmath.org/pdf/2611.01306v1).

Henceforth $h<H$. Fix $t\ge0$ and a source with $S(a)>3+t$. List the bases with positive scores in increasing **prime-base** order and stop at the first prefix whose sum exceeds $1+t$. Record the exact full prime powers of the prefix, with product $P$ and largest base $Q$. Its total score is at most $2+t$, so at least two additional distinct bases greater than $Q$ divide the cofactor. Put $X=M/P$. All sources with that label lie in $P$ times the initial quotients up to $X$ passing the following tests. For each selected base forbid the base itself in the quotient, thereby fixing the exponent. At every unselected base up to $Q$ with a nonzero profile forbid its first activating power. These tests ensure precisely that the recorded bases are the exact prefix at the fixed threshold. Therefore the target multiples of $P$ passing the same tests have score greater than $1+t$, and their sets are disjoint for distinct labels. The interval of quotients contains $X+O(1)$ integers.

Take a large fixed $U>3$. For $u=\log X/\log Q\ge U$ and large $Q$, the unrestricted sifted upper and lower bounds above compare the initial and target counts with ratio $F(U)/f(U)+o(1)$. More explicitly, for any fixed tolerance one first chooses $U$ and then a fixed lower cutoff $Q_0$ so this ratio is within the tolerance of one. For $Q<Q_0$, finite inclusion-exclusion gives $XV+O_{Q_0}(1)$ on either interval. Since $V$ is bounded below in terms of $Q_0$, this also gives the desired ratio for $X$ sufficiently large. Labels with both $Q$ and $X$ bounded have only a fixed number of possible bases and at most $O_{Q_0}((1+\log M)^{\pi(Q_0)})$ exponent lists, hence contribute $o(M)$ sources uniformly in $t$.

For $u\le U$ first discard sources with $Q<M^\beta$, for a small fixed $\beta>0$. Every prime factor of $P$ is then at most $M^\beta$, and the entire cofactor is at most $Q^U$. All these sources are $M^{\beta U}$-smooth, irrespective of the threshold. Their number is $O(\beta U M)+o(M)$. Indeed, summing the logarithm of the smooth part of integers through $M$ gives at most $M\sum_{p\le M^{\beta U}}(\log p)/(p-1)=O(\beta U M\log M)$; a smooth integer larger than $\sqrt M$ contributes at least $(\log M)/2$.

If $Q\ge M^\beta$ and $2\le u<2+\delta$, two distinct primes $r<s$ greater than $Q$ divide the cofactor. Thus $s\le Q^{1+\delta}\le r^{1+\delta}$. The number of initial integers with any such pair is at most

$$ M\sum_{M^\beta<r\le M\atop r\text{ prime}}\frac1r
          \sum_{r<s\le r^{1+\delta}\atop s\text{ prime}}\frac1s
 =O_\beta(\delta M)+o(M) $$

by the uniform Mertens estimates on this range. No label has $u<2$. On every remaining label the two-prime quotient comparison applies with $Q\ge M^\beta$ and $2+\delta\le u\le U$. The initial count is at most $1+o(1)$ times the target count. Summing the disjoint target cells proves the comparison of the two threshold counts, with multiplicative error arbitrarily close to one and additive errors just estimated.

For the integration first fix a height $B$. The initial second moment satisfies $M^{-1}\sum_{a\le M} S(a)^2\le h+h^2$, by the unit cap on the individual squares and multiple counts on distinct bases. Hence integrating the initial count over $t>B$ costs at most $(H+H^2)M/B$. Up to height $B$ the additive errors are multiplied by at most $B$ and the total target count per threshold is at most $M$. For a prescribed error in (1), choose successively $B$ large, the sieve ratio sufficiently close to one, $\beta$ small for the smooth-source error, and $\delta$ small for the close-prime error. With every parameter fixed let $M\to\infty$. This proves (1).

## Distinct sites and all interval lengths

For positive input density bounded below, use the fractional covering program on all primes up to $M$, with each site of the interval having capacity one and each prime requiring its total input valuation. Target exponents may be truncated at the largest exponent allowed by $M$ at that prime. Full selection is feasible by prime-power multiple counts. For nonnegative dual prices, the valuation weight is $W=S+E$, where $S$ caps each prime contribution at one. The excess $E$ is a nonnegative combination of prime-power indicators, and $(W-1)_+=(S-1)_++E$. Its aggregate on the target is at least its aggregate on the inputs. Equation (1) therefore bounds the dual objective by $3n+o(M)$. An optimal primal vertex has at most $\pi(M)$ fractional entries, by the rank of the prime rows. Rounding up yields a set of at most $3n+o(n)$ distinct sites in this density regime.

If $n/M\to0$ the sparse theorem gives $(2+o(1))n$ sites. Any sequence violating the three-site bound would have a subsequence in one of these two regimes. Wholly negative intervals reflect to positive ones, and an interval containing zero has a one-site cover. This proves the claimed unrestricted bound.
