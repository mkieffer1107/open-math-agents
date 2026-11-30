# A coefficient-two bound for inputs with large prime factors

Fix $\alpha>1/(2e+1)$. For all sufficiently large $M$, suppose $A\subseteq\{2,\ldots,M\}$ has $n$ elements and each prime dividing an input is greater than $M^\alpha$. Every interval $I$ of $M$ consecutive integers then satisfies

$$
\tau(A,I)\le2n+\pi(4n).
$$

There is no restriction on the ratios among the input primes. The proof gives an exact coefficient-two hinge inequality for a wider class of prime-power profiles. The telescoping and the final transfer to actual sites use earlier methods of Bergström and Tripodo. [Bergström's telescoping paper](https://doi.org/10.5281/zenodo.24366998) · [Tripodo's transfer, Section 4](https://hexagonmath.org/pdf/2611.01306v1)

## Divisibility weights

For each of finitely many primes $p$, let $f_p$ be a nondecreasing function from the nonnegative integers to $[0,1]$, with $f_p(0)=0$. Its first activation is $p^{j_p}$, where $j_p$ is the least positive integer with $f_p(j_p)>0$. Omit profiles that are identically zero. Set

$$
S(m)=\sum_p f_p(v_p(m)).
$$

Suppose each first activation exceeds $M^\alpha$. For every positive interval $I$ of length $M$ we prove

$$
\sum_{m=1}^M(S(m)-2)_+\le\sum_{b\in I}(S(b)-1)_+.
$$

For a prime $p$ in the sum write $S_{<p}$ for the contribution of bases smaller than $p$. At a positive integer $m$, adding $f_p(v_p(m))$ to $S_{<p}(m)$ changes its excess above $t$ by

$$
\int_0^1 \mathbf 1_{\{f_p(v_p(m))>u\}}\mathbf 1_{\{S_{<p}(m)>t-u\}}\,du.
$$

The first condition at a fixed $u$ is divisibility by some power $p^a$ with $a\ge j_p$, or it is impossible. Terms with an impossible condition give zero. On the multiples of $p^a$, division by $p^a$ preserves all the weights in $S_{<p}$. The initial interval becomes $[1,N]$, where $N=\lfloor M/p^a\rfloor$, and the translated quotient interval contains $N$ consecutive integers. Put $\lambda=1-u$. It suffices to show that the number of initial quotients with weight $S_{<p}>\lambda+1$ is at most the number of translated quotients with weight $S_{<p}>\lambda$.

## Counting the first crossing of the threshold

Take an initial quotient with $S_{<p}>\lambda+1$. List the active full prime powers $r^{v_r(m)}$ in increasing numerical order. Take the shortest initial segment whose total weight exceeds $\lambda$. Let $C$ be the set of prime bases in this segment, let $d$ be the product of their full powers and let $q$ be the largest power in it. The segment has weight at most $\lambda+1$, so some later active full power exceeds $q$. Thus $\ell=\lfloor N/d\rfloor>q$ for any segment that arises. The exact valuations on the bases in $C$ are part of the segment's specification.

Write $L=M^\alpha$. All listed powers exceed $L$, so $|C|\le1/\alpha$ and $\ell>q>L$. On dividing the multiples of $d$ by $d$, the quotient must be coprime to every base in $C$ to preserve the specified valuations. The translated interval provides a consecutive block of at least $\ell$ such quotients before this coprimality test, and we use a subinterval of length $\ell$. In an interval of $\ell$ quotients, the coprime ones number

$$
V_C\ell+O(2^{|C|}),\qquad V_C=\prod_{r\in C}(1-1/r),
$$

by inclusion-exclusion. If we further require divisibility by a power $v$ of a prime outside $C$, the count is $V_C\ell/v+O(2^{|C|})$ by the same argument.

For each other base $r<p$, let $v_r$ be its first activation, and let $v'_r$ be its least active power strictly exceeding $q$. To count translated quotients for this segment, require the exact valuations in $C$ and exclude divisibility by every $v_r\le q$ with $r\notin C$. This guarantees that no unlisted active full power enters before the first crossing. The resulting sets of sites are disjoint across segments, since a site has only one first crossing and one collection of exact valuations there. Their count for the given segment is at least

$$
V_C\ell\left(1-\sum_{r\notin C,\ v_r\le q}\frac1{v_r}\right)-O_\alpha(1+\pi(\ell)).
$$

Each initial quotient assigned to this segment has a later active power exceeding $q$, with base outside $C$. Their count is at most

$$
V_C\ell\sum_{r\notin C,\ v'_r\le\ell}\frac1{v'_r}+O_\alpha(\pi(\ell)).
$$

Both counts use only the bases below $p$. The error is $o_\alpha(V_C\ell)$ uniformly, since $V_C\ge2^{-1/\alpha}$ and $\ell>L\to\infty$.

The first powers in the two reciprocal sums are disjoint. Each is a prime greater than $L$, at most $\ell$, and below $p$. Because $d>L$ and $p^a\ge p$,

$$
\min(p,\ell)\le\min\left(p,\frac{M}{pL}\right)\le\sqrt{M/L}.
$$

The reciprocal sum of all higher powers exceeding $L$ is $O(L^{-1/2})$. For bases exceeding $\sqrt L$ this follows by summing their reciprocal squares and the geometric tails. For bases at most $\sqrt L$ each contributes a tail at most $2/L$. Therefore the combined reciprocal sum is at most

$$
\sum_{L<r\le\sqrt{M/L}}\frac1r+O(L^{-1/2})
=\log\frac{1-\alpha}{2\alpha}+o(1)<1
$$

by Mertens' theorem for primes. We can assume $\alpha<1/3$, since for larger $\alpha$ one may apply the result with a smaller exponent. The strict margin pays the uniform error terms. Thus each segment has at least as many translated sites as initial assignments. Summation proves the required quotient comparison at every $u$, and integrating the telescoping identity proves the hinge inequality.

## From the hinge to a cover

For a nonnegative prime price $z_p$ use additive weights $W(b)=\sum_p z_pv_p(b)$, and split them as $W=S+E$ with $S=\sum_p\min(1,z_pv_p)$ and $E=\sum_p(z_pv_p-1)_+$. On primes greater than $M^\alpha$ the capped profiles meet the first-activation condition. Multiple counts give $\sum_{b\in I}E(b)\ge\sum_{m\le M}E(m)$, since $E$ is a nonnegative combination of prime-power divisibility indicators. Also $(W-2)_+\le(S-2)_++E$ and $(W-1)_+=(S-1)_++E$. The latter equality uses $S\ge1$ whenever $E>0$. The same hinge bound follows for $W$.

Let $F\subseteq A$ be the inputs whose prime factors are at most $4n$, and let $r=n-|F|$. Minimize $\sum_{b\in I} x_b$ under $0\le x_b\le1$ and the additive valuation constraints for $\prod F$. The program is feasible because $\prod F$ divides $M!$, which divides $\prod I$. Its dual objective for nonnegative prices is

$$
\sum_{a\in F}W(a)-\sum_{b\in I}(W(b)-1)_+\le2|F|
$$

by the hinge and distinctness of $F$. An optimal vertex has at most $\pi(4n)$ fractional coordinates. If more were fractional, a nonzero perturbation on those coordinates would preserve all the valuation constraints in both directions. Rounding up gives a cover of $F$ with at most $2|F|+\pi(4n)$ sites.

For each removed input choose one whole prime-power factor on a base above $4n$. For a fixed prime, sort the requested powers in decreasing order. The first $j$ requests came from $j$ distinct inputs divisible by the $j$th power, so the interval has at least $j$ sites for that power. Select distinct multiples within each prime in this order. The selections for different primes can overlap, and they can overlap the cover of $F$ because these primes are outside its support. They use at most $r$ additional sites. Each remaining nonunit cofactor is less than $M/(4n)$, so it has at least $4n$ multiples in $I$. As $2n+\pi(4n)\le4n$, each such cofactor can be added on a fresh site. The total is at most $2|F|+\pi(4n)+2r=2n+\pi(4n)$. Intervals containing zero have a one-site cover, and wholly negative intervals reflect to positive intervals.

## A limitation of the intermediate comparison

For all primes up to $N$ with unit weights and $\lambda=0$, the initial quotients with weight exceeding one are exactly the integers in $[1,N]$ other than one and prime powers. Hensley and Richards proved that some length-$N$ intervals contain at least $\pi(N)+(\log 2-o(1))N/\log^2 N$ integers coprime to all primes at most $N$. Prime powers of exponent at least two contribute $O(\sqrt N\log N)$ initial integers. Hence the unrestricted exact comparison of these threshold counts fails by order at least $N/\log^2 N$. [Hensley and Richards, Section 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa25/aa2548.pdf)
