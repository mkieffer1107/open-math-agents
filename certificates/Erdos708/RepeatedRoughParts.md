# Interval covers with few distinct large-prime parts

For every $\varepsilon>0$ there are fixed $\beta,\lambda>0$ with the following property. In a set $A$ of $n$ distinct positive integers at most $M$, let $r(a)$ be the largest divisor of $a$ supported on prime bases above $M^\beta$. If the set of these divisors has size at most $M^\lambda$, then every length-$M$ interval has a cover of cost at most $(2+\varepsilon+o(1))n$, uniformly as $n\to\infty$. There is no restriction on $M/n$. In particular the allowed number of distinct parts is any $M^{o(1)}$. A support of $M^{o(1)}$ primes above the cutoff also suffices, since a part has at most $1/\beta$ prime factors with multiplicity.

## Making the quotient domains disjoint

An interval containing zero has a one-site cover, and a negative interval can be reflected. The [near-quadratic theorem](NearQuadratic.md) handles $n\le\sqrt M$. Suppose $n>\sqrt M$ and the interval is positive. Set $P=M^\beta$ and let $R$ denote the number of different parts $r(a)$.

For each part $r$, let $Y=M/r$. Its inputs have distinct $P$-smooth cofactors at most $Y$. Discard temporarily the inputs in groups with $Y<M^{1/4}$, and those whose smooth cofactor has some full power greater than $Y^{7/8}$. The first step discards at most $RM^{1/4}$ inputs. For the second, each base $p\le P$ contributes at most $Y^{1/8}$ distinct cofactors in each group, by looking at the least power of $p$ exceeding $Y^{7/8}$. Thus the total discarded is at most $R(M^{1/4}+P M^{1/8})=o(n/\log M)$ for small enough $\lambda,\beta$.

Order the remaining groups by decreasing $r$. For each $r$, take a block of $\lfloor Y\rfloor$ quotients of multiples of $r$ in the target interval. Exclude those quotients whose original sites are multiples of any earlier part $r'$. The surviving domains are disjoint as sets of original sites. An exclusion asks that the quotient avoid $r'/\gcd(r,r')$, a modulus greater than $P$ on large prime bases. It is greater than one since $r'>r$. For a smooth modulus $d$ these exclusions remove at most

$$ R\left(\frac{Y}{dP}+1\right) \tag{1} $$

sites from the multiples of $d$ in the quotient block, since $d$ is coprime to each exclusion modulus.

## Smooth covers on the surviving domains

Let $m_r$ be the retained group size. Use the fractional valuation program of the [uniform smooth theorem](SmoothCoversAllLengths.md), with the quotient levels truncated at powers at most $Y^{7/8}$ and all demands multiplied by a common $1-\xi$. Choose $\beta$ sufficiently small in terms of $\varepsilon$, and then $\lambda$ sufficiently small in terms of $\beta,\varepsilon$. From (1), every active valuation level has at least $(1-\xi)\lfloor Y/d\rfloor$ sites for a $\xi=M^{-c}$ with $c>0$ fixed, uniformly in the groups. Here $Y/d\ge Y^{1/8}\ge M^{1/32}$ and $R\le M^\lambda$. This includes the total site count by taking $d=1$.

The dual argument for smooth inputs also applies to these reduced domains. The uncapped excess is a nonnegative combination of active levels and is supplied to the common factor $1-\xi$. In the high reciprocal mass case, the capped profile has initial average truncated at two above $1+1/40$ for all sufficiently large $M$, by the estimate in the uniform smooth theorem with ambient length $Y$. The available target score is at least $1-\xi$ times the initial score by the level counts. Subtracting at most $\lfloor Y\rfloor$ for the target hinge therefore still pays at least $1-\xi$ times the initial excess above two.

In the bounded reciprocal mass case use the same two smooth-witness arguments as in the uniform smooth theorem. In a first-divisor cell of quotient length $\ell=\lfloor Y/d\rfloor$, the model downward-set measure is at least $V(P)\gg1/\log M$ whenever the set is nonempty. The target cell loses at most (1) sites. Each witness modulus is at most $Y^{1-\gamma}$ for some fixed $\gamma>0$ chosen in that proof, so $\ell\ge M^{\gamma/4}/2$. Taking $\lambda<\min(\beta,\gamma/4)/2$ ensures a relative loss $o(1)$ in every witness cell, uniformly. The choice of small $\beta$ also keeps the sieve error small, since $\log P/\log Y\le4\beta$. The high-score and moderate-score inequalities of that proof hold with this additional $o(1)$ in the relative errors. Thus the smooth valuation program on the surviving domain has cost at most $(2+\varepsilon+o(1))m_r$. Its demand scale $1-\xi$ can only decrease the capped source term in the bounded-mass argument.

Pad each fractional solution to mass at least $(1-\xi)m_r$ when needed. This stays within the bound and the available capacity, because $m_r\le\lfloor Y\rfloor$ by distinctness. Every padded site is an original multiple of $r$, so the group solution pays at least $1-\xi$ times its rough valuation demands as well as its smooth demands.

## Global rounding and repair

Combine the disjoint-domain solutions. Use them to certify feasibility at the same mass for a global program with only the scaled valuation demands of the retained inputs. Its number of rows is at most $\pi(P)+R/\beta=o(n)$. This counts all small prime bases and all prime bases in the $R$ parts above the cutoff. Rounding an optimum vertex upwards therefore adds $o(n)$ sites.

The total missing valuation, summed over primes, is at most $\xi n\log_2 M+o(n)=o(n)$. The second term bounds the demands of the temporarily discarded inputs. Whenever a prime still has deficient valuation, there is a multiple of that prime outside the selected set because the whole interval product is divisible by $M!$. Adjoin one such site, and repeat. The repair costs at most the missing valuation and works at every density. The final size is $(2+\varepsilon+o(1))n$.
