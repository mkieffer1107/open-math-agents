# A finite obstruction to exact prime occurrence transfer

Let $N=262145$ and let $P$ be the primes at most $N$. There is an interval of $N$ consecutive positive integers in which fewer integers have a prime divisor from $P$ than have at least two distinct prime divisors from $P$ in $[1,N]$.

Take the set of offsets

$$
S=\{-1,1\}\;\cup\;\{\pm q : q\text{ prime},\ 5051<q\le131072\}.
$$

The set lies in the integer interval $[-131072,131072]$ and has 23,152 offsets. For every prime $p$ it omits a residue class modulo $p$. The [verifier](prime_sieve_obstruction.py) checks that claim for the primes at most $|S|$, and larger primes have more residue classes than there are offsets. Choose an omitted residue class $r_p$ for each $p\in P$. By the Chinese remainder theorem, there are arbitrarily large integers $x$ with $x\equiv-r_p\pmod p$ for every $p\in P$. Then every $x+s$ with $s\in S$ is coprime to all primes in $P$.

In the initial interval, the integers other than those with at least two distinct prime divisors are one and the prime powers. There are 23,151 such integers. The translated interval therefore has at least one fewer site with a prime divisor in $P$ than the initial interval has sites with at least two distinct prime divisors.

This finite example uses the method of Hensley and Richards, who proved an asymptotic deficit of order at least $N/\log^2 N$ for this exact comparison. The [large-activation hinge proof](LargePrimeHinge.md) uses the comparison only for its restricted prime-power profiles. [Hensley and Richards, Section 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa25/aa2548.pdf)
