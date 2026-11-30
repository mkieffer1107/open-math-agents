# A common factor of the divisor sum that excludes odd weird multiples

Let $m$ be an odd deficient integer with $s=\sigma(m)$ divisible by four. Put $h=\gcd(m,s)$ and $T=s-m$. Let $P_m$ be the subset sums of its proper divisors, including zero. Suppose $[B,T-B]\subseteq P_m$ for an integer $0\le B\le T/2$, and the consecutive elements of $P_m$ between zero and $B$ have gaps at most an integer $G\ge1$. Suppose also that $P_m$ contains every nonnegative integer less than $B$ congruent to $2h$ modulo $4h$.

If $r$ is a nonnegative integer such that

$$G r m+2Bh\le hT,\qquad m+2B\le4T,$$

then no multiple $m\prod_{i=1}^j p_i^{a_i}$ with $j\le r$ distinct new odd primes and $a_i\ge1$ is weird. There is no lower bound on the new primes apart from coprimality with $m$. The criterion uses the divisor-sum band propagation of the earlier seven-base exclusion. [Earlier prime-power bands](Erdos470OmegaTenSeven.md)

## Why the same bound survives each new prime

Suppose the proposed extension is abundant. Adjoin the new prime powers in increasing order of their bases. If a proper prefix is already perfect or pseudoperfect, all its multiples are pseudoperfect. It is enough to show that the first nondeficient prefix is perfect or pseudoperfect. Consider a deficient prefix $x$ just before adjoining a new prime $p$, and write $s_x=\sigma(x)$, $T_x=s_x-x$, $D_x=2x-s_x$. The integer $x/h$ is odd and $s_x/h$ is divisible by four, by multiplicativity and the definition of $h$. Hence $D_x\equiv2h\pmod{4h}$ and $D_x\ge2h$.

If $b\le r$ prime bases remain, then each remaining Euler factor is strictly less than $p/(p-1)$. Abundance of the full product gives $s_x/x>2(1-1/p)^b\ge2-2b/p$, so $pD_x<2bx$ and $p<rx/h$. Also $T_x/x\ge T/m$, since adjoining fresh prime powers increases the divisor-sum ratio. As $x\ge m$, the two hypotheses imply

$$Gp+2B\le T_x+1,\qquad x+2B\le(p+1)T_x+1.$$

Assume the proper sums of $x$ have the same central band, lower gaps and small attainable values as required at $m$. Complementation about $T_x$ bounds the upper gaps too. For the successive powers $xp^a$, the proper divisors consist of the proper divisors of $x$, their remaining unscaled divisor $x$, and $p$ times the proper divisors of $xp^{a-1}$. These are disjoint sets. For each attainable proper sum $y$ at exponent $a-1$, the interval $py+[B,T_x-B]$ is attainable at exponent $a$. Consecutive intervals overlap or touch by the first inequality. Their union covers $[B,pT_{xp^{a-1}}+T_x-B]$. The second inequality allows this interval to join its translate by $x$, since $T_{xp^{a-1}}\ge T_x$. The right endpoint after joining is $T_{xp^a}-B$. The same original small sums are still present, and complementation supplies the upper end. This proves the induction on the exponent and then on the bases.

At the first abundant prefix $y$, its excess $E=\sigma(y)-2y$ is congruent to $2h$ modulo $4h$. If $E<B$, it is one of the small sums retained from $m$. Otherwise $E\le T_y-B$ since $E=T_y-y$ and $y\ge B$ (the first displayed hypothesis gives $2B\le T<m$). The central band contains $E$ in that case. The complement of its representation among the proper divisors adds to $y$. A perfect prefix is pseudoperfect using every proper divisor. In either case every multiple is pseudoperfect, by scaling the representing divisors.
