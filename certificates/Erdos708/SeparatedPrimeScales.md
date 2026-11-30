# Interval covers with small and large prime factors

Fix $\alpha>1/(2e+1)$. Suppose every prime dividing a member of $A\subseteq\{2,\ldots,M\}$ is at most $(\log M)^2$ or greater than $M^\alpha$. Then for $n=|A|\to\infty$,

$$
\tau(A,I)\le2n+o(n)
$$

uniformly in $A$ and in the interval $I$ of length $M$. The small-prime valuations can be arbitrary. The proof counts large-prime covers conditional on the exact small-prime part of each site. [Large-activation hinge](LargePrimeHinge.md) · [Near-quadratic cover](NearQuadratic.md)

## Counting quotients without small primes

Put $Z=(\log M)^2$, let $V=\prod_{p\le Z}(1-1/p)$, and call a positive integer $Z$-rough when no prime at most $Z$ divides it. Put $Q=\exp(\log M/(\log\log M)^2)$. There is an absolute $c>0$ such that in every interval of $t\ge Q/2$ consecutive positive integers, the number of $Z$-rough integers is

$$
Vt(1+O(t^{-c})).
$$

Use Bonferroni at consecutive orders $k,k+1$, where $k$ is an even integer within two of $\log t/(20\log\log M)$. Replacing the multiple counts by their densities costs at most $(Z+1)^{k+1}\le t^{1/4}$ for large $M$. The two density sums bound $V$, and their difference is at most $(1+\log Z)^{k+1}/(k+1)!$. For $t\ge Q/2$ we have $\log(k+1)\ge(1-o(1))\log\log M$, so this last error is at most $t^{-1/40}$ for large $M$. Since $V\asymp 1/\log Z$ by Mertens' theorem, both errors give the stated relative bound after decreasing $c$. The same result counts $Z$-rough multiples of a positive integer $v$ coprime to the small primes, by applying it to the interval of quotients of length $t/v+O(1)$.

## The large-prime hinge on rough quotients

Take $X\le M$ and a positive interval $J$ of at least $\lfloor X\rfloor$ integers. For monotone profiles $f_p$ with $f_p(0)=0$ and $0\le f_p\le1$, supported on $p>M^\alpha$, write $S(c)=\sum_p f_p(v_p(c))$. The large-activation hinge remains valid after restricting both intervals to $Z$-rough integers:

$$
\sum_{c\le X,\ c\ Z\text{-rough}}(S(c)-2)_+
\le\sum_{j\in J,\ j\ Z\text{-rough}}(S(j)-1)_+.
$$

Indeed, telescope in increasing prime base $p$ as in the large-activation proof. Each contribution conditions on a power $p^a$ and compares two thresholds in the intervals of quotients. Roughness is preserved upon division by $p^a$. Use the same ordered segments at the first crossing of the lower threshold. For a segment let $d$ be the product of its specified full prime powers, $q$ their greatest power, and $\ell=\lfloor X/(p^a d)\rfloor$. Whenever the segment arises in the initial interval, a later active full power exceeds $q$, so $\ell>q>M^\alpha$. The translated sites for distinct segments are disjoint when the segment valuations are exact and no other active full power is at most $q$.

To estimate their counts, the unrestricted rough quotient count is $(1+o(1))V\ell$. Requiring the exact segment powers costs at most $O_\alpha(\ell/M^\alpha+1)=o(V\ell)$ sites, by excluding divisibility in the quotient by the segment bases. For each forbidden first activation $v\le q$ and each possible later activation $v>q$ in the source, count rough multiples of $v$ by the preceding estimate when $\ell/v\ge Q$. This costs or contributes at most $(1+o(1))V\ell/v$ per modulus, uniformly. The total of the remaining short-quotient counts is $o(V\ell)$. Indeed their first-power reciprocals are at most

$$
\sum_{\ell/Q<p\le\ell}\frac1p
\ll_\alpha (\log\log M)^{-2}+1/\log M
$$

by partial summation from Chebyshev's prime bound. Higher-power reciprocals above $M^\alpha$ sum to $O(M^{-\alpha/2})$. The at most $O(\pi(\ell))$ unit errors from multiple counts are $o(V\ell)$. Thus the translated and initial estimates from the large-activation proof hold with the common main factor $V\ell$ and relative error $o(1)$.

The combined first-power reciprocal sum still ranges from $M^\alpha$ up to $\min(p,\ell)\le\sqrt{M/M^\alpha}$, since all prior bases are below $p$ and $d>M^\alpha$. The same strict margin $\log((1-\alpha)/(2\alpha))<1$ pays the errors. As before, we may take $\alpha<1/3$ by decreasing it if necessary. Each segment has enough translated sites and the disjoint counts give the hinge.

## Fibers of the exact small-prime part

It suffices first to handle $n\ge M^{1/2+\delta}$ for each fixed $\delta>0$. Fix $0<\eta<\min(\alpha,\delta)$ and put $T=M^\eta$. For an integer $a$ write $s(a)$ for its largest divisor supported on primes at most $Z$. The fiber indexed by $s$ consists of the inputs $a=s c$ with $c$ rough, with ambient quotient bound $X_s=M/s$. The available sites of that fiber are the $b=s j\in I$ with $j$ rough. These sets of actual sites are disjoint for different $s$.

Remove first the inputs with a prime base above $4n$, to be handled by whole-cofactor placement. From the others put aside the inputs with rough part one and those with a full rough prime power $p^e>X_s/T$ for $e\ge2$. The number put aside at this second step is $o(n/\log M)$. To see this, sum over all $Z$-smooth $s\le M$. We have

$$
\sum_{s\ Z\text{-smooth}}s^{-1/2}
=\prod_{p\le Z}(1-p^{-1/2})^{-1}
=\exp(O(\sqrt Z/\log Z))=M^{o(1)}
$$

by partial summation from Chebyshev's prime bound. Hence there are at most $M^{1/2+o(1)}$ fibers. The number of quotients in a fiber divisible by some prime power of exponent at least two exceeding $X_s/T$ is at most $O(\sqrt{X_s T})$, by the reciprocal tail for higher powers. Summing gives at most $M^{(1+\eta)/2+o(1)}$, as required.

Among the remaining inputs, any large prime exceeding $X_s/T$ must be the entire rough part. Its cofactor in the quotient is at most $T<M^\alpha$, and every prime of the rough part exceeds $M^\alpha$. These inputs contribute one high-prime unit each. Write $r_s$ for their number in fiber $s$, and $m_s$ for the number of other inputs in that fiber. Call the latter inputs regular. All rough prime powers of any regular input are at most $X_s/T$.

For a fiber with a regular input, use its additive prime valuations truncated at the largest power $p^e\le X_s/T$ for each prime $p$. This leaves all of its regular demands intact. The length of the interval of quotients for any such activation is at least $T-1$. Thus for some $\varepsilon=M^{-c'}$ with $c'>0$ depending only on $\eta$, the number of translated rough sites of each activation is at least $(1-\varepsilon)$ times its initial rough count, uniformly over all fibers. Split any additive dual weight as $W=S+E$ into capped profiles and additive excess as in the large-activation proof. The rough hinge pays the capped part, and the relative multiple counts pay at least $(1-\varepsilon)$ of the excess. In particular

$$
\sum_{j\in J_s,\ j\ Z\text{-rough}}(W(j)-1)_+
\ge(1-\varepsilon)\sum_{c\le X_s,\ c\ Z\text{-rough}}(W(c)-2)_+.
$$

Here $J_s$ is the interval obtained by dividing all multiples of $s$ in $I$ by $s$. The valuation-cover linear program on its rough sites with demands scaled by $1-\varepsilon$ is feasible by the same relative multiple counts. Duality gives a fractional cover of the regular rough demands with mass at most $2m_s$. This uses distinctness of the regular quotients, since their total price exceeds $2m_s$ by at most the sum of $(W-2)_+$ over the full initial rough interval.

If $m_s+r_s>0$, then $X_s>M^\alpha$ and the translated fiber has at least $(1-\varepsilon)(m_s+r_s)$ sites, after reducing $c'$ if needed. Increase the fractional mass in that fiber to at least this amount. The resulting mass is at most $\max(2m_s,(1-\varepsilon)(m_s+r_s))\le2m_s+r_s$. Since each site has exact small-prime part $s$, the added quota pays at least $(1-\varepsilon)$ of the small-prime demand of these inputs.

## One rounding and final repairs

Combine the fractional vectors of the disjoint fibers. Impose one global valuation constraint per large prime at most $4n$ for $(1-\varepsilon)$ times the regular demand, and the mass quota for every fiber with $m_s+r_s>0$. The vectors just constructed are feasible, since actual valuations dominate the truncated ones. Minimize total mass and round an optimal vertex upward. The number of fractional coordinates is at most the number of constraints, bounded by $\pi(4n)+M^{1/2+o(1)}=o(n)$. This uses the same perturbation argument as for the valuation-cover linear program. The rounded cover has size at most $\sum_s(2m_s+r_s)+o(n)$.

For each of the first removed inputs choose a whole prime power on a base above $4n$. Match the powers for each base to distinct multiples in decreasing order, using distinctness of the inputs. Different bases can use the same site, and these sites can overlap the existing cover because its constraints use only primes at most $4n$. The remaining cofactor of each first removed input is less than $M/(4n)$, and can be paid on a fresh multiple. This adds at most two sites per first removed input, with fewer than $4n$ sites used throughout the cofactor step.

For the remaining deficits, use one new multiple per missing unit of prime valuation. Whenever the total still falls short at a prime, such a multiple exists outside the chosen sites because the product of the whole interval is divisible by $M!$. The scaled constraints leave at most $\varepsilon n\log_2 M=o(n)$ missing units across the primes they cover. The inputs put aside at the second step have total valuation at most $o(n/\log M)\log_2 M=o(n)$. The inputs counted by $r_s$ add at most $\sum_s r_s$ units from their single rough primes. The full size is therefore at most $2n+o(n)$.

To remove the temporary restriction on $n$, consider any sequence on which the claimed uniform bound fails and pass to a subsequence where $\log n/\log M$ converges. If the limit is above $1/2$, the preceding proof applies with a fixed $\delta>0$. For a limit at most $1/2$, one has $\log\max(1,n/\sqrt M)=o(\log n)$, and the near-quadratic theorem applies. Intervals containing zero have a one-site cover, and negative intervals reflect to positive ones.
