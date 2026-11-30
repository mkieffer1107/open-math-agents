# Extending the small-prime range in the separated-scales cover

Fix $\alpha>1/(2e+1)$ and let $Z=Z(M)\ge(\log M)^2$ satisfy

$$
(\log Z)\log\log Z=o(\log M).
$$

If every prime dividing an input in $A\subseteq\{2,\ldots,M\}$ is at most $Z$ or greater than $M^\alpha$, then $\tau(A,I)\le2n+o(n)$ as $n=|A|\to\infty$, uniformly in the shift. For example, $Z=\exp(\log M/(\log\log M)^2)$ is allowed. This extends the [proof for the logarithmic cutoff](SeparatedPrimeScales.md) by changing the short-quotient estimate and the constraints used in rounding. A zero in the interval gives a one-site cover, and wholly negative intervals reflect to positive intervals.

## Short quotients in the conditioned hinge

Write $V=\prod_{p\le Z}(1-1/p)\asymp1/\log Z$, and call an integer $Z$-rough if no prime at most $Z$ divides it. Let $Q=\exp(\sqrt{\log Z\log M})$, so $\log Z=o(\log Q)$ and $\log Q=o(\log M)$. The fundamental lemma gives $(1+o(1))Vt$ rough integers in an arbitrary interval of $t\ge Q/2$ consecutive integers, uniformly in the shift and $t$. Its relative main-term error is $O(u^{-u/2})$ with $u=\log t/\log Z$, and the absolute remainder is $O(t^{3/4+o(1)})$. At lengths $t\ge M^\eta/2$ for fixed $\eta>0$, the relative error is $o((\log M)^{-3})$ because $u/\log\log M\to\infty$. This follows from the hypothesis when $\log Z\ge\sqrt{\log M}$, and directly when $\log Z<\sqrt{\log M}$. For short lengths $t\ge1$, applying the upper-bound estimate at cutoff $\min(Z,t^{1/10})$ gives $O(t/\log(2+\min(Z,t)))$. Bounded $t$ can be handled by the estimate $t$. [Interval sieve, Theorem 1.4.2](https://dms.umontreal.ca/~andrew/PDF/Book.To1.4.pdf)

Use the first-crossing segments of the [conditioned hinge proof](SeparatedPrimeScales.md). In the quotient interval of length $\ell>M^\alpha$ for a segment, consider the activation counts with $\ell/v<Q$. For $v=p$ prime, group the possible $p$ by $2^j\le\ell/p<2^{j+1}$. There are $O_\alpha(\ell/(2^j\log M))$ primes in that group by Chebyshev's bound, since $\ell/2^j\ge\ell/Q$. Each contributes at most $O(2^j/\min(j+1,\log(2+Z)))$ rough multiples by the short-interval upper bound. Summing over $j$ bounds all the short-quotient contributions from first powers by

$$
O_\alpha\left(\frac{\ell}{\log M}\left[\log\log(3Z)+\frac{\log Q}{\log Z}\right]\right)=o(V\ell).
$$

Higher powers contribute $o(V\ell)$ as well, since their reciprocals above $M^\alpha$ sum to $O(M^{-\alpha/2})$ and there are at most $O(\sqrt\ell\log\ell)$ such powers at most $\ell$. Long quotients use relative sieve estimates as before. Excluding the finitely many prime bases of the segment costs $o(V\ell)$ because each base exceeds $M^\alpha$. The unchanged reciprocal sum $\log((1-\alpha)/(2\alpha))+o(1)<1$ proves the exact conditioned hinge for large-prime profiles at the new cutoff.

## Covering the inputs whose primes are all small

As in the earlier proof, it suffices to handle $n\ge M^{1/2+\delta}$ for each fixed $\delta>0$. Fix $0<\eta<\min(\alpha,\delta,1/3)$ and put $T=M^\eta$. Remove any smooth input having a full prime power greater than $M/T$. These powers have exponent at least two for large $M$, since $Z=M^{o(1)}$. There are $O(\sqrt{MT})=o(n/\log M)$ such inputs, by the reciprocal tail bound for higher powers. They can be repaired in the final step with $o(n)$ single valuation units.

Split each remaining smooth input into at most two coprime factors at most $M/T$. If one full power exceeds $M^{2/3}$, isolate it and use the cofactor. Otherwise merge full powers while their product is at most $M^{2/3}$. Three unmerged parts would have product exceeding $M$. Ignore unit pieces. For each resulting value $d$, the multiplicity $b_d$ is at most $\Psi(M/d,Z)$, the number of $Z$-smooth integers up to $M/d$. This follows by associating each occurrence to the distinct input cofactor at that $d$.

For any fixed $B>0$, uniformly in $x\ge T$,

$$
\frac{\Psi(x,Z)}{Vx}\ll_B(\log M)^{-B}.
$$

Indeed with $\xi=1/\log Z$, Rankin's bound gives $\Psi(x,Z)/x\le x^{-\xi}\prod_{p\le Z}(1-p^{-1+\xi})^{-1}$. The logarithm of the product is $O(\log\log Z)$ by the prime harmonic sum, since $p^\xi\le e$. The same bound holds for $\log(1/V)$, and $(\log x)/(\log Z\cdot\log\log M)\to\infty$ uniformly for $x\ge T$.

Let $C_d$ be the sites of $I$ with exact small-prime part $d$. The interval of quotients by $d$ has length $M/d+O(1)\ge T-1$, so $|C_d|=(1+o(1))VM/d$. Put $y_b=b_d/|C_d|$ for $b\in C_d$, with zero weights for other sites. These weights pay the full valuation demand of the split smooth inputs at total mass at most twice their number. Moreover $y_b\le\kappa=(\log M)^{-3}$ for large $M$.

## Covering the inputs with a large prime

Reserve first any input with a prime base above $4n$ for whole-cofactor placement. For the remaining inputs with at least one large prime, group by exact small-prime part $s$, and write $X_s=M/s$. If an input has a full large prime power greater than $X_s/T$, its rough part is exactly that one power. Any other rough prime would exceed $M^\alpha>T$, so it could not fit in the cofactor. Call these the single-power inputs and denote their count in fiber $s$ by $r_s$. Denote the number of regular inputs in that fiber by $m_s$.

In the fiber program for regular inputs, impose one demand for each prime-power level $p^e\le X_s/T$. The demand is $1-\varepsilon$ times the number of regular quotients divisible by $p^e$, with $\varepsilon=o((\log M)^{-3})$ uniformly by the rough sieve at lengths at least $T-1$. These level demands are feasible by the relative supply bound. A dual price vector contributes a nondecreasing weight at each prime, namely the sum of its level prices up to the current valuation. Split that nondecreasing weight at one into a capped profile and a nonnegative excess with nonnegative valuation increments. The capped conditioned hinge applies, and each excess layer has at least $1-\varepsilon$ of its initial count. Exactly as in the earlier fiber proof, the dual optimum is at most $2m_s$, so the fiber has a fractional cover of these level demands with mass at most $2m_s$. Pad it to mass at least $(1-\varepsilon)(m_s+r_s)$, since the rough site count in the fiber is at least this large. The mass after padding is at most $2m_s+r_s$. These quotas pay at least $1-\varepsilon$ of the small-prime demand in these fibers.

Combine the fiber weights $x$ on their disjoint exact small-prime parts, and use $(1-\kappa)x+y$ to include the smooth-only weights. This still has weight at most one per site. It covers every regular large prime-power level up to the common factor $\rho=(1-\kappa)(1-\varepsilon)$. It pays the full small-prime demand of the split smooth inputs and at least $\rho$ times the small-prime demand of the regular and single-power inputs. The mass bound is $\sum_s(2m_s+r_s)$ plus twice the number of split smooth inputs.

Impose just these global valuation constraints for small primes and global level constraints for large primes in a linear program on the full interval. The constructed weights are feasible, with the same mass bound. The number of fractional coordinates at an optimum vertex is at most the number of constraints, which is at most

$$
\pi(Z)+\pi(4n)+O(\sqrt M\log M)=o(n).
$$

There are no individual fiber quota rows in the global program. Round the fractional coordinates up to get a set of actual sites, and keep all those sites through the repairs.

For a large prime $p$ let $N_{p,e}$ count the regular inputs with exponent at least $e$. The current sites contain at least $\rho N_{p,e}$ multiples of each $p^e$. The neighborhoods for distinct $p$-power claims are nested. Their largest Hall deficit within the current sites is at most $(1-\rho)N_{p,1}$, since any subset with minimum exponent $e$ has at most $N_{p,e}$ claims and neighborhood the multiples of $p^e$. Thus all but this many regular claims can be matched within the current sites. In the full interval there is a matching of all regular and single-power claims for that prime, because distinct inputs bound their count at every level by $\lfloor M/p^e\rfloor$. Starting from the partial matching, augment once per outstanding claim, retaining all selected sites and adding at most one site per augmentation. Across the large primes this costs at most $\sum_s r_s+(1-\rho)n/\alpha=\sum_s r_s+o(n)$. The small-prime shortfall is at most $(1-\rho)n\log_2 M=o(n)$ valuation units.

Finally pay the reserved whole factors on bases above $4n$ and their cofactors as in the earlier proof, at most two sites per such input. The whole factors can share with the previously chosen sites, and the cofactors can be placed on fresh multiples. Pay the remaining small-prime units and the $o(n)$ units from discarded smooth inputs using fresh multiples whose existence follows from $M!\mid\prod I$. Adding all costs yields $2n+o(n)$. For sequences with $\log\max(1,n/\sqrt M)=o(\log n)$ use the [near-quadratic theorem](NearQuadratic.md). Passing to subsequences of $\log n/\log M$ gives the uniform conclusion, as in the earlier proof.

## Variants of the support restriction

The large-prime cutoff can be replaced by $M^\beta$ for any fixed $\beta>0$ if the actual prime support $P$ of the inputs satisfies

$$
\limsup_{M\to\infty}\sum_{\substack{p\in P\\ M^\beta<p\le M^{(1-\beta)/2}}}\frac1p<1.
$$

The rest of the proof uses only a positive exponent cutoff. The displayed condition supplies the strict reciprocal margin in the conditioned hinge because every dual profile uses a subset of the input prime support.

In the polynomially sparse range $M/n\ge M^\delta$ for fixed $\delta>0$, it also suffices for all but $o(n)$ inputs to satisfy the support condition of the theorem. Use the near-quadratic bound directly when it applies. Otherwise apply the proof to the qualifying inputs, using prime-power level rows for the small primes as well. The exact-part weights already meet these rows, and the number of added rows is still at most $\pi(Z)+O(\sqrt M\log M)$. Coprimality of the exact fragments means each original small prime-power level is paid in one fragment. Extend the nested matchings for the rounded small levels as for the large primes, instead of repairing their valuations one unit at a time. The Hall deficits and discarded smooth inputs together leave only $o(n)$ whole-power claims beyond the budgeted single-power and whole-cofactor placements. Record the claims discharged by the fresh cofactor sites as well.

Put $H=\lfloor M/(4n)\rfloor$. Split each exceptional input into full prime powers, set aside those above $H$, and merge the others whenever their product is at most $H$. Any two remaining small factors have product greater than $H$, so if there are $k\ge2$ of them their product exceeds $H^{k/2}$. The number of pieces, including the isolated powers, is therefore $O_\delta(1)$ per exceptional input. Place every small piece on a fresh multiple and assign its whole-power claims to that site. Assign the isolated claims by extending the prime-specific matchings over the full interval. This costs at most one site per exceptional piece plus the $o(n)$ matching deficits, and the fresh multiples are available since every small piece has at least $4n$ multiples.
