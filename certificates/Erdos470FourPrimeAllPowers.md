# Four fresh prime bases with arbitrary powers

**Every odd weird multiple of $815634435$ has at least eleven distinct prime factors.**

This extends the four-prime construction from a deficient core with two proper-divisor holes. Write $m=815634435=3\cdot5\cdot7\cdot11\cdot547\cdot1291$. The family considered is

$$
n=m u^\alpha v^\beta r^\gamma q^\eta,\qquad u<v<r<q,\qquad
\alpha,\beta,\gamma,\eta\ge1,
$$

where the four new bases are odd primes coprime to $m$. The earlier proof supplies the exact seed subset sums, the starting two-prime interval, and the description of every low excess that could give a witness. This argument allows arbitrary powers at the three intermediate bases also. [Earlier four-prime proof and credits](Erdos470FourPrimeGap.md)

## Propagating the interval through all intermediate powers

Put $s=\sigma(m)=2m-6$, $t=s-m=m-6$, and let $A$ be the full-divisor subset sums of $m$. The seed proper-divisor sums form $P=[0,t]\setminus\{2,t-2\}$. The family splits at $u\le m-11$, $m-10\le u<m$, and $u>m$ as in the earlier proof. For the latter two ranges take $B$ to be the earlier starting endpoint and $G=6$. The seed with just the first two simple bases has the same band on the three groups with tail factors $1,u,v$. In these ranges the first three prime bounds still hold because they were derived using the saturated Euler factors.

For an arbitrary intermediate prefix $M=m u^\alpha v^\beta r^\gamma$, order its divisor groups by the tail factor $w\mid u^\alpha v^\beta r^\gamma$. Append the initial single-prime groups as before. Then append all degree-two groups $wP$, before adding the reserved individual divisors $mw$. The groups include the three distinct pair products and any squares whose exponents permit them. The least factor of degree two is at most $uv$, and the greatest is at most $r^2$. After the first proper group its total contribution $tw$ dominates twice the maximum degree-two factor. Before adding the greatest reserved divisor, the two other distinct pair groups contribute at least $2t(m-10)^2$, which exceeds $6r^2+2B$. Thus all reserved divisors can be added. All degree-two factors precede the factors of higher degree, since $r^2<(m-10)^3$.

Process the higher tail factors in increasing order. Before a nonfinal factor $w$, let $W$ be the sum of the already processed factors. Their divisor groups have total $sW$. It suffices that $sW\ge6w+2B$, since $wA$ has gap at most $6w$. Write $\ell$ for the largest index among $u,v,r$ present in $w$.

* If a smaller prime is underused and a larger one occurs in $w$, replacing one larger factor by the smaller creates a previous factor of size at least $w(m-10)/(2m+35)$. Its contribution alone suffices.
* If $\ell=1$, the factors $w/u$, $wv/u^2$, $wr/u^2$ and $wvr/u^3$ are all earlier, because the degree is at least three. They give $W/w\ge4/u$. For $u>m$, the Euler factors for four bases starting at $u$ are bounded by $(u+3)/(u-1)$ by telescoping. Abundance forces $u<4m/3-3$. Since $4m/3$ is an even integer and $u$ is odd, $u\le4m/3-5$. This also holds in the strip. It gives $4s/u\ge6+6/u$, sufficient since $2B/w\le36m/(m-10)^3$.
* If $\ell=2$, the earlier factors include $w/u,w/v,wr/(uv)$ and one of $wr/u^2,wr/v^2$, since the degree is at least three. Consequently $W/w\ge R_2=1/u+1/v+r/(uv)+r/v^2$.
* If $\ell=3$, the earlier factors include the seven obtained by removing a nonempty selection of the three bases, one occurrence each. They also include $wr/(uv)$, because $u,v$ are fully used and the nonfinal factor $w$ leaves an occurrence of $r$ available. Thus $W/w\ge R_3=(1+1/u)(1+1/v)(1+1/r)-1+r/(uv)$.

For the last two cases let

$$
H=\frac{u}{u-1}\frac{v}{v-1}\frac{r}{r-1}\frac{q}{q-1}-1.
$$

Abundance gives $sH>6$. For fixed $u,v,r$, increasing $q$ can only decrease $H$, so replace it by $r+2$. With $q=r+2$, increasing $r$ decreases $H$ and increases both $R_2$ and $R_3$. For $R_3$ this follows by grouping its $r$-dependent terms as $r/(uv)+(1+1/u)(1+1/v)/r$, whose increase follows from $r^2\ge(u+1)(v+1)$. Thus take $r=v+2$. Finally, as $1/u$ increases, both $R_2,R_3$ grow with slope at least two. The increase of $H$ per unit increase of $1/u$ is at most $(300/299)^5<2$. Thus the two differences are minimized when $u=v-2$.

At the resulting consecutive odd quartet $p,p+2,p+4,p+6$, direct multiplication gives the numerators of $R_2-H$ and $R_3-H$ as

$$
\begin{aligned}
&2p^5+4p^4-71p^3-304p^2-396p-180,\\
&p^5+3p^4-53p^3-348p^2-713p-465.
\end{aligned}
$$

The denominators are $(p-1)(p+1)(p+3)(p+5)$ times $p(p+2)^2$ and $p(p+2)(p+4)$, respectively. For $p\ge300$, each numerator exceeds $3p^5/4$ and each denominator is below $6p^7/5$. Therefore both differences exceed $1/(2p^2)$. Since $p=v-2<31m/20$ in either range, $s/(2p^2)>2B/w$. This proves every intermediate overlap for $\ell=2,3$ as well.

At the top group use $wP$, omitting the largest divisor $mw$. The earlier removals of one prime give $sW/w\ge s(1/u+1/v+1/r)>5/2$, sufficient for maximum gap $2w$ and endpoint $B$. Thus the proper-divisor interval of $M$ holds for arbitrary powers. When $u>m$, its deficiency per unit remains greater than $18/m^2$ since that bound used only the saturated factors. The previous proof's recurrence for the final power therefore propagates the interval with the same $B$.

## Primes at or below the seed

For $u\le m-11$, the deficiency-six translated interval chain propagates through the first fresh prime power $u^\alpha$. This chain may be applied inductively on the exponent, using the proper-divisor band of the previous exponent as the scaled row, as in the earlier prime-power proof. If $mu^\alpha$ is nondeficient, its band and excess congruence give pseudoperfectness. If it is deficient, its deficiency is at least 18. Indeed putting $L=s/6$ in a hypothetical deficiency-six equality gives $(u-L-1)(u^\alpha-1)=0$, and $u=L+1$ divides $m$. The remaining stages propagate exactly as before using the deficiency and the number of fresh bases still to come, including arbitrary powers at each stage. [Prime-power interval chain](Erdos470OmegaTenSeven.md)

For $m-10\le u<m$, trial division still forces $u=m-4$. The proper-divisor band of $M$ just established applies. If $M$ is abundant, the earlier strip argument below $B$ still works since it uses only seed divisors and their multiples by one of $u,v,r$, and the possible excess is $6\bmod12$. Consequently a nondeficient $M$ is pseudoperfect. For deficient $M$ with $D=2M-\sigma(M)\le48$, let $X=m u^\alpha v^\beta$. The ratio deficit of $X$ is at least $\delta=2(m-27)/(m(m-11))$, while the ratio deficit of $M$ is at most $48/M$. Its saturated $r$ factor implies

$$
(2-48/M)(r-1) < (2-\delta)r,\qquad
r < \frac{2}{\delta-48/M}<m+19.
$$

The last inequality uses $M\ge m(m-10)^3$ for this seed. The earlier exact trial division leaves just one prime in $[m-10,m+19)$, excluding this deficiency. Thus a deficient $M$ has $D>48$. Its band propagates through $q^\eta$ as before. The low strip argument still applies to the completed $n$. This closes the strip with every exponent allowed.

## The bounded closing primes when $u>m$

The previous low-excess proof uses only coefficients from seed divisor subsets and scaled single-prime groups. It therefore still applies at arbitrary exponents. If the excess misses the interval, it must be $s<E<2u$. The four affine triplets in the previous theorem and the possible fourth prime $q=u+10$ when $q\le E$ are unchanged. The same upper bound $u<4m/3$ exhausts their allowable locations.

Divide each of the three exponents on a fixed triplet into $1,2,3,\ge4$. Let $\rho_{\min}$ be the abundancy of the bottom prefix and $\rho_{\max}$ the bound obtained by saturating the free exponents. The deficit at both ratios is greater than $18/m^2$. Since raising any of the exponents from four to infinity changes its Euler factor by a relative amount at most $(m+1)^{-5}$, we have $0\le\rho_{\max}-\rho_{\min}\le6/(m+1)^5$. Thus

$$
\frac{2}{2-\rho_{\max}}-\frac{2}{2-\rho_{\min}}
\le\frac{12}{324m}<1.
$$

The bottom prefix has sum $S$ and deficiency $D>18m^2>E$. The last prime must satisfy $q\ge\lceil(S-E)/D\rceil$ and $q<2/(2-\rho_{\max})$. The lower bound holds because one copy of a smaller $q$ already puts the excess above $E$, and adding any further prime power makes a positive excess grow. The upper bound comes from saturation. Since $S/D=2/(2-\rho_{\min})-1$ and $E/D<1$, the interval has length less than three. It contains at most three integers to examine.

At each admitted prime support, the exact exponent recursion fixes or raises a free exponent with smallest missing prime power. A deficient lower vertex with a saturated upper ratio at most two is excluded. A nondeficient lower vertex decides the whole case by testing its excess against $E$. Any increase of one exponent from such a vertex gives excess at least the divisor sum of the cofactor with that prime power removed, which exceeds $E$. The termination argument is the same largest-saturated-prime contradiction used for the seven-prime family. [Exponent recursion and termination](Erdos470DeficiencySix315AllPowers.md)

## Multiples with at most ten distinct prime factors

If a prime $p\mid m$ occurs twice in a multiple of $m$, that multiple is divisible by $mp$. Since $m$ is squarefree, $mp$ has excess $s/(p+1)-6p>0$ for every $p\le1291$ dividing $m$. It has seven prime factors counted with multiplicity, so it is pseudoperfect by the verified exclusion through nine factors. Thus every odd weird multiple must keep the six initial valuations at one. [Exclusion through nine factors](Erdos470OmegaNine.md)

The least fresh odd prime coprime to $m$ is 13. In particular, the lower condition $u\ge11$ for the translated band holds also for fresh primes below 1291. The part of the argument covering $u\le m-11$ works with at most four additional prime bases, since it uses only upper bounds on the number of bases remaining. With at most three fresh bases all above $m$, the saturated Euler factors still give a deficient number. In the remaining strip the first one or two fresh bases also leave the prefix deficient. If a prefix with three bases in the strip is abundant, apply the interval argument to the same three-base prefix with any auxiliary larger prime as the prospective fourth base. This is an abundant completion, so the inequalities used to build the three-base band hold. The low-strip argument applies to the three-base prefix itself, using only $u,v,r$. Hence this case is pseudoperfect as well.

## Verification and reproduction

Both procedures checked all 220,361 prime triplets, matching the earlier distinct integer and arithmetic-progression sieves. The first replay used 64 contiguous slices in each residue class. It checked 14,103,104 initial exponent boxes and 1,052,283 exact refinement boxes, with zero witnesses. The audit used 64 strided slices, with $1,2,3,4,\ge5$ as the initial exponent ranges. It used a slightly wider safe last-prime interval and chose a least current exponent in its refinement. It checked 27,545,125 initial boxes and 2,731,166 exact refinement boxes, also with zero witnesses. The two sets of counts reconcile the covered prime triplets by shape, and record the distinct arithmetic traversals.

The [main verifier](Erdos470FourPrimeAllPowersCheck.py) and [audit](Erdos470FourPrimeAllPowersAudit.py) use Python's exact integers and FLINT's primality test. The earlier [seed and sieve helper](Erdos470FourPrimeGapAudit.py) supplies the exact initial sumset and the prime patterns through the seed holes. The audit checks the two polynomial identities and the strip's final inequality. [Receipts and source hashes](Erdos470FourPrimeAllPowersCounts.json)

Keep the three Python files together and install python-flint. The verifiers locate the helper beside themselves.

    for i in $(seq 0 63); do
        python3 Erdos470FourPrimeAllPowersCheck.py "$i" 64 4
        python3 Erdos470FourPrimeAllPowersAudit.py "$i" 64
    done
