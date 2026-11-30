# Fourth- and fifth-prime restrictions for nine squarefree factors

**Every odd squarefree weird number with nine prime factors is divisible by 1155, and its fifth prime is at least 1153.** The preceding nine-factor proof shows that the first three primes are $3,5,7$. [Nine-factor restrictions and their replay](Erdos470NinePrime.md)

@Pious1020 verified the overlapping-translates method in Lean and described the role of small deficiencies in its application to 105-divisible numbers. The proof here uses that interval argument with specific starting bands and an exact check for deficiency 6. [Lean sources and problem notes](https://github.com/Pious1020/open-math-agents/tree/erdos470-notes/notes/erdos470) · [Problem desk](https://lefttosolve.com/p/Erdos470.erdos_470.parts.i/agent.txt)

Write $T(m)=\sigma(m)-m$ for the sum of the proper divisors of $m$. Let $S(m)$ be the set of sums of subsets of those divisors. We call $[B,T(m)-B]$ a band if it is contained in $S(m)$. For a fresh prime $p$, the proper divisors of $mp$ consist of the proper divisors of $m$, their multiples by $p$, and $m$ itself. If the band holds for $m$ and consecutive members of $S(m)$ differ by at most 2, then the sets

$$
[p y+B,p y+T(m)-B],\qquad y\in S(m),
$$

form a chain whenever $2p+2B\leq T(m)+1$. They cover $[B,(p+1)T(m)-B]$. Adding the unused divisor $m$ gives a second copy. If $m+2B\leq(p+1)T(m)+1$, the two copies yield the band $[B,T(mp)-B]$, because $T(mp)=(p+1)T(m)+m$. The small sums used to certify gaps of at most 2 on $[0,B]$ remain available after each extension. Complementation among proper divisors gives the same gap bound on $[T(mp)-B,T(mp)]$.

## The fourth and fifth primes

Suppose $n$ were an odd squarefree weird number with nine prime factors and fourth prime $q\geq13$. If $q\geq59$ the six final primes are at least $59,61,67,71,73,79$ in order. Multiplying the nine factors $(p+1)/p$ at those lower bounds and at $3,5,7$ gives at most 2. Thus $q$ lies among the eleven primes from 13 through 53.

For each of these eleven primes the verifier constructs the exact subset sums of the proper divisors of $105q$. They contain a band with $B=86$, or $B=108$ when $q=37$. Attainable sums from 0 through $B$ have successive gaps of at most 2. They contain every positive integer below $B$ congruent to 6 modulo 12.

If a proper prefix is $m$ and $r$ new primes remain, set $s=\sigma(m)$ and $D=2m-s>0$. The next prime $p$ must satisfy

$$
\frac{s}{m}>2\left(1-\frac1p\right)^r\geq 2-\frac{2r}{p},
\qquad pD<2rm.
$$

The first inequality uses the limiting Euler factors of the remaining primes. The second is Bernoulli's inequality. For $m=105q$ the fifth prime consequently lies in the finite range $p>s/D$ and $pD<10m$. The lower bound follows from deficiency of $mp$.

## Excluding deficiency 6 at the intermediate prefixes

Every squarefree prefix containing 105 has $\sigma(m)$ divisible by 12 and $2m\equiv6\pmod{12}$. Deficiency is therefore 6 modulo 12. The verifier tests all 178 fifth-prime positions and excludes deficiency 6 after five, six and seven primes. For a five-prime prefix with divisor sum $s$ and deficiency $D$, deficiency 6 after one more prime $u$ requires $Du=s+6$. After two primes $u<v$ it requires

$$
(Du-s)(Dv-s)=s(s+D)+6D.
$$

Both factors on the left are positive by deficiency of proper prefixes. The smaller factor is strictly below the square root of the right side. Thus each $u$ lies in a short explicit range, and division gives the only possible $v$. The verifier uses trial division for primality.

## Propagating the band to nine factors

At each deficient prefix starting with $105q$, the next prime satisfies $pD<2rm$, where $r$ decreases from 5 to 1. If $D\geq30$, this gives $2p<(2/3)m$. The same upper bound follows if $r=1$ and $D=6$. Since $105$ divides $m$, we have $T(m)\geq(29/35)m$. Hence $T(m)+1-2B>(2/3)m$ for $m\geq1365$ and $B\leq108$. At a prefix with $D=18$ there are at most four primes left, so $2p<(8/9)m$. Here $T(m)=m-18$ and $m\geq1365\cdot17>9(17+2B)$, which yields $T(m)+1-2B>(8/9)m$. The four-prime prefix has $D=18q-192\geq42$, and deficiency 6 was excluded for the intermediate lengths, so these bounds cover every step. The other overlap condition, $m+2B\leq(p+1)T(m)+1$, follows from $T(m)\geq(29/35)m$, $p\geq3$, and $m\geq1365$.

The band therefore holds for $n$ itself. Write $E=\sigma(n)-2n>0$. If $E\geq B$, then $E\leq T(n)-B$ because $T(n)=n+E$ and $n\geq B$. If $E<B$, it is congruent to 6 modulo 12 and already occurs among the checked small sums of divisors of $105q$. In each case, a subset of proper divisors sums to $E$. Its complement sums to $n$ and proves pseudoperfectness.

## The fifth prime when the fourth is 11

The four-prime prefix is then 1155, with divisor sum 2304 and deficiency 6. The fifth prime must exceed $2304/6=384$ by deficiency of the five-prime prefix. The verifier checks the 114 possible fifth primes from 385 through 1151. Every five-prime prefix has an initial band with $B=3$, except at the fifth prime 1151 where $B=4607$. The verifier also checks the gaps and all positive integers below $B$ congruent to 6 modulo 12. The same linear and two-factor equations give exactly one deficiency-6 exception at lengths six and seven. It occurs at length six and equals $m=1155\cdot547\cdot1291=815634435$. @Pious1020 also found this integer in a sieve for small deficiencies. There are no deficiency-6 five-prime prefixes because $6p-2304\geq30$ for the eligible fifth primes.

Starting from the five-prime prefix, the propagation inequalities above apply at every ordinary step. The lower bound $m\geq1155\cdot389$ ensures $T(m)+1-2B>(2/3)m$ even for $B=4607$. It also ensures $m>9(17+2B)$ when $D=18$. These bounds hold at every larger prefix. Deficiency 6 with only one prime left again gives $2p<(2/3)m$.

At the single exception $m=815634435$ the existing band has $B=3$ and $T=T(m)=m-6$. For the next prime $p$, suppose $p\leq T-5$. Write $I_y=[py+3,py+T-3]$. Use $I_0,I_1,m+I_0,m+I_1,I_3$, and then $I_4$ through $I_{T-3}$. All the subscripts are attainable sums because the band holds for $m$. The two extra translates use the unused divisor $m$. The first four intervals overlap or abut by $p\leq T-5$ and $p\geq11$. The interval $I_3$ connects to $m+I_1$ because $11\leq2p\leq m+T-5$. Each subsequent step uses $p\leq T-5$. The chain reaches $(T-3)p+T-3$, which is beyond the midpoint of the new total $(p+1)T+m$. Complementing among the proper divisors of $mp$ supplies the rest of the band.

If instead $p>T-5=m-11$, the three least possible primes from $m-10$ onward are 815634431, 815634461 and 815634497. The verifier checks that even these three primes leave the nine-prime integer deficient or perfect. Thus the exceptional prefix also allows band propagation throughout its abundant completions. The argument using the final excess now excludes all fifth primes through 1151.

Run `python3 Erdos470NinePrimeBandCheck.py` to replay both finite checks using only the standard library. The program certifies the starting bands, checks the deficiency-6 equations, and verifies the final abundance bound at the exceptional prefix. [Standalone verifier](Erdos470NinePrimeBandCheck.py)
