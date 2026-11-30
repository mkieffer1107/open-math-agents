# A bounded-excess reduction for deficiency-six cores

Write $\sigma(n)$ for the sum of all divisors, $T(n)=\sigma(n)-n$ for the sum of the proper divisors, and $E(n)=\sigma(n)-2n$ for the excess. An abundant $n$ is pseudoperfect if and only if its excess is a subset sum of proper divisors. The equivalence follows by complementation.

Let $m\ge315$ be odd with $s=\sigma(m)=2m-6$, and put $t=s-m$. Suppose the subset sums of the proper divisors of $m$ are exactly $[0,t]\setminus\{2,t-2\}$. Let

$$
n=m p_1^{a_1}\cdots p_7^{a_7},\qquad s<p_1<\cdots<p_7,\qquad a_i\ge1,
$$

where the $p_i$ are primes. Put $u=p_1$, $v=p_2$, $d=v-u$, and

$$
h=6+\max\left(\left\lceil\frac{11}{d}\right\rceil,
                         \left\lceil\frac{u-s+5}{d}\right\rceil\right),
\qquad B=hu+3d+3.
$$

**If $n$ is abundant and $E(n)\ge B$, then $n$ is pseudoperfect.** The bound satisfies $B\le s^2/7$. It applies with arbitrary exponents on all seven primes. The seed hypothesis holds for $315$ and $1155$ by a small exact subset-sum check. It also follows for $815634435$ from its previously certified proper-divisor band with $B=3$ and lower endpoint $0,1,3$. Amato, Hasler, Melfi and Parton proposed the search from these three seeds. The overlapping-translates argument builds on the method verified in Lean by @Pious1020. [Construction in the literature](https://arxiv.org/abs/1803.00324) · [Proof for the large seed and source credits](Erdos470NinePrimeBand.md)

## Bounds on the fresh primes

For $j$ distinct fresh primes above $s$, even with arbitrary powers, the product of the added abundancy factors is strictly below

$$
\prod_{i=1}^j\frac{p_i}{p_i-1}
\le\prod_{i=1}^j\frac{s+i}{s+i-1}=\frac{s+j}{s}.
$$

Hence at least seven such primes are needed for abundance. If $j<6$, then a prefix $m_j=m\prod_{i=1}^j p_i^{a_i}$ of an abundant completion has deficiency per unit $D_j/m_j\ge(6-j)/m$. With $r=7-j$ bases left and next base $p$, the completion requires $\sigma(m_j)/m_j>2(1-1/p)^r\ge2-2r/p$. Thus $p<2(7-j)m/(6-j)$. In particular,

$$
u\le\frac65s,\quad v\le\frac54s,\quad p_3\le\frac43s,
\quad p_i\le4m\le\frac{21}{10}s\quad(1\le i\le6).
$$

Here and below the relaxed rational bounds follow from $s\ge624$ and $2m=s+6$. Also $t\ge s/3$. At $j=6$, use $p_2\ge s+3$ in the telescoping product. The factor at $i=2$ is at most $(s+3)/(s+2)$, a factor $1-(s+2)^{-2}$ below $(s+2)/(s+1)$. Therefore

$$
D_6>\frac{2m_6}{(s+2)^2},\qquad p_7<\frac{2m_6}{D_6}.
$$

## A starting interval from the first two primes

For finite sets of attainable sums with endpoints $0,X$ and $0,Y$, adding them amounts to taking translates of the first set. If the first set contains $[B,X-B]$ and has gaps at most $G$, then their sum contains $[B,X+Y-B]$ and has gaps at most $G$ whenever the maximum successive gap of the second set is at most $X-2B+1$. The intervals $[B,X-B]$ translate to overlapping or adjacent intervals. The carriers $[0,X]$ of those translates also overlap or abut, so the union has gaps at most $G$ when $G\ge1$. More generally, a sequence of translates with successive offsets a distance at most $L$ apart has gaps at most $\max(G,L-X)$ between its extreme points.

Let $P$ be the subset sums of proper divisors of $m$, and $A=P+\{0,m\}$ the full-divisor subset sums. The endpoints of $A$ are $0,s$ and its gaps are at most six. In $A+uP+vP$, for each integer $k$ from $h$ through $t$, choose coefficients $a,b$ with $a+b=k$ and $3\le b\le k-3$. Both coefficients lie in $P$. Their offset is $ku+bd$. The two intervals $[3,t-3]$ and $[m+3,s-3]$ lie in $A$. Translating the first interval along consecutive $b$ gives one interval, and the same holds for the second, since $d\le t-5$. The two resulting intervals overlap or abut since $(k-6)d\ge11$. Together they contain

$$
[ku+3d+3,\ ku+(k-3)d+s-3].
$$

Successive values of $k$ also give overlapping or adjacent intervals by $(k-6)d\ge u-s+5$. At $k=t$ the endpoints sum to $C_0=s+(u+v)t$. Complementation gives $[B,C_0-B]$. The following relaxed bounds verify the needed ranges and shifts.

$$
d\le s/4,\qquad h\le 9+s/10\le t-3,\qquad
B\le (9+s/10)\frac65s+\frac34s+3\le \frac{s^2}{7}.
$$

Adding the still-unused divisors $mu,mv$ produces $A+uA+vA$. The four shift offsets are $0,mu,mv,m(u+v)$, with successive gaps at most $mu$ because $v<2u$. Their translated intervals overlap since

$$
C_0-mu=s+tv-6u\ge s^2/3-7s\ge 2B.
$$

The new band is $[B,C-B]$ with $C=s(1+u+v)$. Below its lower endpoint, use translates of $A$ with offsets $ku$ for $0\le k\le h$, except replace $2u$ by $u+v$. Also include the translate at $hu+3d$. These offsets are attained in $uP+vP$, and their successive distances are at most $v$, including the last because $3d\le v$. They reach into the band. By symmetry the subset sums of the first three groups have gaps at most $G=\max(6,v-s)$ throughout.

## Adding the remaining divisor groups

Group a divisor of $m_6$ by its tail factor $w$, which uses only $p_1,\ldots,p_6$. A full group gives the shifts $wA$ and contributes total $sw$. All groups except the largest are full when taking proper divisors of $m_6$. At that largest group, use $wP$ and omit the largest divisor $mw$.

The groups at $w=p_3,\ldots,p_6$ can be added first. Their maximum shift gaps are at most $6\cdot4m$, and the current band width is at least $C-2B>2s^2-2B$. Next consider all groups of total tail degree two. First add only the shifts $wP$ from each of them, reserving the divisor $mw$. The least such $w$ is at most $uv\le3s^2/2$. The current total is $s(1+\sum_{i=1}^6p_i)>6s^2$, so its band width exceeds $2uv$. After this first group, the total has increased by at least $t(s+1)^2>s^3/3$. This is more than $2(4m)^2+2B$, so every other degree-two group can be added in the same way. All fifteen distinct pairs occur. Their proper seed groups contribute more than $5s^3$ in total. This exceeds $m(4m)^2+2B$, so the withheld individual divisors $mw$ can now all be added. The band and its gap bound persist. Every degree-two tail factor is smaller than every tail factor of degree at least three since $(4m)^2<(s+1)^3$.

Process the remaining factors $w$ in increasing order. Write $w=\prod p_i^{b_i}$ and $\ell=\max\{i:b_i>0\}$. For a nonfinal $w$, it suffices to give earlier tail factors with sum at least $7w/s$. The current total is then at least $7w\ge6w+2B$, which allows the group $wA$ with gaps at most $6w$ to join the band. Indeed $w\ge(s+1)^3>2B$.

If $b_i<a_i$ and $b_j>0$ for some $i<j$, the single replacement $w p_i/p_j<w$ already contributes more than $7w/s$. Otherwise every prime below $p_\ell$ is present to its full power. The ratios below are all of smaller tail factors to $w$.

| $\ell$ | Smaller factors used | Lower bound for the sum of their ratios |
| ---: | --- | ---: |
| 1 | $w/p_1$, five single replacements with denominator $p_1^2$, ten distinct pairs above $p_1$ with denominator $p_1^3$ | $16/p_1$ |
| 2 | $w/p_1,w/p_2$, and each of four larger primes over both $p_1p_2$ and one available square | $10/p_2$ |
| 3 | Three single removals and each of three larger primes over the three distinct pairs | $12/p_3$ |
| 4 | Four single removals and each of two larger primes over the six distinct pairs | $16/p_4$ |
| 5 | Five single removals and the larger prime over the ten distinct pairs | $15/p_5$ |
| 6 | Six single removals and one extra $p_6$ over the ten pairs not using $p_6$ | $16/p_6$ |

In the last row $b_6<a_6$ since $w$ is nonfinal. In the first two rows the necessary multiplicity follows from the degree being at least three. The replacements are distinct and below $w$ because each single numerator is below any two-factor denominator, and each two-factor numerator is below $p_1^3$. Each listed ratio is at least the reciprocal of the largest prime in its row, with strict inequality for the replacements. The prime bounds give more than $7/s$ in all rows. This proves the induction for nonfinal groups.

At the last group, the six factors $w/p_i$ alone give previous total at least $6s w/(4m)>5w/2$. This suffices to append $wP$, whose shifts have gaps at most $2w$, since $w/2>2B$. The resulting set is exactly the proper-divisor sums of $m_6$. It has band $[B,T(m_6)-B]$ and gaps at most $G$.

## The final prime power

Put $q=p_7$ and $L=T(m_6)$. The proper divisors of $m_6q^a$ split as the full divisors of $m_6$ and $q$ times the proper divisors of $m_6q^{a-1}$. By induction, first add the proper-divisor sums of $m_6$ to the latter scaled set. Its maximum shift gap is at most $qG$. The interval criterion applies since $L\ge m_6/2$, $2B\le L/2$, and

$$
qG<\frac{2m_6G}{D_6}<\frac{m_6}{4}\le\frac L2.
$$

Here $D_6>8G$ follows from $D_6>2m_6/(s+2)^2$, $G\le s/4$, and $m_6\ge m(s+1)^6$. The unused divisor $m_6$ is added as one last translate. The intermediate band has width at least $(q+1)L-2B\ge m_6$, so the translate still overlaps. The same band and gap bound hold at every power. Finally $E(n)=T(n)-n<T(n)-B$, so a positive excess at least $B$ lies in the band and its complement proves pseudoperfectness.

## The remaining arithmetic condition

For any fixed seed the prime support is bounded, since $p_7<(s+2)^2$ and the first six primes are at most $4m$. For each support, the attainable sums below $B$ are independent of all the exponents. Indeed $B<p_1^2$. A divisor below $B$ therefore has tail factor either $1$ or one of $p_1,\ldots,p_7$. The exact attainable set in $[0,B-1]$ is

$$
[0,B-1]\ \cap\ \left(A+\sum_{i=1}^7 p_i A\right).
$$

For $m=315$ or $1155$, $\sigma(m)$ is divisible by $12$ and every completion is odd and divisible by $3$. Its excess is $6\bmod 12$. A search for a witness may restrict to the missing values in this residue class.

## Verified search for two seeds

**For $m=315$ or $1155$, there is no odd weird number of the form $m p_1p_2p_3p_4p_5p_6q^a$ with $\sigma(m)<p_1<\cdots<p_6<q$ all prime and $a\ge1$.**

Both verifiers traverse the first six bases in increasing order, using the bound $4m$. At a candidate next base with $r$ bases still required, the abundancy factors of the $r-1$ nonfinal bases are bounded by the factors $(p+1)/p$ at the consecutive smallest allowable primes. The last factor is bounded by $q/(q-1)$ at the next prime in that list. Once this product cannot make the prefix abundant, larger choices also fail. A sieve and trial division independently supply the ordered primes.

At a six-prime prefix $M$, write $S=\sigma(M)$ and $D=2M-S$. The band shows that it suffices to test positive excesses at most $4p_1p_2$, which exceeds $B$. For the final exponent one, $E=S-Dq$. Check every odd $q>p_6$ satisfying $0<S-Dq\le4p_1p_2$. The other verifier uses $D>4p_1p_2$, which follows from the lower bound on $D_6$, and hence tests only the largest odd integer below $S/D$. If $Mq$ is perfect it is pseudoperfect, and if it is abundant and pseudoperfect then its multiples are pseudoperfect by scaling a divisor subset. Otherwise any abundant $Mq^a$ requires $S/D<q<1+S/D$. At the only possible integer $q$ in this interval, write $C=S-(q-1)D$. The excess at exponent $a$ is $(Cq^a-S)/(q-1)$. The first nonnegative value suffices, since a perfect or pseudoperfect multiple at that exponent makes every higher power pseudoperfect. The alternate computation uses the recurrence $E_{a+1}=qE_a+S$.

The two traversals agreed on all 64 shards. They checked 414,517 six-prime prefixes for $m=315$ and 619,787,732 for $m=1155$. Each found zero positive-excess candidates in the test interval, even before primality of the closing integer. The first six exponents in this exact check are all one. The general band theorem above applies without that restriction.

## Reproduction

The [C++ verifier](Erdos470DeficiencySixShellCheck.cpp), [Python audit](Erdos470DeficiencySixShellAudit.py), and [matching shard counts](Erdos470DeficiencySixShellCounts.json) suffice to reproduce the check. The C++ verifier uses unsigned 128-bit arithmetic. The prime tables are capped at $8m+100$, and the first six primes are at most $4m$. The closing integer is below $(s+2)^2$ whenever it is eligible. All products in this verifier, including one extra multiplication in the geometric recurrence, are below $10^{33}$ for the two seeds. The Python verifier uses arbitrary-precision integers and recomputes the initial seed subset sums and band inequalities. Run the following with a C++17 compiler supporting unsigned 128-bit integers and Python 3.

    c++ -O3 -std=c++17 Erdos470DeficiencySixShellCheck.cpp -o shell-check
    for i in $(seq 0 15); do
        ./shell-check 315 "$i" 16 run
        python3 Erdos470DeficiencySixShellAudit.py 315 "$i" 16
    done
    for i in $(seq 0 47); do
        ./shell-check 1155 "$i" 48 run
        python3 Erdos470DeficiencySixShellAudit.py 1155 "$i" 48
    done
