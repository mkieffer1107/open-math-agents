# Two sites per input at interval lengths up to 2.01n

For all sufficiently large $n$, every set $A$ of $n$ distinct integers in $[2,M]$ with $M\le 2.01n$ has a product cover of at most $2n$ sites in every interval of $M$ consecutive integers. Hu proved this for $M\le2.0001n$. We construct the fractional cover directly from the fraction of multiples of each prime power that belong to $A$. A lower bound for unions of multiples on the initial interval controls its cost. The unrestricted asymptotic question remains open. [Hu, Theorem 1](https://aixiv.science/abs/aixiv.261127.000002)

## Retaining a fraction of the sites

Reflect a negative interval and use the single site zero when it is available. Assume henceforth $I$ is positive. If $M\le2n$ the whole interval suffices, since its product is divisible by $M!$. Write $\alpha=n/M$, so it suffices to consider $100/201\le\alpha<1/2$. For each prime power $q=p^k\le M$, $k\ge1$, define

$$r_q=\frac{|\{a\in A:q\mid a\}|}{\lfloor M/q\rfloor}.$$

Retain the fraction $x_j=\max_{q\mid j}r_q$ of each site $j\in I$, taking an empty maximum as zero and considering only these prime powers. Among the multiples of each $q$ the retained fractions sum to at least its input count. This fractional selection covers the number of required multiples at every prime-power level.

For $0<t<1$ collect those powers with $r_q>1-t$, keeping only the smallest such power of each prime. Call the resulting set $Q_t$ and put $S(t)=\sum_{q\in Q_t}1/q$. The discarded fraction at a site is $1-x_j$. Every site avoiding $Q_t$ has $1-x_j\ge t$. Because the number of multiples of $q$ in $I$ is at most $M/q+1$, the average discarded fraction is at least

$$\int_0^1 (1-S(t))_+\,dt-o(1). \tag{1}$$

The uniform error is at most $\pi(M)/M$. The positive part and the integral include thresholds where there are no dangerous powers.

Fix $0<s\le1$. If $S(t)\ge s$, choose $0\le\lambda_q\le1$ with $\sum_{q\in Q_t}\lambda_q/q=s$. Independently include each $q$ with probability $\lambda_q$, and write $U$ for the expected proportion of $[1,M]$ in the union of the selected multiples. At most $\alpha M$ input sites belong to the union. Outside $A$, each $q$ has at most $t\lfloor M/q\rfloor$ multiples. Thus

$$U\le \alpha+ts. \tag{2}$$

We will establish lower bounds $U\ge L(s)-o(1)$ at twenty values of $s$, uniformly in the prime powers and their weights. Whenever $S(t)\ge s$, (2) then forces $t\ge (L(s)-\alpha-o(1))/s$.

## A lower bound for the prime-power union

For a set $Q$ containing at most one power per prime, let $w_q=\lambda_q/q$ and $x_q=\log q/\log M$. Take any subsequence on which the measures $\sum_{q\in Q}w_q\delta_{x_q}$ converge weakly to a measure $\nu$ on $[0,1]$. Its mass is $s$. On $(0,1]$ it is bounded above by $dx/x$. Indeed Mertens' prime reciprocal estimate bounds the mass between any two fixed positive exponents $a,b$ by $\log(b/a)+o(1)$. Powers with exponent at least two contribute $o(1)$ there, by the convergent sum $\sum_p\sum_{k\ge2}p^{-k}$. There may be an atom at zero.

Write $F_j=M^{-1}\sum_{|D|=j}(\prod_{q\in D}\lambda_q)\lfloor M/(\prod_{q\in D}q)\rfloor$, summing over subsets of $Q$. Their elements are pairwise coprime. Bonferroni gives $U\ge F_1-F_2+F_3-F_4$. Since $\lfloor M/(dt)\rfloor\le\lfloor M/d\rfloor/t$ for positive integers $d,t$, one has $4F_4\le sF_3$. Also $F_1\ge s-\pi(M)/M$.

The pair sum $2F_2$ is at most $s^2$ minus the ordered weight of pairs with $x+y>1$, minus the diagonal weight $H=\sum_{q^2\le M}w_q^2$. For fixed $\epsilon>0$, six times $F_3$ is at least the ordered weight of triples with $x+y+z<1-\epsilon$, less $3sH+o(1)$. Indeed any repeated index in an admissible triple has $q^2\le M$. Distinct triples here have product at most $M^{1-\epsilon}$, and unique factorization identifies the unordered triple from that product, so the total floor error is $o(1)$ after normalization. The saved diagonal covers the repeat correction since $s(1-s/4)\le1$. Weak convergence on the open pair and triple sets, followed by $\epsilon\downarrow0$, gives

$$\liminf U\ge s-\tfrac12s^2+
\tfrac12\nu^2\{x+y>1\}+
\tfrac{1-s/4}{6}\nu^3\{x+y+z<1\}. \tag{3}$$

Here the superscripts indicate product measures. Since every sequence has a weakly convergent subsequence, a bound for all such $\nu$ gives the asserted uniform asymptotic bound.

## Finite quantile bounds

Use the bins $[0,0.33]$, $(0.33,0.5]$, $(0.5,1]$ and take $s=m/100$ for each integer $80\le m\le99$. If the bin masses are $b_i$, then $\sum_i\lfloor100b_i\rfloor\ge m-2$. We may keep exactly $m-2$ chunks of mass $1/100$ distributed among the three bins and discard the remainder for both nonnegative terms in (3).

In a bin with endpoints $a,b$, arrange the chunks from the small end when estimating pairs. All exponents in chunk $j$, starting at $j=0$, are at least $a(101/100)^j$. For $a>0$ this follows from the mass bound $\int_a^x dt/t=\log(x/a)$ and $e^{1/100}>101/100$. For $a=0$ the lower bound is zero. For triples take the chunks from the large end instead. Their exponents are at most $b(100/101)^j$, by the same bound. Quantile chunks may divide an atom at zero. The two estimates use different choices of chunks within each bin and the same number of chunks. Each provides a lower bound for its own product-measure term.

Count all ordered pairs of lower endpoints whose sum exceeds one, and all ordered triples of upper endpoints whose sum is strictly below one. Each pair contributes $1/100^2$ and each triple $1/100^3$ to the corresponding product measure. Minimize the resulting right side of (3) over every allocation of $m-2$ chunks to obtain $L(m/100)$. A bin starting at $a>0$ cannot contain chunk $j$ if its lower endpoint has reached $b$. Outward rounding of the endpoints only weakens the lower bound. The verifier enumerates every permitted allocation using integer arithmetic. [C++ verifier](verify_dense_union.cpp) · [Independent rational-arithmetic audit](audit_dense_union.py)

## Rounding to an integer cover

By integrating the indicator $S(t)<s$ over $0<t,s<1$, (1) implies that the discarded fraction is at least

$$D(\alpha)-o(1),\qquad D(\alpha)=\sum_{m=80}^{99}\frac{(L(m/100)-\alpha)_+}{m}.$$

Indeed for $s\in[m/100,(m+1)/100]$ every $t$ with $S(t)<m/100$ is admissible. The length of that set of $t$ is at least $(L(m/100)-\alpha)_+/(m/100)-o(1)$ by (2). This threshold is at most one since allocating all chunks to the lowest bin gives $L(s)\le s-s^2/2+(1-s/4)s^3/6\le s$. The finite computation gives

$$D(100/201)\ \ge\ 5929949/10^9\ >\ 1/201.$$

A separate computation with coarser outward rounding and exact rational arithmetic gives the lower bound $150696462501726337474382215789/25414012844800279135786350000000$, also greater than $1/201$.

Increasing $\alpha$ by $h\ge0$ decreases $D$ by at most $h\sum_{m=80}^{99}1/m\le h/4$, while $1-2\alpha$ decreases by $2h$. The discarded fraction therefore exceeds $1-2\alpha$ by a fixed positive margin for all sufficiently large $M$. The fractional retention cost is below $2n$ by a constant multiple of $M$.

Minimize the sum of retained fractions over the box $[0,1]^I$ subject to the prime-power count constraints above. An optimum vertex has at most as many fractional coordinates as there are prime powers at most $M$, since a larger set of fractional coordinates would admit a nonzero perturbation preserving all covering rows. The number of prime powers is $o(M)$. Rounding the fractional entries upwards fits within the margin and yields at most $2n$ sites. For each prime, summing the covered levels gives at least the valuation of the product of $A$. This proves the divisibility assertion.
