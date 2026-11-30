# Two sites per input through interval lengths $11n/5$

For all sufficiently large $n$, every set $A\subseteq[1,M]$ of $n$ distinct positive integers with $M\le11n/5$ has a product cover of at most $2n$ sites in every interval of $M$ consecutive integers. This proof uses the variance of capped valuation scores and pairs and triples whose divisibility counts have phase-independent main terms. [Previous dense bound](DenseTargetRetention.md)

## Source variance and the dual budget

Reflect wholly negative intervals and use the site zero if it is present. If $M\le2n$ the whole interval suffices by the initial multiple counts. Assume $2n<M\le11n/5$ and work on a positive interval $I$. If the result fails for arbitrarily large $n$, the fractional valuation cover optimum is at least $2n-o(M)$ along such a sequence. Indeed, rounding up an optimum vertex costs at most $\pi(M)=o(M)$ sites. There is one aggregate valuation row per prime, with target valuations truncated at $K_p=\lfloor\log M/\log p\rfloor$. This program is feasible by the same multiple counts.

For any nonnegative valuation prices, divide the site score into capped contributions $f_p(e)=\min(1,z_p\min(e,K_p))$ and the excess above these caps. The excess is a nonnegative sum of prime-power indicators, so its target total dominates its total over the inputs. The uncapped target hinge at one equals the capped hinge plus this excess. The fractional dual optimum therefore yields capped scores $S(v)=\sum_p f_p(v_p(v))$ with

$$ \sum_{a\in A}S(a)-L\ge2n-o(M),\qquad L=\sum_{b\in I}(S(b)-1)_+. $$

Let $b_q=f_p(e)-f_p(e-1)$ for $q=p^e$. Use the independent geometric exponent model, with $\Pr(v_p\ge e)=p^{-e}$, to denote $h_p=\mathbb E f_p$ and $h=\sum_p h_p=\sum_q b_q/q$. If $h\ge36/25$, the high-mass second moment bound gives $M^{-1}\sum_{a\le M}\min(S(a),2)>1+c$ for a fixed $c>0$. Indeed scale to mass $H=36/25$, whose scaled score has initial mean at least $H-o(1)$ and second moment at most $H+H^2$, and use $(x-2)_+\le x^2/8$ and $H-(H+H^2)/8>1$. The target first moment is at least the initial one, so this would bound the capped dual by $2n-cM$. We may assume $h<1.44$.

Define the following nonnegative parts of the variance loss:

$$ D_1=\sum_p \mathbb E[f_p(1-f_p)],\qquad D_2=\sum_p h_p^2,\qquad
 b=\sum_{\substack{q,r:\,qr>M,\text{ distinct prime bases}}}\frac{b_q b_r}{qr},\qquad D=D_1+D_2+b. $$

The sum defining $b$ is ordered. Initial multiple counts give $\mathbb E_0 S=h+o(1)$ on $[1,M]$, and $\mathbb E_0 S^2\le h+h^2-D$. In fact the single-base terms are bounded by $\sum_p\mathbb E f_p^2=h-D_1$, while the ordered distinct-base pairs contribute at most $h^2-D_2-b$. Consequently $\operatorname{Var}_0(S)\le h-D+o(1)$.

Pass to a subsequence on which the bounded quantities in the estimates converge, and use the same symbols for their limits. Write $a=n/M$ and $\lambda=L/M$ in this convention. The inequality for the capped objective, the bound on the total source score, and centered Cauchy–Schwarz give

$$ h\ge2a,\qquad \lambda\ge(h-1)_+,\qquad
 2a+\lambda\le ah+\sqrt{a(1-a)(h-D)}. $$

Here the second inequality uses all target multiple counts. These imply

$$ \lambda+D\le\frac{1-2a}{1-a}\le\frac16. \tag{1} $$

For fixed $a,h$ the upper bound $\lambda+h-(2a+\lambda-ah)^2/[a(1-a)]$ is decreasing for $\lambda\ge(h-1)_+$, since $2a+\lambda-ah\ge a$. If $h\le1$, substitute $\lambda=0$ and maximize at $h=1$. If $h=1+y\ge1$, substitute $\lambda=y$ to get $(1-2a)/(1-a)-(1-a)y^2/a$. Finally $a\ge5/11$.

## Target counts using small and medium moduli

Choose an independent uniform number in $[0,1]$ for every prime base. Replace its contribution by a unit activation whenever its score reaches that number. Each base now has one activation power $q$ with probability $b_q$, or no activation. Write $N(v)$ for the resulting score. At any site,

$$ (S(v)-1)_+\ge\mathbb E (N(v)-1)_+-\sum_p f_p(v_p(v))(1-f_p(v_p(v))). \tag{2} $$

Indeed, for the function $(x-1)_+$, replacing one deterministic summand $w\in[0,1]$ by an independent unit Bernoulli summand of mean $w$ increases the expected hinge by at most $w(1-w)$. At a fixed value of the other summands, the linear interpolation error is zero when the hinge has no kink within the unit step. If the kink is at $r\in[0,1]$ in that step, the error is $w(1-r)$ for $w\le r$ and $r(1-w)$ for $w\ge r$. Both are at most $w(1-w)$. Replace the summands successively to obtain (2). The sum of the correction over $I$ is $M D_1+o(M)$, since $f_p$ and $f_p^2$ are sums of nonnegative increments with total at most one per base and each floor error is at most one.

For an outcome of this rounding call an activation small if its modulus is at most $M^{1/3}$ and medium if its modulus is in $(M^{1/3},M^{1/2}]$. Write $s,m,u$ for the total reciprocal increment masses of small, medium and larger moduli, so $h=s+m+u$. At a site with at least one active small modulus the integer hinge $(N-1)_+$ pays its small-only hinge and one more unit for each active medium modulus. Use a medium modulus $p$ only if the site also has a small activation of size at most $\sqrt{M/p}$. All those credits vanish at sites with no small activation, and the medium credits sum to at most the number of active medium moduli there.

The small-only hinge is at least the count of small pairs minus the count of small triples. Its expected sum over $I$, divided by $M$, is at least

$$ \left(1-\frac{s}{3}\right)\frac{s^2-D_{2,s}}2-o(1), $$

where $D_{2,s}$ is the sum of squares of the small reciprocal masses per base. Every product of the small moduli in an intersection is at most $M$. Its divisibility count has floor error at most one. There are $O(M^{1/3}/\log M)$ eligible bases and the probabilities of all level choices at each base sum to at most one, so the aggregate pair and triple errors are $o(M)$. The reciprocal triple sum is at most $s/3$ times the pair sum by counting each triple from its three pairs.

For the medium credits we may keep only activations at actual primes, since the sum of reciprocal higher powers above $M^{1/3}$ is $o(1)$. Fix such a medium prime $p$. Put $X=M/p$ and let $s_p$ be the reciprocal increment mass of small moduli at most $\sqrt X$. Condition the rounding on $p$ being selected with activation modulus $p$. Its small-witness union has expected size at least $X\psi(s_p)-o(X)$ in the quotient by $p$, where

$$ \psi(z)=z-z^2/2. $$

This is the singleton sum minus the pair sum. All products in the quotient are at most $X$ and use bases distinct from $p$. The floor errors are uniform, since there are $O(\sqrt X/\log X)$ possible small bases and $X\ge\sqrt M$. Multiplying by the probability $b_p$ and summing over $p$ gives aggregate error $o(M)$, using $\sum b_p/p\le h$. Combining with (2) and the small-only bound, and using $D_{2,s}\le D_2$, gives

$$ \lambda+D\ge \phi(s)+b+\liminf_{M\to\infty}\sum_{M^{1/3}<p\le M^{1/2}}\frac{b_p}{p}\psi(s_p),\qquad \phi(s)=s^2/2-s^3/6. \tag{3} $$

## Exponent quantiles and the bad-pair mass

Pass further to a weak limit $\nu$ of the measures putting mass $b_q/q$ at exponent $x=\log q/\log M$. Mertens' prime estimate, the bound $b_p\le1$, and the negligible reciprocal higher-power sums on positive exponent ranges give $\nu(dx)\le dx/x$ on $(0,1]$. There may be an atom at zero. The small, medium and high masses of this limit are $s,m,u$, with no atom at either positive bin boundary. Write

$$ \ell_0=\log(3/2),\qquad \Delta=\ell_0-m\ge0,qquad v=u-\Delta. $$

The ordered bad-pair mass $b$ is at least $u^2$ plus twice the high-medium mass with exponent sum greater than one. Indeed all pairs of high moduli have product above $M$, and the repeated-base terms in these positive-exponent bins are $o(1)$. The weak-limit lower bound for the open condition $x+y>1$ gives the cross term. By (1) we have $u\le\sqrt{1/6}<0.409$. At high rank $t\in[0,u]$ measured from the lower end, the exponent is at least $e^t/2$. For a high exponent $x$, the amount of medium mass with exponent greater than $1-x$ is at least

$$ \left(\log\frac{1/2}{\max(1/3,1-x)}-\Delta\right)_+. $$

For $x$ of rank $t\le\ell_0$, the logarithm is at least $t$. If $x\ge2/3$ it equals $\ell_0$. Otherwise use $-\log(2-e^t)\ge t$, which follows from $e^t+e^{-t}\ge2$. If $u\ge\ell_0$, integrate over the first $\ell_0$ units of high reciprocal mass to obtain $b\ge u^2+m^2$. Since $b\le1/6$ and $\ell_0>0.405$, this forces $m<0.052$ and $s=h-m-u>0.448$, using $h\ge10/11$. Formula (3) now gives $\lambda+D\ge\phi(0.448)+0.405^2>1/6$, a contradiction. We may therefore assume $u<\ell_0$, so integrating over all high ranks gives

$$ b\ge u^2+v_+^2. \tag{4} $$

For a medium exponent $x\in[1/3,1/2]$, the loss $s-s_p$ has upper bound $j(x)+o(1)$, where $j(x)=\log(2/[3(1-x)])$. Indeed the small moduli excluded from the witness set lie above $M^{(1-x)/2}$, with reciprocal increment mass at most that of all primes in the range, up to $o(1)$. This error is uniform because the exponents stay at least $1/4$. At descending medium rank $t\in[0,m]$, its exponent is at most $e^{-t}/2$ by the same reciprocal density bound. Thus

$$ j(x)\le\log(4/3)-\log(2-e^{-t})\le0.288-0.709t. \tag{5} $$

For the second inequality, $\log(2-e^{-t})$ is concave and the chord between $0$ and $\ell_0$ has slope $\log(4/3)/\ell_0>0.709$. All logarithm bounds here follow, for example, from $0.405<\log(3/2)<0.4055$ and $0.2876<\log(4/3)<0.288$ by the series for $\log((1+x)/(1-x))$ at $x=1/5$ and $x=1/7$.

## The finite scalar estimates

Put $c=0.5035$, $r=0.2155$, $k=0.709$ and $m_0=0.405$. We have $s=h-m-u=h-\ell_0-v\ge c-v$, since $h\ge2a\ge10/11$. In the ranges used below, $z_t=(r-v+kt)_+$ lies in $[0,0.548]$, and $s_p\ge z_t-o(1)$ by (5). For $z\le0.548$ and $z\le x\le1.44$ one has $\psi(x)\ge\psi(z)$ by concavity and $\psi(1.44)=0.4032>\psi(0.548)$. Thus the medium term in (3) is at least

$$ G_y(m)=\int_0^m\psi((y+kt)_+)\,dt, \qquad y=r-v, \tag{6} $$

in those ranges. This follows by applying the continuous bounded lower bound from (5) to the limiting medium measure. We will only use (6) if $v\ge0$ or $-v\le0.151$. In the latter case write $w=-v$ and note $m=\ell_0-u-w\le0.406-w$, so $y+kt\le r+0.406k+(1-k)w<0.548$. For $v\ge0$ it is even smaller.

Suppose first $v\ge0$. The function $G_y$ is convex for the relevant masses since the integrand is nondecreasing there. As $m=\ell_0-\Delta\ge m_0-\Delta$, its tangent at $m_0$ gives

$$ G_y(m)\ge G_y(m_0)-\psi(z_0-v)\Delta,\qquad z_0=r+km_0=0.502645. $$

Here $z_0-v>0$ because $v\le u\le\sqrt{1/6}$. The integral $G_y(m_0)$ is at least the integral of the untruncated quadratic $\psi(y+kt)$, since $\psi$ is negative on negative arguments. Write that integral as

$$ Q_y=m_0(y-y^2/2)+\frac{k m_0^2}{2}(1-y)-\frac{k^2m_0^3}{6}. $$

Also $b\ge(v+\Delta)^2+v^2$ by (4). Completing the square for $\Delta\ge0$ bounds (3) below by

$$ \phi(c-v)+2v^2+Q_{r-v}-\tfrac14(\psi(z_0-v)-2v)_+^2. $$

Use the tangent to convex $\phi$ at $0.35$ on $[0,1]$, and the tangent to concave $\psi$ at $z_0$, with $\psi(z_0)<0.377$ and $3-z_0>2.497$. The result is at least

$$ A-Bv+1.7975v^2-\tfrac14(0.377-2.497v)_+^2, \tag{7} $$

where $A=\phi(0.35)+\phi'(0.35)(c-0.35)+Q_r>0.2163$ and $B=\phi'(0.35)+m_0(1-r)-k m_0^2/2=0.5483256375$. The ordinary quadratic in (7) has minimum greater than $0.2163-0.549^2/7.19>0.174$. On the interval where the subtracted square is active, (7) is a quadratic with positive leading coefficient $1.7975-2.497^2/4$. Its right endpoint is below $0.151$, and at that endpoint its derivative equals that of the ordinary quadratic and is less than $3.595(0.151)-0.548<0$. It is therefore decreasing on the active interval and reaches at least the same lower bound. This contradicts (1).

It remains to consider $v<0$ and put $w=-v$. If $w\ge0.151$, then $s\ge c+w>0.654$, so (3) already gives $\lambda+D\ge\phi(0.654)>1/6$. For $0<w<0.151$, we may use (6) with $y=r+w$ and $m\ge m_0-w-u$. Tangent at $m_0-w$ and $b\ge u^2$ give, by completing the square in $u$,

$$ \lambda+D\ge H(w):=\phi(c+w)+\int_0^{m_0-w}\psi(r+w+kt)\,dt-\tfrac14\psi(r+w+k(m_0-w))^2. $$

Write $z_w=r+w+k(m_0-w)<0.547$. The derivative of $H$ is at least

$$ \phi'(c)-0.4+(m_0-0.151)(1-0.547)-\tfrac12(0.4)(1-k)>0. $$

Indeed differentiating the integral gives its negative endpoint $-\psi(z_w)$ and an integral of $\psi'\ge1-z_w$. The last squared term has derivative at least $-\tfrac12(0.4)(1-k)$. We used $\psi(z_w)<0.4$ and $\phi'(c)>0.376$. Hence $H(w)\ge H(0)>0.105+0.1179-0.377^2/4>0.187>1/6$, where the integral at zero is $Q_r$. This is the final contradiction.

No sequence of counterexamples can therefore have $n\to\infty$ in the stated density range. The use of the dual optimum up to $o(M)$ includes its integer rounding cost, yielding at most $2n$ actual sites for all sufficiently large $n$.
