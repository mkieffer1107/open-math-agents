# The coefficient-two comparison for positive prices at least three quarters

Let $S(v)=\sum_p f_p(v_p(v))$ with nondecreasing profiles starting at zero and every positive value in $[3/4,1]$. For any positive interval $I$ of $M$ consecutive integers,

$$ \sum_{a=1}^M(S(a)-2)_+\le\sum_{b\in I}(S(b)-1)_++o(M). \tag{1} $$

The errors are uniform in the profiles and shift. This tests arbitrary unequal prices in the indicated range. Multiple levels on a prime base are allowed. [Sparse coefficient-two comparison for unrestricted additive valuations](SparseTwoSites.md)

## Preliminaries and the two polynomial bounds

Truncate every profile at the last power at most $M$. Its increments $b_q\ge0$ have reciprocal mass $h=\sum_q b_q/q$. If $h\ge36/25$, scale the profiles to mass $H=36/25$. The initial mean of the scaled score $S_0$ is at least $H-o(1)$ and its second moment is at most $H+H^2$. The former follows from multiple counts with floor error at most $\pi(M)$, and the latter follows by expanding cross terms on distinct bases. The inequality $(x-2)_+\le x^2/8$ gives

$$ \frac1M\sum_{a\le M}\min(S(a),2)\ge H-(H+H^2)/8-o(1)>1 $$

since $H-(H+H^2)/8=1.0008$. Thus (1) follows in this case by the target having at least the initial total score. We can assume $h<36/25$.

For a fixed small $\gamma>0$, also remove bases greater than $M^{1-\gamma}$ and all increments on powers $p^e>M^{\gamma/2}$ with $e\ge2$. Their total initial score is $O(\gamma M)+o(M)$ by Mertens' prime estimate and the bound $\sum_{p^e>Y,\ e\ge2}p^{-e}=O(Y^{-1/2})$. This bound follows by summing reciprocal squares over $p>\sqrt Y$ and bounding the remaining geometric tails by $2/Y$ per base. The truncated target penalty can only decrease. It suffices to prove the comparison up to $o(M)$ for the retained profiles and then let $\gamma\downarrow0$.

For active prices $w_i\in[3/4,1]$ at a site, define

$$ B_{ij}=w_i+w_j-1,\qquad A_{ijk}=w_i+w_j+w_k-2. $$

Both are positive. If $S$ is the sum of the prices, then

$$ (S-2)_+\le\sum_{i<j<k}A_{ijk},\qquad
 (S-1)_+\ge\sum_{i<j}B_{ij}-\sum_{i<j<k}A_{ijk}. \tag{2} $$

For a fixed number $N$ of active bases each sum on the right is affine in $S$. The cases $N\le3$ follow directly. For $N\ge4$, each required difference is increasing in $S$, so take its minimum $S=3N/4$. For the source inequality the difference is then $(N-3)(N-4)(N+4)/24$. For the target inequality it is $(N-2)(N-3)(N-4)/24$. Both are nonnegative.

## Small and large moduli

Write $r_i$ for the first activation power of each remaining base. Call it small if $r_i\le M^{1/3}$ and large otherwise. A large activation is its base prime, and its price is constant after activation, by the truncation of higher powers. All increments on each small base have powers at most $M^{1/3}$.

For each small base use $w_i$ for its mean price conditional on activation in the independent geometric exponent model, with probability $p^{-e}$ of reaching exponent $e$ at $p$. Thus its unconditional mean score is $w_i/r_i$, and $w_i\in[3/4,1]$. For large bases use their fixed prices. Define the unweighted reciprocal masses $m,\ell$ of the small and large activations, and the weighted masses $h_s,h_l$, respectively. Thus $h=h_s+h_l$. Put $a=h_s/m$ when $m>0$, and let $d_i=1-w_i$ for all bases. Our later expressions are zero when $m=0$, since no initial triple can consist of three large activations.

By expanding the score increments and counting multiples, the coefficient of a pair or triple on distinct bases is the corresponding $B$ or $A$ of their conditional mean prices times the product of their reciprocals. Indeed (2) uses affine functions of active prices, and expansion beyond the first activation uses nonnegative increments. For upper bounds the initial floor counts are at most these main terms. For lower counts on the shifted interval each tuple costs $O(1)$ in the floor error, since the coefficients of its increment expansion sum to at most one. In particular all pairs and triples of small bases together have error $o(M)$, since there are $O(M^{1/3}/\log M)$ such bases.

Write $P_2$ and $P_3$ for the reciprocal sums of small pairs weighted by $B$ and small triples weighted by $A$. The small-only part of the target penalty is at least $M(P_2-P_3)-o(M)$ by (2). All-small source triples cost at most $M P_3$. Their net target reserve, after dividing by $M$, is $P_2-2P_3$. Also $A_{ijk}\le w_k B_{ij}$ for each triple, since the difference is $(1-w_k)(1-B_{ij})$. This gives the useful lower bound

$$ P_2-2P_3\ge(1-2h_s/3)P_2\ge0. \tag{3} $$

## Source triples involving large moduli

For each large prime $p$ put $X=M/p$, and let its eligible small bases be those with first activations $r\le\sqrt X$. Denote their reciprocal mass by $s_p$, and put $T_p=\sum_{r\,\mathrm{eligible}} B_{pr}/r$. For targets divisible by $p$, allow a credit equal to the largest $w_p+f_r(v_r)-1$ from any eligible active small base $r$, or zero if there is none. Summed over all large primes dividing one target site, these credits fit within its total penalty minus its small-only penalty. To see this, if the small score is at least one, the difference is the full large score and each credit is at most $w_p$. If the small score is in $(0,1)$, there is just one active small base. The sum of the credits is then at most the total large score minus the shared deficit to one, when positive. If the small score is zero, every credit vanishes.

In the quotient by $p$, the target credit for an eligible small base is its nonnegative profile of $B$ values when active. All its increments have modulus at most $\sqrt X$, since its first activation does and the higher powers are at most $M^{\gamma/2}\le\sqrt X$. Integrating the two-term Bonferroni inequality over price thresholds bounds the target credit sum below by

$$ X\left(T_p-\sum_{r<s\,\mathrm{eligible}}\frac{\min(B_{pr},B_{ps})}{rs}\right)-O(X/\log^2 X). \tag{4} $$

For a pair of small bases the model mean of the minimum of their two credit values, conditional on activation, is at most the minimum of their means. This is why (4) may use only the conditional mean prices. The floor errors are bounded by the number of candidate pairs and singletons at each threshold. There are $O(\sqrt X/\log X)$ of them before taking pairs. Summing the errors over $p$ gives $o(M)$ since $X\ge M^\gamma$ and $\ell$ is bounded.

A source triple with one large prime $p$ has at least one eligible small base, since the first activations of its two small bases have product at most $X$. To estimate its reciprocal weighted sum, sum over an eligible small base $r$ and any other small base $s$. Subtract one copy for each pair whose two bases are eligible, and remove the diagonal where the two bases coincide. Put $D_s=m-h_s$ and $D_l=\ell-h_l$. As $A_{prs}=B_{pr}-d_s$ for the spare base $s$, where $d_s$ here denotes that base's price deficit, the one-large source sum divided by $X$ is bounded by

$$ mT_p-D_s s_p
 -\sum_{r\,\mathrm{eligible}}\frac{B_{pr}-d_r}{r^2}
 -\sum_{r<s\,\mathrm{eligible}}\frac{A_{prs}}{rs}. \tag{5} $$

For two large primes, allocate half the source triple to each large prime $p$. For either allocation its small base is eligible, since the other large prime exceeds $M^{1/3}$ and therefore exceeds or equals $\sqrt X$. This source sum per anchor divided by $X$ is at most $(\ell T_p-D_l s_p)/2$, counting all choices of the other large prime for an upper bound. Three large activations cannot occur on an initial site.

Subtract (4) from the sum of these source bounds. For a pair of eligible small bases, $\min(B_{pr},B_{ps})-A_{prs}=\min(d_r,d_s)\le(d_r+d_s)/2$. Thus the per-anchor overdraw, divided by $X$, is at most

$$ (m+\ell/2-1)T_p-\tfrac12(D_s+D_l)s_p
 -\sum_{r\,\mathrm{eligible}}\frac{B_{pr}-d_r/2}{r^2}, \tag{6} $$

apart from the already bounded floor errors. Indeed the pair sum of $(d_r+d_s)/2$ is at most $s_pD_s/2-\sum_{r\,\mathrm{eligible}}d_r/(2r^2)$.

Set $D=m+\ell-h\ge0$ and $d=(m+h)/2-1$. If $m+\ell/2-1\le0$, the first two terms in (6) are nonpositive. Otherwise use $T_p\le w_p s_p$ and

$$ (m+\ell/2-1)w_p-D/2\le d\,w_p\le d_+w_p. $$

If $d\le0$ all overdraws are therefore nonpositive, and (3) covers the all-small triples. Assume $d>0$. As $s_p\le m$, the main overdraw summed over anchors and divided by $M$ is at most $d m h_l$. All small moduli at most $M^{\gamma/2}$ are eligible for every anchor, and the omitted sum of reciprocal squares is $o(1)$. So the summed diagonal deduction in (6), normalized by $M$, is at least

$$ \sum_{r\,\mathrm{small}}\frac{h_l-\tfrac32\ell d_r}{r^2}-o(1). \tag{7} $$

## The remaining scalar inequality

The diagonal-free part of $P_2-2P_3$ is

$$ K=(a-1/2)m^2-(3a-2)m^3/3. $$

For completeness, the exact diagonal correction after adding (7) is a sum over small $r$ of $1/r^2$ times

$$ -(w_r-1/2)+(2w_r+a-2)m-\frac{2(3w_r-2)}{3r}+h_l-\tfrac32\ell d_r. $$

This follows by excluding repeated indices in the ordered pair and triple expansions. Since $r\ge2$, each displayed coefficient is at least

$$ h-5/6+d_r(2-2m-\tfrac32\ell). \tag{8} $$

We have $0\le d_r\le1/4$ and $m+\ell\le4h/3$. If $h\ge1$, (8) is nonnegative, as it is at least $\min(h-5/6,(h-1)/3)$. For the main reserve, using $h\le1.44$ and $h_l=h-am$, we have

$$ \frac{K-dmh_l}{m}\ge(2/3-a/2)m^2+(0.72a-1.22)m+0.4032. $$

This polynomial is affine in $a$. At $a=3/4$ and $a=1$ it has positive leading coefficient and negative discriminant, so it is positive for all $m$. The estimate follows by maximizing $d h_l$ at $h=1.44$, since both factors are nonnegative and increasing in $h$.

If $h<1$ and $d>0$, then $m+h>2$ and $m\le4h/3$, so $h>6/7$. Formula (8) is therefore at least $(h-1)/3$, and its negative contribution summed over $r$ is at most $(1-h)m/6$, using $\sum_r r^{-2}\le m/2$. In the main reserve bound use $h=1$ instead. This gives

$$ \frac{K-dmh_l}{m}\ge(2/3-a/2)m^2+(a/2-1)m+1/2\ge1/8. $$

The final inequality follows at both endpoints $a=3/4$ and $a=1$ by completing the square, and throughout by affinity. This absorbs the possible negative diagonal contribution. The small reserve thus covers the large-anchor overdraw in every case, proving (1) after letting $\gamma\downarrow0$.
