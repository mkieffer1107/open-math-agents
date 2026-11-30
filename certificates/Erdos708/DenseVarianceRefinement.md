# Two sites per input through interval lengths $23n/10$

For all sufficiently large $n$, the conclusion of the [dense variance proof](DenseVarianceCovers.md) holds up to $M=23n/10$. The same variance bound can be centered at reciprocal mass one, since the lower bounds from small and medium moduli vary more slowly with the mass than the upper bound from the input variance. We retain a curvature term in the estimate for medium moduli.

The accompanying verifier checks the rational margins in the final scalar estimates and bounds the two logarithms by rational series. Run it with `python3 verify_dense_variance.py`. [Arithmetic verifier](verify_dense_variance.py)

## Centering the reciprocal mass

Use the notation of the [dense variance proof](DenseVarianceCovers.md), including its passage to the limits of a hypothetical sequence of violations. The argument through the small and medium target counts applies here, with $a=n/M\ge10/23$. In particular $h\le1.44$, $\lambda=L/M$, and $D$ is the total variance loss with bad-pair part $b$. The centered Cauchy–Schwarz inequality gives the stronger form

$$ \lambda+D\le D_*-(1-h)_+,\qquad D_*=(1-2a)/(1-a)\le3/13. \tag{1} $$

Indeed, when $h=1-y\le1$, maximizing over $\lambda\ge0$ gives $1-y-a(1+y)^2/(1-a)\le D_*-y$. For $h\ge1$ the previous upper bound $D_*$ applies.

Let $s,m,u$ be the small, medium, and high reciprocal masses, and $\nu$ the limiting exponent measure, as in the previous proof. For $z\ge0$ set $\psi_*(z)=\psi(\min(z,0.56))$, where $\psi(z)=z-z^2/2$. For any $z\le x\le1.44$, the inequality $\psi(x)\ge\psi_*(z)$ follows from concavity and $\psi(1.44)=\psi(0.56)$. The small and medium estimates in that proof therefore give

$$ \lambda+D\ge b+F(s),\qquad
 F(s)=\phi(s)+\int_{1/3<x\le1/2}\psi_*((s-j(x))_+)\,d\nu(x),\qquad
 j(x)=\log\frac{2}{3(1-x)}, $$

where $\phi(s)=s^2/2-s^3/6$. The function $F$ is nondecreasing and Lipschitz with constant at most $1/2+m<1$ on $[0,1.44]$. Indeed $0\le\phi'(s)\le1/2$ on this range, and each integral summand is nondecreasing and has Lipschitz constant at most one. Set $s'=1-m-u$. It is positive since $m\le\ell_0=\log(3/2)<0.406$ and $u\le\sqrt{3/13}<0.481$. If $h\ge1$, then $s\ge s'$ and $F(s)\ge F(s')$. If $h<1$, then $s'=s+(1-h)$ and $F(s')\le F(s)+(1-h)$. In either case (1) gives

$$ \frac3{13}\ge b+F(s'). \tag{2} $$

## The exponent bounds

If $u\ge\ell_0$, the quantile lower bound for high-medium bad pairs from the previous proof gives $b\ge u^2+m^2$ by integrating the first $\ell_0$ units of high rank. Convexity of $\phi$ and its tangent at $0.4$ give

$$ b+F(s')\ge u^2+m^2+\phi(0.4)+0.32(0.6-u-m)>0.270. $$

For the last bound minimize $m^2-0.32m$ at $m=0.16$, and use $u\ge\ell_0>0.405$ in the increasing function $u^2-0.32u$. This contradicts (2). Thus with $\Delta=\ell_0-m$ and $v=u-\Delta$ we may use

$$ b\ge u^2+v_+^2. \tag{3} $$

At descending medium rank $t$, the loss bound is $j(x)\le\log(4/3)-g(t)$ with $g(t)=\log(2-e^{-t})$. On $[0,\ell_0]$ its second derivative is $-2e^{-t}/(2-e^{-t})^2\le-3/4$. Subtracting $(3/8)t(\ell_0-t)$ leaves a concave function with the same endpoints, so

$$ g(t)\ge 0.709t+\tfrac38 t(\ell_0-t). $$

Here the chord slope $\log(4/3)/\ell_0$ exceeds $0.709$ as in the previous proof. Fix

$$ c=0.5945,\qquad r=0.3065,\qquad k=0.709,\qquad m_0=0.405. $$

Since $s'=1-\ell_0-v\ge c-v$ and $\log(4/3)<0.288$, the medium integrand in $F(s')$ at rank $t$ is at least $\psi_*((r-v+kt+J(t))_+)$, where $J(t)=(3/8)t(m_0-t)$ on $[0,m_0]$ and zero for greater $t$. This argument is nondecreasing in $t$, since $k-(3/8)m_0>0$ and the formula is continuous at $m_0$. Its integral from zero to $m$ is a convex function of $m$.

## Scalar comparison when $v\ge0$

Tangent at $m_0$ in this medium integral. Put $y=r-v$ and $z_0=r+km_0=0.593645$. The integral is at least

$$ \int_0^{m_0}\psi_*((y+kt+J(t))_+)\,dt-\psi_*(z_0-v)\Delta, $$

since $m=\ell_0-\Delta\ge m_0-\Delta$. By (3), $b\ge(v+\Delta)^2+v^2$. Completing the square in $\Delta\ge0$ in (2) leaves the lower bound

$$ \phi(c-v)+2v^2+\int_0^{m_0}\psi_*((y+kt+J(t))_+)\,dt
 -\tfrac14(\psi_*(z_0-v)-2v)_+^2. \tag{4} $$

The integral of the untruncated quadratic $\psi(y+kt)$ is

$$ Q_y=m_0(y-y^2/2)+\frac{k m_0^2}{2}(1-y)-\frac{k^2m_0^3}{6}. $$

The integral in (4) is at least $Q_y-0.00036$ for all $v\ge0$. Truncating negative arguments only helps, and dropping $J(t)\ge0$ gives a lower count for the increasing function $\psi_*$. The remaining loss from upper truncation at $0.56$ is at most $0.44(z_0-0.56)^2/(2k)<0.00036$, by the tangent to $\psi$ at $0.56$. When $0.05\le v\le r$, there is no clipping even with $J(t)$ included, because $z_0-0.05+(3/8)m_0^2/4<0.56$. The arguments are nonnegative and $\psi'$ is at least $0.44$ there, so the medium integral is at least $Q_y+0.44(3/8)m_0^3/6>Q_y+0.00182$. For $v\ge r$ there is no upper clipping and the integral is at least $Q_y$.

For the other terms of (4), use the tangent to $\psi$ at $z_0$ to get $(\psi_*(z_0-v)-2v)_+\le(0.418-2.406v)_+$. Since $\phi''(x)=1-x\ge1-c$ on $[0,c]$, its tangent at $0.42$ can be augmented by $0.20275(c-v-0.42)^2$. Combining these two bounds with $Q_y$ gives a lower polynomial

$$ A'-B'v+2.00025v^2-\tfrac14(0.418-2.406v)_+^2, \tag{5} $$

where

$$\begin{aligned}
 A'&=\phi(0.42)+\phi'(0.42)(c-0.42)+0.20275(c-0.42)^2+Q_r>0.27979,\\
 B'&=\phi'(0.42)+0.4055(c-0.42)+m_0(1-r)-k m_0^2/2<0.62529.
\end{aligned}$$

The ordinary quadratic in (5) is greater than $0.27979-0.62529^2/8.001>0.2309$. Where the square is active, (5) is at least $0.236109-0.122436v+0.553041v^2$, whose minimum is greater than $0.22932$. On $0\le v\le0.05$ this last quadratic decreases and is greater than $0.23136$ at $0.05$. Subtracting the cap loss $0.00036$ therefore still exceeds $3/13$. For $0.05\le v\le r$, add the medium curvature gain $0.00182$ to the minimum $0.22932$. For $v\ge r$, the square in (5) is inactive and no medium cap loss is needed. Each range contradicts (2).

## Scalar comparison when $v<0$

Put $w=-v$. If $w\ge0.21$ then $s'\ge c+w>0.8$, and $\phi(0.8)>3/13$ already contradicts (2). For $w<0.21$ use just the linear medium bound, dropping $J$. Tangent at $m_0-w$ in the integral with $y=r+w$ and use $m\ge m_0-w-u$. The tangent value of its integrand is $\psi(0.56)=0.4032$ because $r+w+k(m_0-w)\ge z_0>0.56$. By $b\ge u^2$, completing the square in $u$ then gives

$$ b+F(s')\ge\phi(c+w)+\int_0^{m_0-w}\psi_*(r+w+kt)\,dt-0.4032^2/4. $$

This lower bound is increasing in $w$. Its derivative wherever defined is at least $\phi'(c)-0.4032>0$, because the integrand is nondecreasing in its offset and the moving endpoint removes at most $0.4032$ per unit. At zero the bound is at least $\phi(c)+Q_r-0.00036-0.4032^2/4>0.239>3/13$. This is the final contradiction. As in the previous proof, it excludes any sequence of integer-cover violations at sufficiently large $n$.

## A bound at any fixed density

If $n/M\to a\in(0,1/2]$, the same argument gives

$$ \frac{\tau(A,I)}n\le \max\left\{2,1+\sqrt{\frac{10(1-a)}{13a}}\right\}+o(1). $$

Indeed, if the capped objective is at least $c_1n-o(M)$ for $c_1\ge2$, replace $2a$ by $c_1 a$ in the centered source bound. Optimizing over $\lambda\ge(h-1)_+$ then gives $\lambda+D\le1-a(c_1-1)^2/(1-a)-(1-h)_+$. For $h\le1$ this follows by substituting $\lambda=0$ as before. For $h=1+y\ge1$ the upper bound after substituting $\lambda=y$ differs from $1-a(c_1-1)^2/(1-a)$ by $2(2-c_1)y-(1-a)y^2/a\le0$. Choosing the displayed $c_1$ makes the centered upper budget at most $3/13$. All the scalar estimates above depend only on this upper budget, so they again give a contradiction. The rounding cost is $o(n)$ at fixed positive density.
