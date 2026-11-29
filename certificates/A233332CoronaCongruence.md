# A congruence for first coronas of rhombi

**Theorem.** For $n\ge 3$ and $1\le k\le\lfloor n/2\rfloor$, the number $A(n,k)$ of first coronas of the fixed rhombus with angles $k\pi/n$ and $(n-k)\pi/n$ satisfies

$$
A(n,k)\equiv n-2\pmod{2^{n-3}}.
$$

This proves the congruence conjectured in OEIS A233332. [OEIS A233332](https://oeis.org/A233332)

## Jeffery's sum

Let $t=(t_0,t_1,t_2,t_3)$ range over $\{1,\ldots,n-1\}^4$, with subscripts read modulo four. Put $\theta_0=\theta_2=k$ and $\theta_1=\theta_3=n-k$. The four available angles, in units of $\pi/n$, are

$$
e_i=\theta_i+t_{i-1}-t_i,\qquad \sum_i e_i=2n.
$$

Let $f_n(e)$ count the ordered compositions of $e$ into parts between $1$ and $n-1$, with $f_n(0)=1$ and $f_n(e)=0$ for negative $e$. Jeffery's formula is $A(n,k)=\sum_t W(t)$, where $W(t)=\prod_i f_n(e_i)$. Each $e_i$ is strictly smaller than $2n$, since $\theta_i\le n-1$ and $t_{i-1}-t_i\le n-2$. [L. E. Jeffery, *On the Number of Coronas of a Fixed Rhombus with Characteristics of n-Fold Symmetry in ℝ²*, pp. 3–4](https://oeis.org/A233332/a233332_5.pdf)

## Divisibility for a single sector

For $1\le e<n$, every composition is allowed, so $f_n(e)=2^{e-1}$. At $e=n$ only the single part $n$ is forbidden, giving $f_n(n)=2^{n-1}-1$.

If $e=n+d$ with $1\le d<n$, a forbidden composition has exactly one part at least $n$. That part has size $n+h$, with $h\ge0$, and is flanked by two unrestricted, possibly empty compositions. Writing $C(z)=(1-z)/(1-2z)$ for the generating function of unrestricted compositions, the number of forbidden compositions is

$$
[z^d]\,\frac{C(z)^2}{1-z}
=[z^d]\,\frac{1-z}{(1-2z)^2}
=(d+2)2^{d-1}.
$$

Thus $f_n(n+d)=2^{n+d-1}-(d+2)2^{d-1}$ is divisible by $2^{d-1}$.

## Pairing the cores

The case $n=3$ has modulus one. Assume $n\ge4$ and omit tuples with a negative sector, which have weight zero. If all four $e_i<n$, then $W(t)=2^{2n-s}$, where $s\le4$ is the number of positive sectors. This vanishes modulo $2^{n-3}$.

Suppose exactly one sector is at least $n$, and write it as $n+d$. Let $s\le3$ be the number of positive sectors among the other three. These three contribute $2^{n-d-s}$. For $d=0$ this is already divisible by $2^{n-3}$. For $d\ge1$, the preceding sector calculation shows that

$$
2^{(d-1)+(n-d-s)}=2^{n-1-s}\mid W(t),
$$

so $2^{n-4}\mid W(t)$. The half-turn $t_i\mapsto t_{i+2}$ preserves the weight since it also sends $e_i$ to $e_{i+2}$. It has no fixed point among tuples with a unique sector at least $n$, as a fixed tuple has equal opposite sectors. Each two-element orbit therefore contributes a multiple of $2^{n-3}$.

## Counting the surviving tuples

If two sectors are at least $n$, the sum $2n$ forces both to equal $n$ and both remaining sectors to be zero. These are exactly the tuples for which

$$
t_i\equiv t_{i-1}+\theta_i\pmod n\quad\text{for every }i,
$$

with all four parameters in $\{1,\ldots,n-1\}$. Indeed, the congruences force each $t_i$ to be the positive representative of the indicated nonzero residue. The sum $t_{i-1}+\theta_i$ lies between $2$ and $2n-2$, so its difference from $t_i$ is either zero or $n$.

Choose $r=t_3$. The residues of $t_0,t_1,t_2,t_3$ are respectively $r+k,r,r+k,r$ modulo $n$. Exactly one of the $n-1$ possible values of $r$ is excluded, namely $n-k$, which would give a zero residue. The other $n-2$ choices each give one tuple. Its weight is $f_n(n)^2=(2^{n-1}-1)^2\equiv1\pmod{2^{n-3}}$. Summing these contributions proves the theorem.
