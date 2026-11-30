# An infinite defect-two obstruction and exact four-cycle versus star Ramsey numbers

Write $f(n)=R(C_4,K_{1,n})$, with $n$ the number of leaves. For every odd integer $q\ge5$ with $q+1$ nonsquare, one has

$$f(q^2+2)\le q^2+q+3.$$

The proof below applies to $q\ne11$. The case $q=11$ was proved by the deficiency-cycle classification and the verified lift tests. Even $q\ge4$ give the same upper bound by the degree parity argument below. A subsequent fixed-point argument closes the square exception as well, so the upper bound holds for every integer $q\ge4$. [Previous case at 123 leaves](HexagonLift.md) · [Proof for square degree](FixedCycles.md)

For every $j\ge3$ put $r=2^j$ and $q=r-1$. Then

$$\boxed{f(q^2+2)=q^2+q+3.}$$

The first three instances have 51, 227 and 963 leaves, with Ramsey numbers 59, 243 and 995. At 51 leaves the value was previously proved by Zach and independently verified by Quantavane. At 963 leaves the earlier finite norm calculation gave the upper bound. The current proof uses the same missing-common-neighbor matrix as those upper bounds and replaces the finite norm scans by local square tests and a fixed-point count. The construction uses the $r^2-1$ host of Zhang, Chen and Cheng, whose stated exact family at $(r-1)^2+t$ has $t=1,0,-2$. Parsons' prime-power square results concern $q^2$ and $q^2+1$. [Zach at 51 leaves](https://github.com/zach7036/c4-star-ramsey/blob/main/R_C4_K1_51.md) · [Independent check at 51 leaves](https://quantavane.com/achievements/theorems/erdos-problem-552-r-c4-k1-39-46-and-r-c4-k1-51-59-proved-independently/) · [Earlier norm scans](DefectTwo.md) · [Zhang–Chen–Cheng](https://doi.org/10.1016/j.ffa.2016.11.012) · [Parsons](https://doi.org/10.1090/S0002-9947-1975-0396317-X)

## From minimum degree to deficiency two

Take $N=q^2+q+3$. A graph on $N$ vertices whose complement avoids $K_{1,q^2+2}$ has minimum degree at least $q+1$. If the graph is four-cycle-free, then the sets $N_G(u)\setminus\{v\}$ for $u\in N_G(v)$ are disjoint. Each has at least $q$ vertices. Consequently $d_G(v)q\le N-1=(q+1)q+2<(q+2)q$ for $q\ge3$. The graph is therefore $(q+1)$-regular. If $q$ is even, this is impossible since both $N$ and $q+1$ are odd.

Let $A$ be its adjacency matrix and let $D$ join distinct vertices with no common neighbor. Every pair of distinct vertices has at most one common neighbor. The disjoint sets above now cover exactly $(q+1)q$ vertices other than $v$, so $D$ is 2-regular, a union of cycles. With $J$ the all-ones matrix we have

$$A^2=qI+J-D.$$

The matrices $A,D$ commute since $A$ commutes with $J$. The all-ones vector has $A$-eigenvalue $q+1$ and $D$-eigenvalue $2$. On the orthogonal complement of that vector, an $A$-eigenvalue in a $D$-eigenspace of eigenvalue $\mu=\zeta+\zeta^{-1}$ satisfies $\theta^2=q-\mu$, with $\zeta$ a root of unity. If $q-\mu$ is nonsquare in $\mathbb Q(\mu)$, then $\theta$ and $-\theta$ are conjugate over that field. The characteristic polynomial of $A$ has integer coefficients, so their multiplicities agree. They both belong to the same $D$-eigenspace on the orthogonal complement, since there $\mu=q-\theta^2$ and $|\theta|\le\sqrt{q+2}<q+1$. The corresponding contributions to the trace of $A$ cancel.

## Local square tests for odd $q$

Let $m$ be the order of $\zeta$, put $\mu=\zeta+\zeta^{-1}$ and suppose $q-\mu=\alpha^2$ in $\mathbb Q(\mu)$. The root $\alpha$ is an algebraic integer. We test this equation at a place above 2. Roots of unity of odd order are in unramified extensions of $\mathbb Q_2$ and retain their order on reduction. This follows by choosing a residue field containing the roots and lifting the simple roots by Hensel's lemma.

**Odd order.** If $m$ is odd, take $j$ with $2j\equiv1\pmod m$ and let $\nu=\zeta^j+\zeta^{-j}$. Then $\nu^2=\mu+2$. Work in the ring of integers of the unramified field containing $\zeta$. Since $q$ is odd, reducing modulo 2 gives $\alpha\equiv1+\nu\pmod2$, by uniqueness of square roots in the residue field. Squaring this congruence gives

$$q-\mu\equiv(1+\nu)^2=\mu+3+2\nu\pmod4.$$

After division by 2 and reduction, $\overline\nu^{\,2}+\overline\nu=(q-3)/2\pmod2$. If $q\equiv3\pmod4$, then $\overline\nu\in\{0,1\}$. An odd-order root $a$ with $a+a^{-1}$ equal to 0 or 1 in characteristic two has order 1 or 3, respectively. Thus $m\in\{1,3\}$. If $q\equiv1\pmod4$, then $\overline\nu^2+\overline\nu+1=0$. Writing $a=\overline{\zeta^j}$ and multiplying the latter equation by $a^2$ gives $a^4+a^3+a^2+a+1=0$. Thus $m=5$. In that case the degree-two norm of $q-\mu$ is $q^2+q-1$, since $\mu^2+\mu-1=0$. It lies strictly between $q^2$ and $(q+1)^2$ for $q\ge5$, so $q-\mu$ is nonsquare after all.

**Twice odd order.** Write $m=2u$ with $u$ odd. Then $\zeta=-\eta$ with $\eta$ of order $u$. Put $\lambda=\eta+\eta^{-1}$ and take $\nu=\eta^j+\eta^{-j}$ with $2j\equiv1\pmod u$. We have $\mu=-\lambda$ and $\nu^2=\lambda+2$. The same lift $\alpha\equiv1+\nu\pmod2$ now gives

$$q+\lambda\equiv(1+\nu)^2=\lambda+3+2\nu\pmod4.$$

Thus $\overline\nu=(q-3)/2\pmod2$. This leaves $m=2$ when $q\equiv3\pmod4$ and $m=6$ when $q\equiv1\pmod4$.

**A factor of 4 and an odd factor.** Write $m=2^a u$ with $a\ge2$ and odd $u>1$. Write $\zeta=\eta\xi$ with $\eta$ primitive of order $u$ and $\xi$ primitive of order $2^a$. Over the unramified field containing $\eta$, the element $\pi=1-\xi$ is a uniformizer of the extension generated by $\xi$. The translated cyclotomic polynomial $(1-T)^{2^{a-1}}+1$ is Eisenstein at 2, so the extension is totally ramified of degree $2^{a-1}$. In particular $2\equiv0\pmod{\pi^2}$.

Every integral element is congruent modulo $\pi$ to an integer of the unramified field, and its square is congruent modulo $\pi^2$ to the square of that representative. On the other hand

$$\mu\equiv\eta+\eta^{-1}+(\eta^{-1}-\eta)\pi\pmod{\pi^2}.$$

The coefficient of $\pi$ is a unit because $\overline\eta$ has odd order greater than one. An integer of the unramified field has valuation either zero or at least $2^{a-1}$ when nonzero. Hence the displayed nonzero term of valuation one cannot be canceled by any such integer. Thus $q-\mu$ is nonsquare even in this larger local field.

**Pure powers of 2.** The order $m=4$ gives $\mu=0$. Suppose $m=2^a\ge8$. The polynomial for $\mu$ at $a=3$ is $P_3(T)=T^2-2$. For larger $a$ set $P_{a+1}(T)=P_a(T^2-2)$, since $(\zeta+\zeta^{-1})^2-2=\zeta^2+\zeta^{-2}$. Each $P_a$ is even, satisfies $P_a(2)=2$, and reduces modulo 2 to its leading monomial. Its constant term is $2$ for $a\ge4$, by $P_a(0)=P_{a-1}(-2)$, and is $-2$ at $a=3$. Therefore $P_a$ is Eisenstein at 2. In the local field $\mathbb Q_2(\mu)$, the element $\mu$ is itself a uniformizer, the residue field is $\mathbb F_2$, and the ramification degree is at least 2. Any square root of $q-\mu$ would be a unit, congruent to 1 modulo $\mu$, and its square would be congruent to 1 modulo $\mu^2$. But $q-1$ is divisible by 2, so $q-\mu\equiv1-\mu\not\equiv1\pmod{\mu^2}$. This excludes orders $2^a\ge8$.

## The trace contradiction

If $q\equiv1\pmod4$, the only surviving possibilities are $q$ square, from $m=4$, and $q-1$ square, from $m=6$. They cannot both occur for $q\ge5$. If $q=d^2$, the noncancelling terms are multiples of $d$, so trace zero would require $d\mid q+1$, which is impossible for $d\ge2$. If $q-1=d^2$, the noncancelling spectrum is confined to the $D$-eigenspace of eigenvalue $1$. That eigenspace has even dimension, since each cycle of length divisible by 6 contributes exactly two such eigenvalues, and no other cycle contributes. Its trace is therefore a multiple of $2d$. But $d$ is even and $q+1=d^2+2$ is not divisible by $2d$. The trace again cannot vanish. If there is no surviving possibility, the trace is $q+1>0$.

If $q\equiv3\pmod4$ and $q\ge7$, the possible integer roots are those of $q-2,q+1,q+2$, from orders $1,3,2$, respectively. At most one is a square, since consecutive squares in this range differ by at least five. The hypothesis excludes $q+1$ square. If $q-2=d^2$, trace zero requires $d\mid q+1=d^2+3$. For $d\ge3$ this forces $d=3$ and $q=11$, which was handled separately. If $q+2=d^2$, trace zero requires $d\mid q+1=d^2-1$, which is impossible. This proves the claimed upper bound.

## Constructing the matching lower bound for powers of two

In the orthogonal polarity graph of the projective plane over $\mathbb F_r$, use the usual dot-product polarity on triples of homogeneous coordinates. The absolute points form the line $x+y+z=0$, since in characteristic two $x^2+y^2+z^2=(x+y+z)^2$. Its pole is $[1:1:1]$ and is outside the line. Delete the line and its pole. Every retained vertex was nonabsolute and had degree $r+1$. Its polar line meets the deleted line at exactly one point, and it was not adjacent to the deleted pole. Thus the retained graph has $r^2-1$ vertices, is $r$-regular and is four-cycle-free. [The $r^2-1$ host](https://doi.org/10.1016/j.ffa.2016.11.012)

The host can also be constructed on the nonzero vectors of $\mathbb F_r^2$, joining $u,v$ when $\det(u,v)=1$. The relation is symmetric in characteristic two. Each vertex has $r$ neighbors. A pair of linearly independent vertices has a unique common neighbor by the two determinant equations, and a distinct proportional pair has none. The neighbors of $v$ are paired explicitly by $u\mapsto u+v$, and each pair is an edge.

At any vertex $v$ of this host, the subgraph induced by the $r$ neighbors is a matching and isolated vertices. Choose four of them as a union of components. Two matching edges suffice if available, and otherwise there are at least four isolated vertices since $r\ge8$. Delete $v$ and the other $r-4$ neighbors. A retained neighbor of $v$ loses only $v$. A retained vertex outside its neighborhood loses at most one neighbor, since it shares at most one neighbor with $v$ in the original graph. The resulting graph has $r^2-r+2=q^2+q+2$ vertices and minimum degree at least $r-1=q$. It witnesses $f(q^2+2)\ge q^2+q+3$. The matching upper bound follows from the local square tests for odd exponents $j$ and the fixed-point argument for even $j$.

The lower bound also follows from earlier results. Put $a=r^2-r+3$. The even-prime-power formula of Parsons at $r^2-(r-3)$ gives $f(a)=r^2+4$. Boza's inequality $f(2a+1-f(a))\ge a$ gives $f((r-1)^2+2)\ge r^2-r+3$. [Parsons, *Graphs from projective planes*, as quoted in Theorem 2.3 of Chen, Zhang and Zhang](https://ccj.pku.edu.cn/Article/DownLoad?id=679227200979013&type=ArticleFile) · [Boza, Corollary 7](https://arxiv.org/html/2409.12770v2)

An independent construction using the determinant model checked every pair of neighbors in the first six witnesses. Compile the [C++ verifier](verify_trimmed_affine.cpp) with a C++17 compiler. Pass the field order to select one graph. For the largest graph, passing `256 i 32` for each integer `i` from 0 through 31 partitions the pairs by their larger vertex index. Each part verifies the order, degrees and edge count independently.

Lean 4.33.1 also checked the two-color construction for every finite field of characteristic two with at least four elements. The theorem `Erdos552.TrimmedAffine.coloring` constructs the graph and excludes both the red four-cycle and the blue star. The kernel reported the standard axioms `propext`, `Classical.choice` and `Quot.sound` on source SHA-256 `07a770046942b50c9c94cb4bf4bb2130c32b7e267fa649cf8ce60f46101d97d8`. The upper-bound argument is the written one above. [Lean source](TrimmedAffine.lean)

| Field order | Star leaves | Witness vertices | Minimum degree | Edges | Pairs of neighbors checked |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 51 | 58 | 7 | 218 | 1,428 |
| 16 | 227 | 242 | 15 | 1,850 | 26,460 |
| 32 | 963 | 994 | 31 | 15,482 | 466,860 |
| 64 | 3,971 | 4,034 | 63 | 127,226 | 7,897,932 |
| 128 | 16,131 | 16,258 | 127 | 1,032,698 | 130,160,268 |
| 256 | 65,027 | 65,282 | 255 | 8,324,090 | 2,114,481,420 |

The same construction works for any even nonsquare order $r\ge8$ admitting a projective plane with polarity. Baer's theorem gives a line of $r+1$ absolute points. Its pole lies outside the line, since two distinct absolute points cannot be incident with one another's polar lines. In particular, a projective plane of order 12 with a polarity would imply $f(123)=135$ by the existing upper bound at 123. [Baer, *Polarities in finite projective planes*](https://doi.org/10.1090/S0002-9904-1946-08506-7) · [Upper bound at 123 leaves](HexagonLift.md)
