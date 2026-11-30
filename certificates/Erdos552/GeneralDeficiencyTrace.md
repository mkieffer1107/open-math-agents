# Missing common neighbors at general deficiency

Let $G$ be a simple $k$-regular four-cycle-free graph on
$$
n=k(k-1)+1+d
$$
vertices. Let $A$ be its adjacency matrix and put $q=k-1$. The graph $D$ on the same vertices joins distinct points having no common neighbor in $G$. Its degree is $d$, and the two matrices satisfy
$$
A^2=qI+J-D,\qquad AD=DA.
$$
All traces below treat one copy of the constant vector as principal. Write $s$ for the sum of the signs of the remaining adjacency eigenvalues, with $\operatorname{sign}(0)=0$.

## A local inequality

An edge is bare if it belongs to no triangle. Write $t(v)$ for the number of bare edges at $v$. Then $t(v)\equiv k\pmod2$ and $t(v)\le d$. The remaining $d-t(v)$ neighbors of $v$ in $D$ are its far vertices, at distance greater than two in $G$. Every edge $uv$ lying in a triangle satisfies
$$
t(u)+t(v)\le d.
$$
Indeed, around $v$ the blocks $N(w)\setminus N[v]$, indexed by $w\in N(v)$, partition its distance-two sphere. Let $u'$ be the neighbor matched to $u$ inside $N(v)$. A bare neighbor of $u$ lies in the block of $u$, has no neighbor there, and cannot have a neighbor in the block of $u'$. It has only $u$ as a neighbor in $N[v]$ and at most one neighbor in each of the $k-2$ other blocks. Therefore it must have a neighbor among the $d-t(v)$ far vertices. Two bare neighbors of $u$ cannot be adjacent to the same far vertex. This proves the inequality.

In particular the set $S=\{v:2t(v)>d\}$ induces only bare edges. If its maximum internal degree is at most $b$, the least eigenvalue bound $\lambda_{\min}(A)\ge-\sqrt{q+d}$ applied to its indicator gives
$$
|S|\le n\frac{b+\sqrt{q+d}}{k+\sqrt{q+d}}.
$$
To see this, subtract $(|S|/n)\mathbf1$ from the indicator. The quadratic form of $A$ is at least $k|S|^2/n-\sqrt{q+d}(|S|-|S|^2/n)$ and at most $b|S|$.

## The small-deficiency regime

If $1\le d<q$, every nonprincipal adjacency eigenvalue is nonzero and $s\equiv n-1\pmod2$. Put $B=\sum_v t(v)$ and $E_d=d(1+\sqrt{4d-3})/2$. An absolutely convergent nonnegative trace expansion gives
$$
s=-\frac{k}{\sqrt{q-d}}+\frac{B}{2q^{3/2}}+R,\qquad
0\le R\le\frac{3nE_d}{8q^{5/2}(1-d/q)}.
$$
To see the improvement from $d^2$ to $E_d$, note that every entry of $DAD$ counts the adjacency incidences between two sets of size $d$. If the $d$ row sums of this submatrix of $A$ are $a_i$, then $\sum_i a_i(a_i-1)\le d(d-1)$ by four-cycle avoidance, even when the sets overlap. Cauchy's inequality gives $\sum_i a_i\le E_d$. Since $D^{j-2}$ has row sums $d^{j-2}$, cyclic invariance of trace now gives
$$
0\le\operatorname{tr}(AD^j)=\operatorname{tr}[(DAD)D^{j-2}]\le n E_d d^{j-2}\qquad(j\ge2).
$$
Expand $(qI-D)^{-1/2}$ and use $\operatorname{tr}(AD)=B$ to obtain the claimed bound. The error after the linear term is $O(d^{3/2}/\sqrt{k})$ for $d=o(k)$, tending to zero for $d=o(k^{1/3})$. The mean bare degree still has to be bounded separately.

More generally, if the first $m\ge1$ traces $\operatorname{tr}(AD^j)$ are known, the tail after them is at most
$$
\frac{n E_d d^{m-1}}{q^{m+3/2}(1-d/q)}.
$$
For fixed $m$ this tends to zero whenever $d=o(k^{(2m-1)/(2m+1)})$. Thus finitely many known mixed moments suffice to pin down the signature to an interval of length $o(1)$ throughout every power range $d=O(k^{1-\varepsilon})$, with the number of moments depending on $\varepsilon>0$. If $d\le cq$ for fixed $c<1$, $O_c(\log k)$ known moments suffice by the geometric factor. These are conditional approximation statements. The moments themselves vary with the graph.

**A quintic leave.** For $d=5$ and $k>5$ odd, all bare degrees are one or three. A vertex with five bare edges would have a triangle-neighbor but no far vertex, contradicting the local inequality and odd parity. The set $S$ of vertices of bare degree three has maximum internal degree three, so $|S|\le k^{3/2}+O(k)$. Now $B=n+2|S|$ and
$$
-\sqrt{k}/2-O(k^{-1/2})\le s\le-\sqrt{k}/2+1+O(k^{-1/2}).
$$
Since $n$ is even, $s$ must be odd. For example, take integers $m$ even and large, and odd degrees $k$ for which $m+\varepsilon\le\sqrt{k}/2\le m+1-\varepsilon$, where $0<\varepsilon<1/2$ is fixed. The only possible integer in that interval for $s$ is $-m$, a contradiction. Between $4m^2$ and $4(m+1)^2$ the excluded proportion for these even $m$ tends to $1-2\varepsilon$. The even $m$ intervals account for asymptotically half of odd degrees. Taking $\varepsilon$ arbitrarily small shows that the ruled-out degrees have lower density at least one half among odd degrees. At these degrees $R(C_4,K_{1,(k-1)^2+5})\le k^2-k+6$ since a vertex of degree $k+1$ or more cannot occur at this order when $k>6$.

## A uniform estimate at linear deficiency

On the orthogonal complement of the constant vector the simultaneous eigenvalues satisfy $\mu=q-\theta^2$, where $\theta$ is an adjacency eigenvalue and $\mu$ a leave eigenvalue. This gives, for every $d$ and all $k\ge2$,
$$
\left|s+\frac{k}{\sqrt q}-\frac{B-kd}{2q^{3/2}}\right|
\le\frac{nd-d^2}{q^2},
\qquad
\operatorname{nullity}(A)\le\frac{nd-d^2}{q^2}.
$$
Indeed, put $u=|\theta|/\sqrt q$. For $\theta\ne0$ the error when replacing $\operatorname{sign}(\theta)$ by $(\theta/\sqrt q)(1+\mu/(2q))$ has magnitude
$$
1-u(1+(1-u^2)/2)=\tfrac12(u-1)^2(u+2)\le(1-u^2)^2.
$$
At $\theta=0$ the error vanishes under the stated sign convention. Sum the inequalities and use $\sum_{\perp}\mu^2=\operatorname{tr}D^2-d^2=nd-d^2$. Each zero eigenvalue contributes $q^2$ to this last sum, proving the nullity bound. More generally the number of nonprincipal leave eigenvalues with $|\mu|\ge\varepsilon q$ is at most $(nd-d^2)/(\varepsilon q)^2$. If $d>q$, the leave must be connected, since a second eigenvalue $d$ would give $\theta^2=q-d<0$.

The exact-order reduction for the unbounded-deficit problem uses $n=k^2+ak$, hence $d=(a+1)k-1$. In this range the displayed error and nullity bounds are $O_a(k)$. [Exact-order reduction](EvenRegularReduction.md)

## Sharpness at the exact test orders

For every fixed positive even $a$, take $Q=2^h>a$, put $k=Q-a$ and choose any $k$-element subset $U$ of $\mathbb F_Q^\times$. The vertices are the pairs $(x,y)\in U\times\mathbb F_Q$. Join $(x,y)$ to $(z,w)$ when $y+w=xz$. This relation is symmetric. Since $x\ne0$ it never gives a loop, including within a column of constant $x$. Every vertex has exactly one neighbor in every column, so the graph is $k$-regular on exactly $kQ=k^2+ak$ vertices. A common neighbor of $(x,y),(x',y')$ must satisfy $(x-x')z=y-y'$. This determines at most one $z$ for distinct first coordinates. Equal first coordinates and unequal second coordinates give no solution. Thus the graph is four-cycle-free. In particular its deficiency is $(a+1)k-1$.

On functions constant on each column, adjacency sums the column values. This gives at least $k-1$ independent kernel vectors. Hence the linear order of the nullity bound is attained at the exact orders, for arbitrarily large fixed $a$.

Even the linear error in the sign estimate can occur. Set $a=2$, $Q\ge8$ and $U=\mathbb F_Q\setminus\{0,1\}$. For each additive character $\chi$ of $\mathbb F_Q$, the functions $g(x)\chi(y)$ form an invariant subspace. Adjacency acts there by the matrix $(\chi(xz))_{x,z\in U}$. These subspaces span all functions on the graph by character orthogonality.

The trivial character gives $J_k$. For a nontrivial character, the full symmetric matrix $W=(\chi(xz))_{x,z\in\mathbb F_Q}$ satisfies $W^2=QI$. Its trace vanishes because squaring permutes the field and the character sum vanishes. Thus its eigenvalues $\pm\sqrt Q$ have equal multiplicity. Put $H=W[\{0,1\},\{0,1\}]$. The complementary principal-minor identity applied to $(\lambda I-W)^{-1}=(\lambda I+W)/(\lambda^2-Q)$ gives
$$
\det(\lambda I-W[U,U])=(\lambda^2-Q)^{Q/2-2}\det(\lambda I+H).
$$
The identity holds first away from the roots of $\lambda^2-Q$ and hence as a polynomial. The three entries of $H$ off its bottom-right corner are one, and the remaining entry is $\chi(1)$. For the $Q/2-1=k/2$ nontrivial characters with $\chi(1)=1$, the two remaining eigenvalues of $W[U,U]$ are $-2$ and zero. For the $Q/2$ characters with $\chi(1)=-1$, they are $\pm\sqrt2$.

The full graph consequently has nullity $k-1+k/2$ and nonprincipal sign sum $s=-k/2$. In the signed approximation error, all eigenvalue pairs cancel. The remaining $k/2$ eigenvalues $-2$ each contribute
$$
-1+\frac{2}{\sqrt q}\left(1+\frac{1-4/q}{2}\right).
$$
The error is therefore $-k/2+O(\sqrt k)$. This rules out an $o(k)$ uniform bound for that first-moment error at the exact test order $k^2+2k$. The examples realize infinitely many degrees at each even $a$. Erdős's question asks for infinitely many excluded degrees for every $a$, which could occur on other subsequences.

The same examples give a lower bound on how many terms this particular expansion needs. Even after taking $m=o(k)$ terms beyond the constant, the signed error is $-(1-o(1))k/2$. To prove this, subtract the principal contribution before truncating and pair opposite adjacency eigenvalues. For each remaining eigenvalue $-2$, the magnitude of the truncated approximation is
$$
\frac{2}{\sqrt q}\sum_{j=0}^m\frac{\binom{2j}j}{4^j}(1-4/q)^j
\le \frac{4\sqrt{m+1}}{\sqrt q}.
$$
Here the coefficients are bounded by $1/\sqrt{j+1}$, by induction from the ratio $(2j+1)/(2j+2)$. The true sign is $-1$ for each of the $k/2$ unmatched eigenvalues. Thus sublinearly many exact mixed moments, inserted with these Taylor coefficients, still leave linear error at these orders.

The same phenomenon persists for arbitrarily large fixed $a$. Let $a=2^e$, $Q=a^h$ with $h\ge2$, and omit precisely the subfield $T=\mathbb F_a$ from the columns. The complementary-minor formula becomes
$$
\det(\lambda I-W[U,U])=(\lambda^2-Q)^{Q/2-a}\det(\lambda I+W[T,T]).
$$
Exactly $Q/a-1=k/a$ nontrivial additive characters of $\mathbb F_Q$ restrict trivially to $T$, since these characters are the nontrivial characters of the additive quotient by $T$. Their small matrix is $J_a$. Each contributes one unmatched eigenvalue $-a$ and $a-1$ zeros. For every character with nontrivial restriction, the small matrix squares to $aI$ and has trace zero by the same field argument, giving balanced eigenvalues $\pm\sqrt a$. Thus
$$
s=-k/a,\qquad \operatorname{nullity}(A)=k-1+(a-1)k/a.
$$
For fixed $a$ and $h\to\infty$, the contribution of each $-a$ to the truncated approximation has magnitude at most $2a\sqrt{m+1}/\sqrt q$ once $q\ge a^2$. The signed error is $-(1-o(1))k/a$ for every $m=o(k)$.

The [finite replay](verify_linear_deficiency.py) constructs the 48-vertex example at $Q=8$, checks every common-neighbor pair, and compares all 48 adjacency power sums with the stated spectrum. Newton's identities make these power sums a complete check of the characteristic polynomial.
