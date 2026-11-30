# A linear bound on replacing vertices of a polarity graph

Let a projective plane of order $q$ admit a polarity. Start with its simple polarity graph, delete $t$ points, and delete any edges among the retained points. Adjoin $s>t$ new vertices, with arbitrary edges incident to them. If $r$ is a nonnegative integer and $q\ge100(r+2)^2$, then a four-cycle-free graph obtained this way with minimum degree at least $q-r$ must have $s>q/50$.

Thus a sequence with minimum degree $q-o(\sqrt q)$ and more new vertices than deleted points must add a positive fraction of $q$ vertices. The result applies to modifications of a known polarity graph. Erdős Problem 552 permits arbitrary four-cycle-free graphs. [Earlier extension bound](PolarityExtensions.md)

For net growth of order $q$ the required modification is larger. Suppose $q\to\infty$, $r=o(\sqrt q)$ and $s-t\ge c q$ for some fixed $c>0$. Then

$$\liminf\frac{s}{q^{4/3}}\ge (c/2)^{2/3}.$$

## The old neighbors of a new vertex

Write $X$ for the new vertices and $U$ for the deleted points. For $x\in X$, let $L_x$ be its set of retained old neighbors. Any two $L_x$ meet in at most one point, since two shared points would complete a four-cycle. A deleted point $v$ has a polar line of size $q+1$, so at most one $L_x$ meets it in more than $(q+2)/2$ points. Because $s>t$, there is an $x$ whose $L_x$ meets every deleted polar line in at most $(q+2)/2$ points.

Fix this $x$, write $L=L_x$ and $h=|L|$, and put $m_v=|L\cap v^\perp|$ for each original point $v$. Any pair of points of $L$ determines exactly one polar line, so

$$
h(h-1)=\sum_v m_v(m_v-1).
$$

For each retained $v$, let $j_v$ be its number of new neighbors. At least $q-r-j_v$ old edges incident to $v$ survive. Counting all $q+1$ original polarity incidences, including an absolute loop when present, there are at most $r+1+j_v$ lost incidences at $v$. At most one neighbor in $L$ survives at a retained $v$, again by four-cycle avoidance. In particular $m_v\le r+2+j_v$ at retained points.

At least $(m_v-1)_+$ incidences from each original point into $L$ were lost. This applies also to a deleted point, whose incidences all disappeared. By symmetry, count the losses at the endpoints in $L$. Each other new vertex has at most one neighbor in $L$, so the sum of $j_v$ over $v\in L$ is at most $h+s-1$. Also each pair of new vertices shares at most one retained neighbor. Hence

$$
\sum_v(m_v-1)_+\le(r+2)h+s-1,
\qquad
\sum_{v\notin U}\binom{j_v}{2}\le\binom{s}{2}.
$$

For $m\le r+2+j$ one has

$$
m(m-1)\le(2r+4)(m-1)_+ +16\binom j2.
$$

If $m\le2r+4$ the first term suffices. Otherwise $j>m/2$ and $j\ge2$, so $m(m-1)<4j^2\le16\binom j2$. It follows that the retained polar lines contribute at most $(2r+4)((r+2)h+s-1)+16\binom{s}{2}$ to the ordered-pair sum.

## Concentrating incidences on the deleted lines

Separate the deleted polar lines meeting $L$ in at least $3\sqrt h$ points. Suppose there are $\ell$ such lines and let $I$ be their total incidences with $L$. If $a_u$ counts these incidences at $u\in L$, then $\sum a_u=I$ and $\sum a_u(a_u-1)\le\ell(\ell-1)$, since two lines meet in at most one point. Cauchy–Schwarz gives $I^2\le h(I+\ell(\ell-1))$, so $I\le h+\ell\sqrt h$. On the other hand $I\ge3\ell\sqrt h$. Consequently $I\le3h/2$. Each such line has at most $(q+2)/2$ points in $L$ by the choice of $x$, and their ordered-pair contribution is at most $3(q+2)h/4$. The other deleted lines contribute at most $9th$, since each intersection there has fewer than $3\sqrt h$ points.

Combining the two contributions gives

$$
h(h-1)\le (2r+4)((r+2)h+s-1)+16\binom{s}{2}
          +\frac{3(q+2)}4 h+9th.
$$

Suppose $s\le q/50$. We have $r\le q/100$ and $h-1\ge q-r-s\ge97q/100$, since $x$ has at most $s-1$ new neighbors. In particular $(s-1)/h\le1/48$. After division by $h$, the first term on the right is at most $q/50+q/1000$ and the second at most $q/250$. The third is at most $3q/4+q/200$ because $q\ge400$. The last is at most $9q/50$. Their sum is at most $96q/100$, contradicting $h-1\ge97q/100$.

## Counting all new neighborhoods together

Put $v_0=q^2+q+1-t$, the number of retained old vertices. For an original point $v$, let $E_v$ be the set of old endpoints of the lost polarity incidences at $v$, and set $K_v=|E_v|$. This includes the absolute loop at an absolute point. If $v$ was deleted, $K_v=q+1$. If it was retained, $K_v\le r+1+j_v$ as above. For each new vertex $x$, put $h_x=|L_x|$ and let $e_{vx}=|E_v\cap L_x|$. At most one incidence from $v$ into $L_x$ survives, so $|v^\perp\cap L_x|\le1+e_{vx}$. Any pair of endpoints in $E_v$ appears in at most one $L_x$. Therefore

$$
\sum_x h_x(h_x-1)\le \sum_v K_v(K_v-1)+2\sum_{v,x}e_{vx}.
$$

The symmetry of lost incidences gives $\sum_{v,x}e_{vx}=\sum_{v\notin U}j_vK_v$. Write $H=\sum_x h_x=\sum_{v\notin U}j_v$ and $B=\sum_{v\notin U}\binom{j_v}{2}$. The deleted points contribute $tq(q+1)$ to the first sum. The retained points contribute to the two sums together at most

$$
\sum_{v\notin U}(r+1+j_v)(r+3j_v)=r(r+1)v_0+(4r+6)H+6B.
$$

Here $B\le\binom s2$. Thus

$$
\sum_x h_x(h_x-4r-7)\le tq(q+1)+r(r+1)v_0+3s(s-1).
$$

Let $u_x$ count the new neighbors of $x$ and put $Q=q-r$. Since $h_x+u_x\ge Q$, expanding the square $(h_x-Q)^2$ shows that for $q\ge3r+4$,

$$
h_x(h_x-4r-7)\ge Q(Q-4r-7)-(2Q-4r-7)u_x
\ge q^2-(6r+7)q-2q u_x .
$$

Counting pairs in the new neighborhoods gives $\sum_x u_x(u_x-1)\le s(s-1)$. The mean of the $u_x$ is therefore at most $\sqrt s+1/2$ by the mean-square inequality. Combining the bounds yields

$$
(s-t)q^2\le tq+r(r+1)(q^2+q+1-t)+3s(s-1)+(6r+8+2\sqrt{s})sq.
$$

To see the asymptotic consequence, take any subsequence on which $s/q^{4/3}$ is bounded and divide by $q^3$. With $t<s$ and $r=o(\sqrt q)$ the right side is $2(s/q^{4/3})^{3/2}+o(1)$. Since the left side is at least $c$, this proves the stated lower bound on the limit inferior.

## Allowing new edges between old points

Now permit edges to be added between retained old points even when they were absent from the polarity graph. Let $F$ be the number of such edges. Suppose $s=O(q)$, $s-t\ge cq$ for a fixed $c>0$, and $r=o(\sqrt q)$. Then

$$\liminf\frac{F}{q^2}\ge c/2.$$

Indeed, let $b_v$ be the number of added old-to-old edges incident to a retained $v$. The upper bound for lost original incidences becomes $K_v\le r+1+j_v+b_v$. Counting pairs of lost endpoints across new neighborhoods still applies. In the aggregate calculation, replacing $(r+1+j_v)(r+3j_v)$ by $(r+1+j_v+b_v)(r+3j_v+b_v)$ adds at most

$$
(2r+1)\sum_v b_v+4\sum_v j_vb_v+\sum_v b_v^2.
$$

The order of the final graph is $q^2+O(q)$. Counting disjoint sets of two-step endpoints as before gives maximum degree at most $(|V(G)|-1)/(q-r-1)=(1+o(1))q$. Thus $\sum_v b_v^2\le (1+o(1))q\sum_v b_v=(2+o(1))qF$. Also $\sum_v j_v^2\le \sum_x h_x+2\binom s2=O(q^2)$. On any subsequence with $F=O(q^2)$, Cauchy–Schwarz gives $\sum_v j_vb_v=O(q^{5/2})$, while $(2r+1)\sum_v b_v=o(q^3)$. All terms in the preceding aggregate bound besides $2qF$ are $o(q^3)$ on the right of the bound for $(s-t)q^2$. Dividing by $q^3$ gives $c\le (2+o(1))F/q^2+o(1)$. This proves the lower bound on the limit inferior.
