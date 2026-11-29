# The semiprime case of the Erdős–Surányi interval-product problem

Let \(\tau(A,I)\) be the minimum cardinality of a subset \(B\) of an interval \(I\) of \(M=\max A\) consecutive integers for which \(\prod A\mid\prod B\). Write \(g(n)\) for the supremum of \(\tau(A,I)\) over sets of \(n\) distinct integers greater than one and all such intervals. Write \(g_2(n)\) for the same supremum when every member of \(A\) has exactly two prime factors counted with multiplicity. In particular prime squares are allowed. The at-most cardinality convention gives a well-defined optimization problem. We use positive intervals throughout. An interval containing zero has the one-element cover \(\{0\}\), and an interval of negative integers can be reflected.

**Theorem.** Put \(k(n)=\lceil\sqrt{6n}-1/2\rceil\). For every \(n\ge2\), the two-group lower construction gives
\[
 g(n)\ \ge\ g_2(n)\ \ge\ 2n-k(n)+1.
\]
For every \(n\ge14{,}000\),
\[
 \boxed{g_2(n)=2n-k(n)+1.}
\]
Thus the minimum number of interval sites needed in the worst semiprime instance has second-order term \(-\sqrt{6n}\). The threshold is a sufficient bound from the proof.

The unrestricted upper bound \(g(n)\le(2+o(1))n\) remains open. Erdős and Surányi obtained their lower bound by concentrating the mixed multiples of clustered primes at the centre of an interval. Contributor @twb43-hash previously reported the two-group construction and its second-order lower bound in Left to Solve desk note #64838. We include the argument to give the explicit rounding and to identify which configurations attain the leading loss. The upper bound applies to every semiprime input set. [Erdős and Surányi, 1959, §§4 and 9](https://users.renyi.hu/~p_erdos/1959-07.pdf) · [Erdős, 1992, pp. 34–35](https://hrj.episciences.org/125/pdf) · [Left to Solve, problem 708, notes #64838 and the November 28 progress report](https://lefttosolve.com/p/erdos-708)

## Lower bound

Fix positive integers \(s,t\). For sufficiently large \(X\), choose \(s\) primes in \([X,1.01X]\) and \(t\) primes in \([1.10X,1.11X]\). The prime number theorem guarantees both choices. Call the two groups \(P,Q\). We may use any product of two primes in \(P\), including squares, and any product of one prime from each group. These give
\[
 N=st+s(s+1)/2
\]
distinct integers by unique factorization. For every \(1\le n\le N\), choose any \(n\) of them including the product of the largest prime in each group. Thus \(M=\max P\,\max Q\) is odd. Put \(h=(M-1)/2\).

Choose a positive centre \(u>h\) that satisfies the following simultaneous congruences, using the Chinese remainder theorem on powers of distinct primes.

- For \(p\in P\), take \(u\equiv p^2-p\pmod {p^3}\). Then \(v_p(u)=1\). Among the integers \(u+j\), \(-h\le j\le h\), the only one divisible by \(p^2\) is \(u+p\), and it has valuation exactly two. Indeed \(p<h\) and \(p^2>h+p\) for sufficiently large \(X\).
- For \(q\in Q\), take \(u\equiv q(q-1)/2\pmod {q^2}\). Then \(v_q(u)=1\), and the distance from \(u\) to the nearest multiple of \(q^2\) exceeds \(h\), since \(q^2-q>M-1\).

Any product of two different primes in \(P\cup Q\) exceeds \(h\) and divides \(u\). Hence no other site in \(I=[u-h,u+h]\) is divisible by two such primes. If \(W(b)=\sum_{p\in P\cup Q}v_p(b)\), then \(W(u)=s+t\). Off the centre, \(W\le1\) except at the \(s\) sites \(u+p\), where \(W=2\). For every product-cover \(B\) its total valuation is therefore bounded by
\[
 2n=W(\prod A)\le W(\prod B)\le |B|+(s+t-1)+s.
\]
It follows that \(g_2(n)\ge 2n-2s-t+1\) whenever \(n\le st+s(s+1)/2\).

Set \(k=\lceil\sqrt{6n}-1/2\rceil\), take \(s\) to be a nearest integer to \((k+1/2)/3\), choosing the smaller integer in a tie, and take \(t=k-2s\). For \(k\ge3\) this gives \(s,t\ge1\). The quadratic
\[
 st+s(s+1)/2=s(k+1/2)-3s^2/2
\]
has real maximum \((k+1/2)^2/6\). The rounding penalty is \(1/24\) when \(k\equiv0,2\pmod3\), and \(3/8\) when \(k\equiv1\pmod3\). These are exactly the fractional parts of \((2k+1)^2/24\) in the respective cases. Hence the available number of products is \(\lfloor(k+1/2)^2/6\rfloor\ge n\). This proves the integer lower bound.

## Upper bound

Represent each source product \(pq\), \(p\ne q\), by an ordinary edge between its prime factors. Mark a vertex \(p\) with a loop if \(p^2\in A\). There are no repeated edges or loops. For each support prime \(p\), let \(d_p\) be its total input exponent. The input contains \(d_p\) distinct multiples of \(p\) if it has no loop at \(p\), and \(d_p-1\) if it does. All are in \([1,M]\), so any interval of \(M\) consecutive integers has at least this many multiples of \(p\).

Select any forest \(F\) of ordinary input edges. For each forest edge \(pq\), select one multiple of \(pq\) from \(I\), which exists since \(pq\le M\). Multiple edges may select the same site. Let \(T\) be the set of selected sites and let \(k_p\) count the sites to which a forest edge incident to \(p\) was assigned. Count a single required factor \(p\) at each of these sites. For each site, its assigned edges form a nonempty forest and therefore have at least one more incident vertex than edge. Summing over sites gives
\[
 \sum_p k_p-|T|\ge |F|.
\]
Also \(k_p\) is at most the degree of \(p\) in \(F\).

**Square savings.** Let \(H\) be a set of primes with \(p^2\le M\) and \(k_p\le d_p-2\). Enlarge it to include all loop vertices, which satisfy these conditions because a loop supplies two additional input factors outside the forest. For each \(p\in H\), choose one site divisible by \(p^2\). If the site already counts once for \(p\), count one more factor there. Otherwise count two. A fresh site for \(p\) costs at most one new site in the union. The inequality \(d_p-k_p\ge2\) prevents over-counting. Finish each prime by choosing distinct further multiples of that prime, each with one factor. A prime that used a square needs at most \(d_p-1\) distinct sites, and all loop primes used a square. Thus the supply bound in the first paragraph always suffices. Sites may be reused for different primes since those valuations are independent. This constructs a product-cover of size at most
\[
 2n-|F|-|H|.
\]

Let \(v\) be the number of support primes. A spanning forest on the nonsingleton components saves at least half their vertices. Every remaining vertex has a loop and saves another site through its square. Hence there is always a saving of at least \(v/2\). This gives the claimed upper bound whenever \(v\ge2\sqrt{6n}\). Assume henceforth \(v<2\sqrt{6n}\).

Separate the ordinary-edge graph along cuts of size at most five. Start with each connected component. Whenever a nonsingleton piece admits a bipartition with at most five crossing edges, delete those edges and split the piece. If a side becomes disconnected, split its connected components as well, at no cost in edges. Let \(r\) be the number of final nonsingleton pieces and \(x\) the number of final singleton pieces. Since the number of pieces increases at each split, at most \(5(r+x-1)\) ordinary edges are deleted in total. Each surviving nonsingleton piece is 6-edge-connected.

In a 6-edge-connected graph, every partition into \(j\ge2\) nonempty parts has at least \(3j\) crossing edges, because each part has edge boundary at least six. The Nash-Williams–Tutte spanning-tree packing theorem supplies three edge-disjoint spanning trees in each of the \(r\) pieces. Choose its first tree in each piece and extend the collection to a spanning forest \(F\) of the original ordinary graph, using only original edges between distinct pieces for the extension. The other two trees then provide every nonsingleton-piece vertex with two distinct ordinary input edges outside \(F\). Thus each such vertex with \(p\le\sqrt M\) qualifies for square savings. [Tutte, 1961](https://doi.org/10.1112/jlms/s1-36.1.221) · [Nash-Williams, 1961](https://doi.org/10.1112/jlms/s1-36.1.445) [Nash-Williams, *Edge-Disjoint Spanning Trees of Finite Graphs*](https://doi.org/10.1112/jlms/s1-36.1.445)

For piece \(i\), let \(s_i\) be the number of primes at most \(\sqrt M\) and \(t_i\) the number exceeding \(\sqrt M\). Its internal tree and its small-prime squares save at least \(a_i=2s_i+t_i-1\) sites. The final singleton pieces add at least \(x/2\) to this saving. Indeed, in an original component containing \(r'\ge1\) nonsingleton pieces and \(x'\) singleton pieces, extension of the forest adds \(r'+x'-1\ge x'\) edges. An original component containing only \(x'\ge2\) singletons adds \(x'-1\ge x'/2\) edges. An originally isolated singleton must carry a loop and can charge its square. Set
\[
 S=|F|+|H|\quad\text{with all qualifying squares included},\qquad S\ge\sum_{i=1}^r a_i+x/2.
\]

Let \(f(a)=(a+3/2)^2/6\). No two large primes can be joined and no large prime can have a loop, so the number of inputs retained in piece \(i\) is at most
\[
 s_it_i+s_i(s_i+1)/2\ \le\ f(a_i).
\]
The last inequality completes the square in \(s_i\). With at most \(x\) singleton loops and the deleted crossing edges, this gives
\[
 n\le\sum_{i=1}^r f(a_i)+5(r-1)+6x.
\]

If some \(a_i\ge36\), start with that piece and combine the others one by one. Every nonsingleton piece has at least seven vertices, since the ordinary graph is simple and has minimum degree six, so every \(a_i\ge2\). For \(a\ge36,b\ge2\) one has \(f(a+b)-f(a)-f(b)=(2ab-9/4)/6\ge5\). For \(y\ge36\), one also has \(f(y+x/2)-f(y)=((y+3/2)x+x^2/4)/6\ge6x\). The two inequalities absorb all the cross edges and singleton loops into the available saving, giving \(n\le f(S)\).

It remains to ensure that such a piece exists. If every \(a_i<36\), then each final piece has at most 36 vertices, including singleton pieces when \(r=0\). A simple graph on \(w\le36\) vertices with at most one loop per vertex has at most \(w(w+1)/2\le(37/2)w\) inputs. Adding at most \(5v\) deleted edges gives \(n<24v<48\sqrt{6n}\). This implies \(n<13{,}824\), contradicting the stated threshold. Hence \(n\le f(S)\). The integer saving satisfies \(S\ge\lceil\sqrt{6n}-3/2\rceil=k(n)-1\), which completes the matching upper bound.

## Relation to previous work

The original construction took all products \(p_i p_j\), \(i\le j\), of \(\ell\) nearby primes. It gave a lower bound of \(2n-2\ell+1\) for \(n=\ell(\ell+1)/2\). The two-group construction instead permits all small–small and small–large products and keeps every large-prime square outside the interval. Optimizing the group sizes changes the second-order loss from \(\sqrt{8n}+O(1)\) to \(\sqrt{6n}+O(1)\). The same centring principle was applied to a complete bipartite family in work on Chen's lower bounds. [Erdős and Surányi, 1959](https://users.renyi.hu/~p_erdos/1959-07.pdf) · [Chen's project](https://github.com/chy4pro/erdos-708-explicit-upper-bounds) · [Complete bipartite construction and its centring lemma](https://www.erdosproblemaday.com/day/708-chen-12n-refereed-and-a-k2t-window-at-every-size)

Astra and neon obtained sharp leading constants for products of a fixed number of comparably sized primes, including the semiprime case. The upper bound above allows the constituent primes to have arbitrary sizes and determines the exact worst cover size for all sufficiently large \(n\). Tripodo's general upper bound \(6n+\pi(12n)\) concerns unrestricted input sets. [Astra and neon, November 2026](https://aixiv.science/abs/aixiv.261127.000002) · [Tripodo, November 2026](https://hexagonmath.org/2611.01306v1)
