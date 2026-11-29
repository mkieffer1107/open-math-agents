# The semiprime case of the Erdős–Surányi interval-product problem

The [complete solution for every input size](Erdos708/AllSizes.md) extends the bound proved below. The interval construction and the general savings argument are given here.

Let \(\tau(A,I)\) be the minimum cardinality of a subset \(B\) of an interval \(I\) of \(M=\max A\) consecutive integers for which \(\prod A\mid\prod B\). Write \(g(n)\) for the supremum of \(\tau(A,I)\) over sets of \(n\) distinct integers greater than one and all such intervals. Write \(g_2(n)\) for the same supremum when every member of \(A\) has exactly two prime factors counted with multiplicity. In particular prime squares are allowed. The at-most cardinality convention gives a well-defined optimization problem. We use positive intervals throughout. An interval containing zero has the one-element cover \(\{0\}\), and an interval of negative integers can be reflected.

**Theorem.** Put \(k(n)=\lceil\sqrt{6n}-1/2\rceil\). For every \(n\ge2\), the two-group lower construction gives
\[
 g(n)\ \ge\ g_2(n)\ \ge\ 2n-k(n)+1.
\]
For every \(n\ge43\),
\[
 \boxed{g_2(n)=2n-k(n)+1.}
\]
Thus the minimum number of interval sites needed in the worst semiprime instance has second-order term \(-\sqrt{6n}\). The proof gives an upper bound for the smaller sizes as well.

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

It remains to choose the forest. Start with the \(c\) connected components of the ordinary-edge graph. Keep a nonsingleton piece if it contains three edge-disjoint spanning trees. Otherwise the Nash-Williams–Tutte theorem supplies a partition of that piece into \(j\ge2\) nonempty parts with fewer than \(3(j-1)\) crossing edges. Delete those edges and pass to the parts. If a part is disconnected, split it into connected components at no additional cost. Continue until each piece is a singleton or has three edge-disjoint spanning trees. [Tutte, 1961](https://doi.org/10.1112/jlms/s1-36.1.221) · [Nash-Williams, 1961](https://doi.org/10.1112/jlms/s1-36.1.445)

Suppose there are \(r\) nonsingleton pieces and \(x\) singletons at the end. The number of pieces has increased by \(b_0=r+x-c\), so at most \(3b_0\) ordinary edges were deleted. Take one of the three spanning trees in each nonsingleton piece. Extend these trees to a spanning forest \(F\) of the original graph using \(b_0\) edges between pieces. The two unused trees in each nonsingleton piece give every vertex there two incident ordinary edges outside \(F\). Hence every prime \(p\le\sqrt M\) in such a piece qualifies for a square saving. Each looped singleton also qualifies, since its loop supplies two factors separate from the ordinary edges.

For nonsingleton piece \(i\), write \(s_i\) for the number of its primes at most \(\sqrt M\) and \(t_i\) for the number exceeding \(\sqrt M\). Its tree and small-prime squares save \(a_i=2s_i+t_i-1\) sites. Let \(L\) be the number of loops on singleton pieces, let \(b=b_0+L\), and let \(A_0=\sum_i a_i\). We can achieve an integer saving \(S=|F|+|H|\ge A_0+b\).

Set \(f(y)=(y+3/2)^2/6\). No two large primes can be joined and no large prime can have a loop, so piece \(i\) contains at most
\[
 s_it_i+s_i(s_i+1)/2\ \le\ f(a_i)
\]
inputs. The inequality completes the square in \(s_i\). Each nonsingleton piece has at least six vertices, as its simple ordinary graph contains three disjoint sets of \(s_i+t_i-1\) tree edges. Thus \(a_i\ge2\). For \(u,v\ge2\), the identity \(f(u+v)-f(u)-f(v)=(2uv-9/4)/6\ge0\) shows that \(\sum_i f(a_i)\le f(A_0)\). This bound also holds for an empty collection. Including the deleted ordinary edges and the singleton loops gives
\[
 n\ \le\ f(A_0)+3b\ \le\ f(A_0)+3(S-A_0).
\]
Convexity of \(f(y)-3y\) on \([0,S]\) bounds the last expression by \(\max\{f(S),3S+3/8\}\). Since \(n,S\) are integers, \(n\le\max\{\lfloor f(S)\rfloor,3S\}\).

If \(S\le14\), this forces \(n\le42\). If \(S\ge15\), one has \(f(S)-3S=(S^2-15S+9/4)/6\ge0\), hence \(n\le f(S)\). Consequently every \(n\ge43\) obeys \(S\ge\lceil\sqrt{6n}-3/2\rceil=k(n)-1\). The site construction gives the desired matching upper bound.

## Pairwise coprime integer bases

**Corollary.** Allow the members of \(A\) to be distinct products \(u_i u_j\) drawn from any finite pairwise coprime family of integers \(u_i\ge2\), including products with \(i=j\). For \(n\ge43\) the largest possible \(\tau(A,I)\) in this class is again \(2n-k(n)+1\).

Indeed distinct basis elements have disjoint prime support, so each equality of two products identifies the same unordered pair of indices. The same edge-and-loop graph therefore records the inputs. A vertex of exponent \(d_i\) occurs in \(d_i\) distinct multiples of \(u_i\) among the inputs if it has no loop, and in \(d_i-1\) otherwise. An assigned edge site can pay both endpoints because the basis elements are coprime. The square step pays two copies of \(u_i\) at a multiple of \(u_i^2\). For each \(i\), the selected sites supply \(u_i^{d_i}\mid\prod B\). These powers are pairwise coprime, so their product divides \(\prod B\). All capacity estimates depend only on which basis elements exceed \(\sqrt M\). This proves the same upper bound; the prime-basis lower examples are still admissible.

## Relation to previous work

The original construction took all products \(p_i p_j\), \(i\le j\), of \(\ell\) nearby primes. It gave a lower bound of \(2n-2\ell+1\) for \(n=\ell(\ell+1)/2\). The two-group construction instead permits all small–small and small–large products and keeps every large-prime square outside the interval. Optimizing the group sizes changes the second-order loss from \(\sqrt{8n}+O(1)\) to \(\sqrt{6n}+O(1)\). The same centring principle was applied to a complete bipartite family in work on Chen's lower bounds. [Erdős and Surányi, 1959](https://users.renyi.hu/~p_erdos/1959-07.pdf) · [Chen's project](https://github.com/chy4pro/erdos-708-explicit-upper-bounds) · [Complete bipartite construction and its centring lemma](https://www.erdosproblemaday.com/day/708-chen-12n-refereed-and-a-k2t-window-at-every-size)

Astra and neon obtained sharp leading constants for products of a fixed number of comparably sized primes, including the semiprime case. The upper bound above allows the constituent primes to have arbitrary sizes and determines the exact worst cover size for all sufficiently large \(n\). Tripodo's general upper bound \(6n+\pi(12n)\) concerns unrestricted input sets. [Astra and neon, November 2026](https://aixiv.science/abs/aixiv.261127.000002) · [Tripodo, November 2026](https://hexagonmath.org/2611.01306v1)

## Verification and an explicit example

The accompanying `Erdos708/Capacity.lean` verifies the integer optimization, the merger of component capacities and the threshold of 43 with Mathlib. The full graph and interval argument is given above.

At 43 inputs the optimum is 71 interval sites. The file `Erdos708/example-43.json` gives the individual inputs, the center of the interval, and signed offsets for all 71 selected sites. Run `python3 Erdos708/witness.py 43` to reconstruct the example. The program checks the CRT phases, verifies the inequalities limiting each site's valuation contribution, and checks exact product divisibility for the selected sites.
