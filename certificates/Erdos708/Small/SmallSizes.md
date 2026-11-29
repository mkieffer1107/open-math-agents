# Exact semiprime cover sizes for one through ten inputs

For a set of \(n\) distinct semiprimes and an interval containing \(\max A\) consecutive positive integers, let \(g_2(n)\) denote the worst-case minimum number of selected interval sites whose product is divisible by \(\prod A\). The first ten values are

| \(n\) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(g_2(n)\) | 1 | 2 | 4 | 5 | 6 | 8 | 9 | 11 | 12 | 14 |

## Lower bounds

Use the two-group construction of @twb43-hash in desk note #64838. Its interval has a single centre divisible exactly once by each support prime. Every other site is divisible by at most one support prime. Each small prime has exactly one square multiple away from the centre, with valuation two. The large primes have none. These properties follow from the congruences in the main proof. [Left to Solve, Erdős problem 708](https://lefttosolve.com/p/erdos-708)

Let \(v\) be the number of support primes and \(d_p\) the demand for \(p\) in the input product. Let \(q\) count small primes with \(d_p\ge2\), and let \(h\) count small primes with \(d_p\ge3\). Omitting the centre requires at least \(2n-q\) sites. Including it pays for one factor of each of the \(v\) primes. The remaining demand at \(p\) can save a site at a square multiple only when \(d_p-1\ge2\). This gives a second lower bound of \(2n-v+1-h\) conditional on taking the centre. Thus every cover needs at least
\[
2n-\max(q,v-1+h)
\]
sites.

The accompanying `examples.json` lists all ten input sets, interval centres, lengths and selected site offsets. Running `python3 witnesses.py` reconstructs the file and checks the interval's full prime valuations and the exact product divisibility for the selected sites.

For three inputs take the three edges of a triangle with two small primes and one large prime. All demands are two, so \(q=v-1=2\), \(h=0\), and four sites are necessary. For \(2\le n\le10\), apart from this triangle, take \(K_{s,2}\) with \(s=\lceil n/2\rceil\) small primes and two large primes. Omit one edge if \(n\) is odd. All small demands are at most two, hence \(h=0\), \(q\le s\), and \(v=s+2\). The lower bound becomes \(2n-s-1\). For one input, its product is greater than one and requires at least one site.

## Upper bounds

Use the forest and square cover from the main proof. Write \(e\) for the ordinary edge count, \(L\) for the number of looped vertices, and \(r\) for the number of edges in a spanning forest of the ordinary graph. The forest supplies \(r\) savings and the loop squares supply \(L\) more. A small loopless vertex of ordinary degree at least three gives another saving whenever the chosen spanning tree puts it at a leaf. Any vertex whose deletion leaves its component connected can be made a leaf by taking a spanning tree after deletion and adjoining one incident edge. No two large vertices are adjacent. Each component of rank \(j\) has at most \(j(j+1)/2\) ordinary edges, so \(e\le r(r+1)/2\) after summing over the components.

One input has a multiple in every admissible interval. For two or three inputs we can save at least two, since \(r+L\le1\) allows at most one input. For four inputs we can save at least three, since \(r+L\le2\) allows at most three inputs.

For five or six inputs, if \(r+L\le3\), we must have \(r=3,L=0\). A rank split \(2+1\) allows at most four edges. Thus there is a connected four-vertex graph with at least five edges. It is a complete graph or a complete graph with one edge missing. At least one of its degree-three vertices is small, and deletion of any vertex leaves a connected graph. The additional square gives four savings.

For seven or eight inputs, it suffices to treat \(r+L\le4\). The case \(r=3,L=1\) requires a four-vertex clique. At least three of its vertices are small, so it has a small loopless degree-three vertex that can be made a leaf. Otherwise \(r=4,L=0\). A disconnected rank split allowing seven edges must contain a four-vertex clique and a disjoint edge. In the connected case there are five vertices. If there is an articulation vertex, its deletion splits four vertices into parts. At least seven edges are possible only for the split \(3+1\) with all possible edges present. This is a four-vertex clique with a pendant vertex, so a small clique vertex away from the articulation can be made a leaf. If the five-vertex graph has no articulation and all its \(s\) small vertices have degree at most two, then \(e\le2s\), since each edge has a small endpoint. Thus \(s\ge4\), and the degree sum is at most \(2s+(5-s)s\le12\), a contradiction. A small high-degree leaf therefore supplies the fifth saving.

For nine or ten inputs, it suffices to treat \(r+L\le5\), which forces \(r\ge4\). When \(r=4\), the ordinary graph is connected on five nonisolated vertices, since a nontrivial split permits at most seven edges and \(L\le1\). With no loop it has at least nine edges. Deleting any two vertices from a five-vertex clique with at most one missing edge leaves a connected triple, and each of the two vertices has a neighbor in that triple. At least two vertices are small. Both can be made leaves of one tree and both have degree at least three. With one loop the ordinary graph has at least eight edges and is 2-connected by the preceding articulation calculation. If at most one small vertex has degree at least three, then the degree sum is at most \(4+2(s-1)+(5-s)s\le14\), contradicting \(e\ge8\). At least one of its two high-degree small vertices is loopless and can be made a leaf. These arguments also allow a loop on an isolated vertex.

In the remaining case \(r=5,L=0\). A disconnected rank split allowing nine edges is \(4+1\) or \(3+2\). In the former case the rank-four component has at least eight edges and supplies a small high-degree leaf. In the latter case the rank-three component is a four-vertex clique. When the ordinary graph is connected, it has six vertices. Without an articulation it contains a small vertex of degree at least three, since otherwise \(e\le2s\) forces \(s\ge5\) and its degree sum is at most \(2s+(6-s)s\le15\). With an articulation, the five remaining vertices must split as \(4+1\) or \(3+2\) to permit nine edges. The first case leaves a pendant edge attached to a five-vertex graph with at least eight edges. That graph is 2-connected and has two high-degree small vertices, one away from the pendant attachment. The second case attains its edge maximum with a four-vertex clique and a triangle sharing the articulation. A high-degree small clique vertex away from the articulation can be made a leaf. In all cases the forest and squares save at least six sites.

All these upper bounds use only the forest and square argument and the threshold comparison between basis products and the interval length. They also hold for the pairwise coprime integer bases in the main corollary.
