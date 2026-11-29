# Allowing prime powers of arbitrary exponent

**Theorem.** Suppose every input integer is either a prime power $p^e$ with $e\ge1$ or a product $pq$ of distinct primes. The largest possible minimum interval-product cover size for $n$ inputs is exactly $g_2(n)$, the [all-sizes semiprime covering number](AllSizes.md). The same assertion holds for powers of elements of a pairwise coprime integer basis and products of two distinct basis elements.

Let $M$ be the largest input and $I$ an interval of $M$ consecutive positive integers. Of the $n$ inputs, call the $k$ products of distinct bases and the basis squares the core. Thus $k$ counts both kinds of core input together. All other inputs are single bases or powers of exponent at least three. Let $d_u$ be the total exponent of a base $u$ in the core, $\ell_u$ the indicator that $u^2$ is a core input, $t_u$ the indicator that $u$ appears as an input, and $r_u$ the number of inputs $u^e$ with $e\ge3$.

If $k>0$, choose a core forest $F$ and the eligible small vertices $H$ by the [graph proof](AllSizes.md), using the core maximum to define which vertices are small. It guarantees $2k-|F|-|H|\le g_2(k)$. The full interval is at least as long as the core maximum, so it contains a multiple for every forest edge. Let $T$ consist of their chosen sites. For each base $u$, let $K_u\subseteq T$ contain the sites chosen by edges incident to $u$. The forest argument gives $\sum_u |K_u|-|T|\ge |F|$. A vertex $u\in H$ satisfies $|K_u|\le d_u-2$ and $u^2\le M$. Every loop vertex belongs to $H$.

Fix a base $u$. Assign a distinct site in $I$ to each input $u^e$ of exponent at least three, working downwards in $e$. At any threshold $e$, all original input powers of exponent at least $e$ are distinct multiples of $u^e$ in $[1,M]$, at most $\lfloor M/u^e\rfloor$ in number. The interval $I$ contains at least this many multiples of $u^e$. This proves that the assignment is possible. Write $J_u$ for the resulting $r_u$ sites. A site in $K_u\cap J_u$ is now used for its high power.

Outside $J_u$, begin by counting one copy of $u$ at every site of $K_u\setminus J_u$. If $u\in H$, choose a site outside $J_u$ divisible by $u^2$ and count two copies there. When $r_u=0$ such a site exists by smallness. When $r_u>0$, the largest of $r_u$ distinct exponents at least three is at least $r_u+2$, so $\lfloor M/u^2\rfloor\ge u^{r_u}\ge r_u+1$. Crediting two copies at this site is possible because $d_u-|K_u\setminus J_u|\ge2$. If it was already credited once, increase the credit by one.

Complete the $d_u+t_u$ ordinary copies with further distinct multiples of $u$ outside $J_u$. The inputs include $d_u-\ell_u+t_u+r_u$ distinct multiples of $u$, so at least $d_u-\ell_u+t_u$ remain available outside $J_u$. A square credit saves one ordinary site, and every vertex with $\ell_u=1$ receives that credit. Including $J_u$, the chosen set $W_u$ thus contains $K_u$, pays the full demand for $u$, and has size at most $r_u+d_u+t_u-\mathbf 1_{u\in H}$. Since different bases are coprime, the union pays all their demands. Its size satisfies

$$
\left|T\cup\bigcup_u W_u\right|
\le |T|+\sum_u(|W_u|-|K_u|)
\le (n-k)+2k-|F|-|H|
\le (n-k)+g_2(k).
$$

From the first ten values and the formula from eleven onward, $g_2(j+1)\ge g_2(j)+1$ for $j\ge1$. Indeed the successive square-root ceilings in the formula increase by at most one, and the transition from ten to eleven is $14$ to $15$. Thus the last bound is at most $g_2(n)$. If $k=0$, descending exponent assignments for each base use at most $n\le g_2(n)$ sites directly. The semiprime lower examples also belong to this class and attain the bound. Reflection handles negative intervals, and an interval containing zero has a one-site cover.
