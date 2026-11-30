# A strict improvement on the unrestricted asymptotic coefficient six

Let $g(n)$ denote the worst minimum number of distinct sites needed to cover the product of $n$ distinct inputs in an interval whose length is the largest input. There is an absolute $\eta>0$ such that, for every sufficiently large $n$,

$$g(n)\le (6-\eta)n.$$

The argument gives an existence result for $\eta$. It combines two specific estimates in [Tripodo's coefficient-six proof, Sections 1–3 and Appendix A](https://hexagonmath.org/pdf/2611.01306v1) with the [three-site estimate for sets of density tending to zero](SparseThreeSites.md).

## Two forms of slack in the coefficient-six argument

For $M$ a positive integer, take any positive interval $I$ of length $M$. Let $S$ be a sum over primes of nested divisibility weights, with nonnegative increments and a cap of one at each prime. Put

$$ L=\sum_{x\in I}(S(x)-1)_+,\qquad E_6=\sum_{k\le M}(S(k)-6)_+, $$

where the source sum starts at one. With $Q=30030$, remove every increment on a power larger than $M/Q$ and write $S'$ for the remaining score. This preserves $E_6$. At any source where a discarded increment is active, the remaining cofactor is smaller than $Q$ and has at most five distinct prime bases. Let $H'$ be the sum of the retained increments divided by their activation powers and take $h_*=1025/1024$.

- If $H'\ge h_*$, Section 1, using scaling and the seventh elementary symmetric polynomial, proves $\sum_{k\le M}\min(S'(k),6)\ge (1+c)M$, where $c=(1-1/Q)h_*-h_*^7/7!-1>0$. Every retained power has at least as many multiples in $I$ as in $[1,M]$. Consequently $L\ge \sum_I S'-M\ge E_6+cM$.
- If $H'<h_*$, Sections 2–3 and Appendix A give $E_6\le\lambda L$ with $\lambda=963589587/10^9+1/2500<1$. To retain the numerical slack, track the signed payments in those sections. If $B$ is the rounded sum and $\kappa=16/17$, the rounded source excess at threshold $6\kappa$ is at least $\kappa E_6$. The payments (P) cover each assigned rounded charge divided by $\kappa$. The pointwise sum in each band is bounded above by its budget times $(B-1)_+$. Their total budget is at most $\lambda$ and $B\le S'\le S$.

In particular every subset $A\subseteq[1,M]$ of size $n$ obeys $\sum_A S-L\le 6n-(L-E_6)$.

## Concentrating on a sparse set of inputs

Suppose there were no strict improvement. Tripodo's bound $g(n)\le6n+\pi(12n)$ then supplies a sequence $n\to\infty$ and instances with minimum cover size $(6-o(1))n$ or larger. A zero in the interval covers the product alone, and a wholly negative interval reflects to a positive one. By the three-site theorem the input densities have no subsequence tending to zero. Thus $n/M$ is bounded below.

Use the additive prime-valuation covering linear program on **all** the inputs, truncating target valuations at the largest exponent allowed by $M$ at each prime. Full selection of the interval is feasible by prime-power multiple counts. Rounding an optimal vertex up costs at most $\pi(M)=o(n)$, since each fractional variable needs a linearly independent active prime row. The fractional optimum is therefore at least $(6-o(1))n$.

For a maximizing nonnegative dual price vector write its site weight $W$ as $S+V$, with $S$ obtained by capping each prime contribution at one. The uncapped excess $V$ is a nonnegative combination of prime-power multiple indicators. Thus $\sum_I V\ge\sum_A V$ and $(W-1)_+=(S-1)_++V$. The capped objective $\sum_A S-L$ is also at least $(6-o(1))n$. Its upper bound above now forces $L-E_6=o(n)$. The high-mass case is impossible since $M\ge n$. The low-mass bound gives $(1-\lambda)L=o(n)$, so $L=o(n)$.

Choose the $m=\lceil\sqrt{M(L+1)}\rceil$ highest-scoring members of $A$, breaking ties arbitrarily. Along this sequence $m\to\infty$, $m=o(M)$, $m\le n$ eventually and $L=o(m)$. Their mean score is at least the mean on $A$, hence at least $6-o(1)$. In the proof of the three-site theorem, the capped objective bound holds for every choice of prices and for any sparse subset of $[1,M]$, using the same target interval and the same score. Applying it to these $m$ members gives

$$ (6-o(1))m-L\le(3+o(1))m, $$

which is impossible. This rules out a limiting coefficient of six. The prize question asks whether the coefficient can be reduced to two.
