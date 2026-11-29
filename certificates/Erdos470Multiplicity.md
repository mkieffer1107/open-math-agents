# A lower bound on the number of prime factors of an odd weird number

**Every odd weird number has at least nine prime factors counted with multiplicity.** Thus every odd abundant number with $\Omega(n)\leq8$ is pseudoperfect. The prime factors may repeat, and the result is independent of the size of $n$ and of its excess $\sigma(n)-2n$.

Amato, Hasler, Melfi and Parton counted 3,475,842,606,319,962 odd primitive abundant numbers with $\Omega=8$, including 3,475,496,953,795,289 squarefree ones. Their Tables 1 and 2 give the counts. Here each eligible number is covered by an arithmetic certificate for pseudoperfectness or excluded by a divisor argument. [Amato–Hasler–Melfi–Parton, *Primitive abundant and weird numbers with many prime factors*](https://www.sci.unich.it/~amato/papers/jnt2019.pdf)

## Deficient prefixes and a repeated largest prime

Suppose that $n$ is the least odd weird number with $\Omega(n)\leq8$. All proper divisors of $n$ are deficient. Indeed, any perfect divisor has a representation by its proper divisors. Any abundant proper divisor has such a representation by minimality. Scaling either representation by the cofactor would make $n$ pseudoperfect.

Write the ordered prime factorization as $p_1^{e_1}\cdots p_r^{e_r}$. For a deficient prefix $m$ let $s=\sigma(m)$ and $d=2m-s$. If $k$ distinct prime bases remain and the next one is $p$, their combined abundancy is strictly below $(p/(p-1))^k$. A completion can therefore be abundant only if $sp^k>2m(p-1)^k$. This inequality bounds the next prime, since the left-to-right ratio decreases with $p$. At any nonfinal step $mp$ is a proper divisor and must be deficient, so $p>s/d$.

If the largest prime $q$ has exponent $e\geq2$, then $mq$ is a proper divisor. Its deficiency gives $s(q+1)<2mq$. The abundance of $mq^e$, together with $\sigma(q^e)/q^e<q/(q-1)$, gives $2m(q-1)<sq$. Therefore

$$
\frac{s}{d}<q<\frac{2m}{d}=\frac{s}{d}+1.
$$

The only candidate is $\lfloor s/d\rfloor+1$, provided it satisfies the strict upper bound. For that candidate the verifier calculates the exact excess and searches for a subset of proper divisors whose sum is that excess. The complement is a representation of the number itself. Each affirmative test uses a greedy divisor subset, an exact bitset, or a subset-sum interval made by adjoining one divisor at a time.

If the largest prime has exponent one, the verifier uses the single-prime certificate. With two final exponents of one it also uses the two-prime interval and factorization certificates. Both use the divisors and divisor sum of the earlier core and allow arbitrary exponents in that core. The necessary residue for the exceptional excesses is still $2\bmod4$, since $(p+1)(q+1)$ is divisible by four. [Interval certificates and their proofs](Erdos470Squarefree.md)

## Reproduction

Install either python-flint or SymPy. Put the [exponent-pattern verifier](Erdos470MultiplicityCheck.py), [single- and two-prime verifier](Erdos470SquarefreeCheck.py), and [subset-sum verifier](Erdos470SixPrimeCheck.py) in the same directory. Run the following Python program there. It exits at the first unresolved case. The factorization routine verifies each proposed factorization by multiplication and recursively certified primality.

~~~python
from itertools import combinations
from subprocess import run
from sys import executable

for total in range(3, 9):
    run([executable, "Erdos470SquarefreeCheck.py", str(total)], check=True)
    for length in range(2, total):
        for cuts in combinations(range(1, total), length - 1):
            edges = (0, *cuts, total)
            exponents = (str(b-a) for a, b in zip(edges, edges[1:]))
            run([executable, "Erdos470MultiplicityCheck.py", *exponents], check=True)
~~~

These are all ordered exponent patterns through eight, apart from single-prime powers and the cases with at most two total factors. Every odd number with at most two distinct primes is deficient, since its abundancy is strictly below $(3/2)(5/4)<2$. The non-squarefree runs cover 240 patterns, including 126 with $\Omega=8$. The squarefree runs cover the other possibility for each total from three to eight. [Pattern counts and certificate statistics](Erdos470MultiplicityCounts.json)
