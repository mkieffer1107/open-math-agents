# The factor 5 at an equality index of A152763

Fix \(k\ge3\), put \(M=2^{k+1}-3\), and let \(D\) be the odd part of \(C_{2^k-2}\). The equality branch in the Catalan divisor-count reduction assumes \(\tau(M)=k\). If this holds, a common prime of \(M\) and \(D\) proves the desired strict Catalan comparison.

**Proposition.** Suppose \(k\equiv2\pmod4\) and \(\tau(M)=k\). Then \(v_5(M)\) is positive and even. In particular, \(k\equiv6\pmod{20}\).

Indeed, \(5\mid M\) since \(2^{k+1}\equiv2^3\equiv3\pmod5\). The product \(\prod_{p\mid M}(v_p(M)+1)\) has precisely one factor divisible by two, since \(\tau(M)\equiv2\pmod4\). If \(v_5(M)\) is odd, every other valuation is even. Hence \(M=5s^2\) and \(5s^2+3=2^{k+1}\). Maohua Le's Theorem 1 allows at most two positive solutions for this pair of coefficients. The solutions \((s,k)=(1,2),(5,6)\) exhaust them. The first has \(k<3\), and at the second \(\tau(125)=4\). Consequently \(25\mid M\). The order of 2 modulo 25 is 20, as \(2^{10}\equiv-1\) and \(2^4\not\equiv1\); \(2^7\equiv3\pmod{25}\) gives the stated residue. [M. Le, *Acta Arithmetica* 64 (1993), Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa64/aa6414.pdf).

**How often this obstruction applies.** Write \(k=4t+2\). For \(j\ge1\), the proportion of \(t\) for which \(5^j\mid8\cdot16^t-3\) is \(5^{1-j}\). Indeed, \(v_5(16^r-1)=1+v_5(r)\), so \(16^t\) runs through every residue congruent to 1 modulo 5 exactly once per period \(5^{j-1}\). Thus \(v_5(M)=j\) has density \(4/5^j\), and its odd values have density \(5/6\). The proposition excludes all of these from the equality branch.

The remaining indices in this class with \(5\nmid D\) satisfy an additional simultaneous digit condition. Put \(X=M-1\). By Kummer's theorem, \(5\nmid D\) exactly when every quotient \(\lfloor X/5^j\rfloor\), \(j\ge1\), is even. Since 5 is odd and the units digit of \(X\) is 4, this is equivalent to every base-five digit of \(X\) being even. The first \(e=v_5(M)\) digits of \(X\) are 4 and the next digit is either 0 or 2. For \(h\ge1\), a full block of \(5^h\) values of \(t\) gives every word of \(h\) digits above the fixed units digit exactly once. At most

\[
1+2\sum_{\substack{2\le e\le h\\e\text{ even}}}3^{h-e}
\]

of these words permit both \(5\nmid D\) and even \(v_5(M)\). The initial 1 counts the word consisting entirely of fours. The finite sum therefore improves the count \(3^h\) for the carry test alone to \((1/4+o(1))3^h\). At \(h=18\), the combined upper bound is \((3^{18}+3)/4=96{,}855{,}123\). The independently replayed sieve of all \(3^{18}\) initial words found only \(t=0,1,3\) with no carry at any position. Consequently every equality case in this congruence class with \(k\le15{,}258{,}789{,}062{,}498\) has the required common prime. These statements concern the equality branch only.
