# A counterexample to the prime-residue conjecture for A373650

Take the first term of the sequence, **72**, and the prime **37**. Then

$$72 \bmod 37 = 35 = 37-2.$$

Robin Jones's May 5, 2025 comment asks whether every term avoids the residue $p-2$ for every prime $p>3$. The comment explicitly identifies $k=2p-2$ as a case that would have to be excluded. Here $72=2\cdot37-2$. The source gives 72 as a worked example and its first term. [OEIS A373650](https://oeis.org/A373650)

## Group counts

Membership of 72 requires exactly one, two, three and four group isomorphism classes at orders 73, 74, 75 and 76 respectively. Write $C_m$ for the cyclic group of order $m$.

- **73.** A group of prime order 73 is cyclic.
- **74.** The Sylow 37-subgroup is normal and cyclic. A Sylow 2-subgroup acts on it either trivially or by inversion, giving the cyclic and dihedral groups.
- **75.** The Sylow 5-subgroup is normal, since its number divides 3 and is congruent to 1 modulo 5. It is either $C_{25}$ or $C_5^2$. A Sylow 3-subgroup complements it. The first possibility gives one group because $|\operatorname{Aut}(C_{25})|=20$. For $C_5^2$, there are two actions up to change of basis. One is trivial. In a nontrivial action a generator acts by a matrix of order 3 over $\mathbf F_5$. Its minimal polynomial is $t^2+t+1$, since this quadratic is irreducible over $\mathbf F_5$ and $t^3-1$ is squarefree. All such matrices are conjugate to the companion matrix of that polynomial, which itself has order 3. These cases give two abelian groups and one nonabelian group, with the two abelian cases distinguished by their Sylow 5-subgroups.
- **76.** The Sylow 19-subgroup is normal and cyclic. A Sylow 2-subgroup $Q$ of order 4 complements it and is either $C_4$ or $C_2^2$. Its action on $C_{19}$ has image of order 1 or 2 in the cyclic automorphism group of order 18. For each choice of $Q$ there is one trivial action and one nontrivial action up to automorphism of $Q$. For $C_2^2$, this follows because its automorphisms permute its three subgroups of index 2 transitively. The four groups are distinct by their Sylow 2-subgroup type and whether they are abelian.

In the three composite orders the normal Sylow subgroup and the complement intersect trivially and their orders multiply to the order of the group, justifying the semidirect-product description. The four counts also appear in the published small-group classifications. [Orders 73–76 in the Lean Smallgroups project](https://github.com/lixiang90/smallgroups/tree/ac10670581519957a3e3a7c8e1eae0ec44406954/Smallgroups/Classifications/Classifications_71_to_80)
