# A marked-component bijection for the Euler triangle A117414

**Theorem.** The entry in row $n$, column $k$ of OEIS A117414 counts the up-down permutations of $2n$ letters whose cyclically alternating decomposition has exactly $k$ components. This proves the combinatorial interpretation proposed by Geoffrey Critzer on April 26, 2023. [OEIS A117414](https://oeis.org/A117414)

## The decomposition

An up-down word on distinct labels has inequalities $w_1<w_2>w_3<\cdots<w_{2n}$. Call its even positions *peaks*. For a nonempty word starting with $x$, take the prefix ending at the last peak greater than $x$ as its first component. This peak exists because $w_2>x$. Repeat on the remaining suffix, which starts at an odd position of the original word. The empty word has zero components.

Each component has the form $xBy$, where $x<y$, and every label in a later component is smaller than $x$. Indeed, each remaining peak is smaller than $x$, and each remaining valley is followed by a larger peak. Conversely, a prefix ending at a peak $y>x$ is the first component whenever all labels after $y$ are smaller than $x$. We will use this characterization at both ends of the bijection.

## Removing one marked component

Write the word as $P\,(xBy)\,S$, where the parentheses mark one whole component. Erase $x,y$ and reverse $B$, giving $P\,B^{\mathrm{rev}}\,S$. Remember the two deleted labels.

The result is again up-down. If $B$ is nonempty, it has even length and runs from a peak greater than $x$ to a valley smaller than $y$. Its reversal therefore runs from a valley smaller than $y$ to a peak greater than $x$. All labels of $S$ are smaller than $x$, so the right boundary descends. At the left boundary, the last peak of $P$ exceeds the first label of its own component, which exceeds every label in $B$ and $S$. This also gives the needed descent when $B$ is empty and $P,S$ are joined directly. An empty prefix or suffix requires no boundary comparison. The decomposition of the prefix $P$ still consists of its original components because every later label is smaller than the corresponding component's initial valley.

## Reinserting two given labels

Let $v$ be any up-down word of even length, and let $x<y$ be two new labels. Recover a word with a distinguished component by the following rule.

1. Read the greedy components of $v$ from the beginning. Take as $P$ the longest initial string of components whose initial valleys are greater than $y$. Write $v=P R$. If $R$ is nonempty, its first value is smaller than $y$.
2. Split $R=D S$ immediately after its last peak greater than $x$. If there is no such peak, set $D$ empty and $S=R$. Every label in $S$ is smaller than $x$.
3. Form $P\,(xD^{\mathrm{rev}}y)\,S$, distinguishing the displayed block.

If $D$ is nonempty, it starts below $y$ and ends above $x$. Reversing it gives exactly the two inequalities needed inside the new block. If $D$ is empty, those inequalities reduce to $x<y$. At its right, $y$ exceeds every label of $S$. Every component of $P$ starts above $y$ and above all its old suffix labels, so it remains a component after insertion. The new block is the next component by the characterization above. The suffix $S$ keeps its own greedy decomposition.

These two operations are inverse. After removal, all components of the original $P$ start above $y$ because the marked component followed them. The letter after $P$, if present, is below $y$ since it is the old last valley of $B$, or belongs to $S$ if $B$ was empty. Thus reinsertion recovers exactly $P$. When $B$ was nonempty, the last peak of $B^{\mathrm{rev}}$ is above $x$ and every letter after it is below $x$. When $B$ was empty there is no such peak in the remainder. The second cut therefore recovers $B^{\mathrm{rev}}$ and $S$. In the other direction, removing the newly distinguished block restores $P D S=v$.

For example, the greedy components of $(9,10,6,8,4,7,1,5,2,3)$ are $(9,10)$, $(6,8,4,7)$ and $(1,5,2,3)$. Marking the middle block erases $6,7$ and changes its interior from $(8,4)$ to $(4,8)$. To recover the block, set $x=6,y=7$. The first cut preserves $(9,10)$ because $9>7$. In the remainder $(4,8,1,5,2,3)$ the last peak above $6$ is $8$, so $D=(4,8)$. Reversing $D$ and restoring the endpoints returns $(6,8,4,7)$.

## Several marks and the generating function

For a word with $j$ marked components, remove them from right to left. Removal preserves every earlier component, so every step is defined. The result is an up-down word on the remaining labels and a set of $2j$ deleted labels. Both endpoints of an earlier marked component are larger than both endpoints of every later marked component. Sorting the deleted labels in decreasing order therefore recovers the pairs

$$
y_1>x_1>y_2>x_2>\cdots>y_j>x_j,
$$

in their original component order. Insert these pairs from left to right, beginning with the largest. At the insertion of $x_i,y_i$, all previously marked components and all components preceding them have initial valleys greater than $y_i$. Hence they belong to the preserved prefix $P$. The one-mark inverse proves by induction that these operations give a bijection in both directions. This includes $j=0$, the empty word, and the case when all letters are deleted.

For example, $5,6\mid 2,4,1,3$ has two components. Mark both. Removing the right component deletes $2,3$ and leaves $5,6\mid 1,4$. Removing the left component then leaves $1,4$. To reverse the operation, insert $5,6$ into $1,4$ first. The second insertion preserves the prefix $5,6$ and replaces the remainder $1,4$ by $2,4,1,3$.

Write $C_{n,k}$ for the number of words with exactly $k$ components and $E_{2m}$ for the number of up-down words of length $2m$. Choosing $j$ of the components and applying the bijection gives

$$
\sum_{k=0}^{n}\binom{k}{j}C_{n,k}
 =\binom{2n}{2j} E_{2n-2j}.
$$

The right side first chooses the deleted labels, then the up-down ordering of the rest. Multiplying by $(u-1)^j$ and summing over $j$ yields the entire row polynomial

$$
\sum_{k=0}^{n} C_{n,k}u^k
=\sum_{j=0}^{n}\binom{2n}{2j}E_{2n-2j}(u-1)^j.
$$

To compare with the OEIS triangle, put $B_n=(2n)!/2^n$ and introduce two formal series,

$$
F(z)=\sum_{n\ge0}\frac{z^n}{B_n},\qquad
U(z)=\sum_{m\ge0}\frac{E_{2m}z^m}{B_m}.
$$

Since $B_n/(B_j B_{n-j})=\binom{2n}{2j}$, summing the row formula over $n$ gives

$$
\sum_{n\ge0}\frac{z^n}{B_n}\sum_{k=0}^n C_{n,k}u^k
=U(z)F((u-1)z).
$$

Set $u=0$. Every nonempty alternating word has a first component, and the empty word contributes one. The left side is therefore $1$, so $U(z)F(-z)=1$. Substitution gives $F((u-1)z)/F(-z)$ for the bivariate series. This is the defining series for A117414, which proves the proposed interpretation in every row. [OEIS A117414](https://oeis.org/A117414)
