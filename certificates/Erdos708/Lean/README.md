# Forest covers and a 43-input lower bound

`PrimeSiteCover.lean` completes a product cover from prescribed initial sites for a finite collection of pairwise coprime bases. Its proof allows different bases to share a site. `ForestCredits.lean` proves the saving of one site per forest edge even when many edges are assigned to the same multiple. `CoverAssembly.lean` combines these results and proves the required supply of multiples in every positive interval of the specified length. Its main theorem constructs an actual covering subset from the forest and eligible squares.

`Boundary.lean` gives independent Lean evidence for sharpness at 43. The explicit input consists of 43 semiprimes with maximum 18,419. Every covering subset of the displayed 18,419-site interval has at least 71 elements. The proof checks congruences for all support primes and uses them to bound the total valuation of any selected subset. The general semiprime theorem supplies the matching upper bound. The written graph decomposition and selection of an optimal forest are in the main article.

Run `python3 replay.py <project>` using a Lean 4.33.1 project with the pinned Mathlib. The script recompiles all four modules and checks the axiom reports for six theorems.
