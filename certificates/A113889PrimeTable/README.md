# Prime prefixes for the first 100 prime indices

`OMA.solution` proves that for each one-based prime index from 5 through 100, prefixing one or more sevens to the corresponding prime gives another prime. The original conjecture for every index greater than four remains open. Joshua Albert reported a numerical verification for indices below 100 in 2006. [OEIS A113889](https://oeis.org/A113889)

For index 62 the suffix is 293 and the witness has 2,502 leading sevens. `Kernel.lean` proves a primality criterion using scalar multiplication in Jacobian coordinates. The 31 `Part` modules verify 248 links in an elliptic certificate for this 2,505-digit number. `Prime293.lean` combines those links with a Lucas certificate at the bottom of the chain. `Table95.lean` checks the other 95 prime witnesses, including the 464-digit witness for suffix 449. `Solution.lean` combines both proofs at the exact finite reduction statement.

The Lucas checker is adapted from @ehsanmok's A231577 proof. The point-count bound uses the injection from the A072849 proof, which credits Kim Morrison's Hex ECPP implementation under the Apache License 2.0. The Jacobian formulas use Mathlib's group law. The source notice and license are reproduced in `Table95.lean`.

## Replay

Run `python3 replay.py <project> --jobs 4` with a prepared Lean project containing the merged A113889 statement and reduction. The checker used Lean 4.33.1 and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The script compiles every module from source and checks Lean's axiom report for the final theorem. `--jobs` controls how many independent certificate modules run at the same time.
