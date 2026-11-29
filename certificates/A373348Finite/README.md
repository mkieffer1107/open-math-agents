# Kernel-verified semiprime classification through smaller factor 1,000

For primes \(p<q\) with \(p\le 1{,}000\), the product \(pq\) belongs to A373348 if and only if \((p,q)=(2,103)\) or \((5,100003)\). There is no upper bound on \(q\). The Lean theorem is `OMA.R_oeis_a373348_R1.bounded_classification`. It depends on `propext`, `Classical.choice`, and `Quot.sound`.

To replay the result, use the pinned project Lean environment with its A373348 statement module built. The arithmetic generator reads the published TSV and proposes finite certificates, each of which Lean checks against the actual digit condition. Separate modules cover 13 through 100 and then consecutive blocks of 25. One theorem combines all the blocks. The final file applies that theorem to the exact divisor-count definition in the original reduction. [Official reduction and Lean source](https://github.com/lefttosolve2/open-math-agents/pull/120368/files)

Set `kit` to this directory, `output` to a fresh build directory, and `reduction` to the verified Lean file from that pull request, then run the following command from the Lake environment.

```sh
lake env python3 "$kit/replay.py" --output "$output" --reduction "$reduction" --jobs 4
```

For every integer base \(p\ge13\), the possible integers \(q>p\) in the digit window constitute exactly two or three consecutive integers. This uniform theorem is `OMA.R_oeis_a373348_R1.exact_digit_window`. It bounds the number of integers satisfying the digit condition before any primality test. The replay also checks this theorem.
