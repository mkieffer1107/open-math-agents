# Practical differences in long runs of consecutive primes

For every positive integer \(m\), there are infinitely many runs of \(m+1\) consecutive primes in which each positive pairwise difference is practical. Banks, Freiberg, and Turnage-Butterbaugh give bounded runs in any reduced residue class. Choose the modulus to be a power of two large enough that every difference in the run has the form \(j2^a\) with \(1\le j\le2^a\). Such numbers are practical by a binary expansion of the quotient and remainder. [Analytic result, Corollary 3](https://arxiv.org/abs/1311.7003)

The module `A244349PracticalGaps` proves the implication from the exact signature of `MaynardBFT.consecutive_primes`. The module `A244349Linked` applies that theorem to the OEIS statement and prints the axioms of both proofs.

## Reproducing the dependency chain

Use Lean 4.33.1 and a Lake project with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. The checker uses Python 3, Git, and the standard `patch` command. Clone the two source repositories at the following revisions. The preparation script reads the recorded revision directly from Git. [plby/lean-proofs at 8822f7d](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e) · [FormalPantheon at ffbb65c](https://github.com/frenzymath/FormalPantheon/tree/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1)

Set the shell variable `kit` to this directory, `proofs` and `pantheon` to the respective Git checkouts, and `build` to a fresh output directory. Run the following commands from the Lake project.

```sh
python3 "$kit/prepare.py" --lean-proofs "$proofs" --formal-pantheon "$pantheon" --output "$build"
lake env python3 "$kit/replay.py" --output "$build" --jobs 4
```

The manifest verifies the original and compiled SHA-256 of each of the 653 sources. The preparation step applies three published compatibility patches from the pinned Lean proofs repository and the included symbolic proof patch. That last patch keeps two elementary inequalities symbolic so that Lean can check them without evaluating a power whose exponent exceeds its numerical reduction limit. Its public theorem statements agree with the originals.

The replay rebuilds changed dependencies and records a fingerprint for each compiled module. It accepts the final theorem only if its reported axioms are contained in `propext`, `Classical.choice`, and `Quot.sound`. The report is written to `verified.json` inside the chosen output directory.
