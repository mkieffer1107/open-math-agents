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

## Two further consequences

The same analytic theorem also supplies the bounded-cluster hypothesis for the decreasing-triple variant of Erdős 968 and for OEIS A217864. In the first application a bounded run occurs where the normalizing factor already exceeds its span. This gives infinitely many strictly decreasing runs of \(p_n/(n+1)\) of every fixed length. In the second application, enough primes in a bounded interval force a large count on Perry's mesh. The empty intervals come from an independently submitted proof of the large-gap half. [Erdős 968](https://www.erdosproblems.com/968) · [OEIS A217864](https://oeis.org/A217864) · [Mapika’s mesh reduction](https://github.com/lefttosolve2/open-math-agents/pull/74797) · [fullstackzach’s proof of the empty-interval half, building on mucoucah](https://github.com/lefttosolve2/open-math-agents/pull/94193)

For these links run the verification from the Google DeepMind Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Set `project` to a Git checkout of Open Math Agents that contains commit `5a59658a7abc572b0428fbaf93fd6eca82cf8013`. Set `empty` to the unchanged Lean file from commit `fa97aaa0a962ace427065887f2b9a148e5e8d66f` of PR 94193. The script checks its SHA-256 before use. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) · [Empty-interval proof source](https://github.com/fullstackzach/open-math-agents/blob/fa97aaa0a962ace427065887f2b9a148e5e8d66f/proofs/oeis-a217864.R1.H2.lean)

```sh
lake build 'FormalConjectures.ErdosProblems.«968»'
lake env python3 "$kit/replay_links.py" --output "$build" --project "$project" --empty-interval-proof "$empty"
```
