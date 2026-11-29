# Least seven-prefix lengths for 96 primes

For each prime index from 5 through 100, `entries.tsv` gives the least positive number of decimal sevens that can be placed before that prime to produce another prime. The largest entry is index 62. Its prime is 293, and its first successful prefix contains 2,502 sevens. Joshua Albert reported verification of the conjecture for indices below 100 in the OEIS entry in 2006. The table here records the individual minima and includes witnesses for their independent verification. [OEIS A113889](https://oeis.org/A113889)

Run `python3 verify.py` with PARI/GP available as `gp`, or pass its executable with `--gp`. Python reconstructs every decimal number, verifies each seed's prime index, and replays all proper divisors and Fermat witnesses in `composites.tsv`. A row of kind `d` supplies a divisor strictly between 1 and the number. A row of kind `f` supplies a base whose residue fails Fermat's congruence. PARI/GP verifies the elliptic-curve certificates in `primality.json.gz` and handles primes below 2⁶⁴ through the integer base case of its certificate format. [PARI/GP documentation for prime certificates](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#primecertisvalid)

The finite table leaves the conjecture for all larger prime indices open.
