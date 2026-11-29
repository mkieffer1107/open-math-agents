import Util.MaynardTao.BFT.Result
import A244349PracticalGaps

theorem A244349.full : type_of% @OMA.S_oeis_a244349.main :=
  A244349.of_consecutive_primes MaynardBFT.consecutive_primes

#print axioms MaynardBFT.consecutive_primes
#print axioms A244349.of_consecutive_primes
#print axioms A244349.full
