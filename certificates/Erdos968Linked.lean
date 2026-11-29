import Util.MaynardTao.BFT.Result
import Erdos968Cluster
import Erdos968Runs

/-! Uses the merged first reduction for Erdős 968 and its merged Chebyshev
prime-density proof. The remaining cluster input is supplied by the existing
formal consecutive-prime theorem. -/

namespace PrimeRatioTriples
open OMA.R_Erdos968_erdos_968_variants_infinite_decreasingTriples_R1

theorem bounded_intervals : H1 :=
  clusters_of_consecutive_primes MaynardBFT.consecutive_primes

theorem decreasing_triples : type_of% @Erdos968.erdos_968.variants.infinite_decreasingTriples :=
  main bounded_intervals OMA.P2b968.sol

theorem arbitrary_decreasing_runs (m : ℕ) :
    {r : ℕ | ∀ j < m, Erdos968.u (r+j+1) < Erdos968.u (r+j)}.Infinite :=
  decreasing_runs_of_consecutive_primes MaynardBFT.consecutive_primes m

#print axioms arbitrary_decreasing_runs
#print axioms bounded_intervals
#print axioms decreasing_triples
end PrimeRatioTriples
