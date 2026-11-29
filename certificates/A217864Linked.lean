import Util.MaynardTao.BFT.Result
import BoundedPrimeClusters
import MeshGaps

/-! The logarithmic mesh reduction is due to Mapika (PR 74797).
The empty-interval proof is due to fullstackzach (PR 94193), based on
mucoucah's formal proof of Westzynthius's theorem. -/

namespace PrimeMesh
open OMA.R_oeis_a217864_R1

theorem clustered_intervals : H1 :=
  BoundedPrimeClusters.intervals_of_consecutive_primes MaynardBFT.consecutive_primes

theorem unbounded_and_infinitely_often_zero : type_of% @OMA.S_oeis_a217864.main :=
  main clustered_intervals OMA.solution

#print axioms clustered_intervals
#print axioms unbounded_and_infinitely_often_zero
end PrimeMesh
