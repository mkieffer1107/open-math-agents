import A113889.Table95
import A113889.Prime293

namespace OMA.PrefixSeven
open OMA.S_oeis_a113889

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem suffix293 : HasPrime 62 := by
  refine ⟨2502, by decide, ?_⟩
  have hc : Nat.count Nat.Prime 293 = 62-1 := by decide +kernel
  have hp : prime 62 = 293 := by
    unfold prime
    rw [← hc]
    exact Nat.nth_count (by decide +kernel : Nat.Prime 293)
  rw [hp]
  exact OMA.JacobianReplay.prefix293

end OMA.PrefixSeven

theorem OMA.solution : OMA.R_oeis_a113889_R1.H1 := by
  intro n lo hi
  by_cases hn : n = 62
  · subst n
    exact OMA.PrefixSeven.suffix293
  · exact OMA.PrefixSeven.tableExcept62 n lo hi hn

#print axioms OMA.solution
