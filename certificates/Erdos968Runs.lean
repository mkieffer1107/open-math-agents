import Erdos968Density

/-! For each fixed length, bounded prime clusters supply infinitely many
strictly decreasing runs of the normalized primes p_n/(n+1). The
single-step inequality and the prime-density estimate are from the merged
first reduction for the decreasing-triple variant of Erdős 968. -/

namespace PrimeRatioTriples
open Erdos968 OMA.R_Erdos968_erdos_968_variants_infinite_decreasingTriples_R1

theorem decreasing_runs_of_consecutive_primes
    (runs : ∀ m : ℕ, 0 < m → ∃ C : ℕ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ a : ℤ,
      Int.gcd a (q : ℤ) = 1 → ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
        (∀ j, j < m → (Nat.nth Nat.Prime (r + j) : ℤ) ≡ a [ZMOD (q : ℤ)]) ∧
        Nat.nth Nat.Prime (r + m - 1) - Nat.nth Nat.Prime r ≤ q * C)
    (m : ℕ) : {r : ℕ | ∀ j < m, u (r+j+1) < u (r+j)}.Infinite := by
  obtain ⟨C,_,cluster⟩ := runs (m+1) (by omega)
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 (eventual_large OMA.P2b968.sol C)
  have mono : Monotone (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨r,hr,_,span⟩ := cluster 1 (by decide) 1 (by decide) (max (N+1) T)
  refine ⟨r,?_,by omega⟩
  intro j hj
  have lo : Nat.nth Nat.Prime r ≤ Nat.nth Nat.Prime (r+j) := mono (by omega)
  have hi : Nat.nth Nat.Prime (r+j+1) ≤ Nat.nth Nat.Prime (r+m) := mono (by omega)
  rw [show r+(m+1)-1 = r+m by omega,Nat.one_mul] at span
  apply ratio_step (r+j) C (by omega) (hT _ (by omega))

#print axioms decreasing_runs_of_consecutive_primes
end PrimeRatioTriples
