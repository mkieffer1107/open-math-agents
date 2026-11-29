import Mathlib

/-! The cluster input of Erdős 968 follows from the formal Banks–Freiberg–
Turnage-Butterbaugh theorem by setting the run length to three and the modulus to one.
The premise is the type of `MaynardBFT.consecutive_primes` in plby/lean-proofs,
commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e. -/

namespace PrimeRatioTriples

/-- A run of three consecutive primes in bounded span supplies three distinct
members of a uniformly bounded interval, arbitrarily far along the number line. -/
theorem clusters_of_consecutive_primes
    (runs : ∀ m : ℕ, 0 < m → ∃ C : ℕ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ a : ℤ,
      Int.gcd a (q : ℤ) = 1 → ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
        (∀ j, j < m → (Nat.nth Nat.Prime (r + j) : ℤ) ≡ a [ZMOD (q : ℤ)]) ∧
        Nat.nth Nat.Prime (r + m - 1) - Nat.nth Nat.Prime r ≤ q * C) :
    ∃ B : ℕ, ∀ X : ℕ, ∃ m ≥ X, 3 ≤ ((Finset.Icc m (m+B)).filter Nat.Prime).card := by
  obtain ⟨B,_,cluster⟩ := runs 3 (by decide)
  refine ⟨B, fun X => ?_⟩
  obtain ⟨r,hr,_,span⟩ := cluster 1 (by decide) 1 (by decide) X
  let f (j : ℕ) := Nat.nth Nat.Prime (r+j)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have grow : StrictMono f := fun a b hab => mono (Nat.add_lt_add_left hab r)
  have hfar : r ≤ f 0 := by
    simpa [f] using ((Nat.le_add_right r 2).trans (Nat.add_two_le_nth_prime r))
  have hspan : f 2 ≤ f 0+B := by
    rw [show r+3-1 = r+2 by omega, Nat.one_mul] at span
    simp only [f, Nat.add_zero]
    omega
  refine ⟨f 0,hr.trans hfar,?_⟩
  have maps : Set.MapsTo f (Finset.range 3) ((Finset.Icc (f 0) (f 0+B)).filter Nat.Prime) := by
    intro j hj
    have hlt : j < 3 := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨grow.monotone (Nat.zero_le _),
      (grow.monotone (show j ≤ 2 by omega)).trans hspan⟩,
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (r+j)⟩
  simpa using Finset.card_le_card_of_injOn f maps grow.injective.injOn

#print axioms clusters_of_consecutive_primes
end PrimeRatioTriples
