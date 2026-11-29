import Mathlib

/-! Bounded prime clusters from the consecutive-prime theorem of Banks,
Freiberg and Turnage-Butterbaugh. The premise matches the formal statement
`MaynardBFT.consecutive_primes`. -/

namespace BoundedPrimeClusters

theorem intervals_of_consecutive_primes
    (runs : ∀ m : ℕ, 0 < m → ∃ C : ℕ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ a : ℤ,
      Int.gcd a (q : ℤ) = 1 → ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
        (∀ j, j < m → (Nat.nth Nat.Prime (r + j) : ℤ) ≡ a [ZMOD (q : ℤ)]) ∧
        Nat.nth Nat.Prime (r + m - 1) - Nat.nth Nat.Prime r ≤ q * C) :
    ∀ k : ℕ, ∃ L : ℕ, ∀ T : ℕ, ∃ x ≥ T,
      k ≤ ((Finset.Icc x (x+L)).filter Nat.Prime).card := by
  intro k
  obtain ⟨L,_,cluster⟩ := runs (k+1) (by omega)
  refine ⟨L, fun T => ?_⟩
  obtain ⟨r,hr,_,span⟩ := cluster 1 (by decide) 1 (by decide) T
  let f (j : ℕ) := Nat.nth Nat.Prime (r+j)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have grow : StrictMono f := fun a b hab => mono (Nat.add_lt_add_left hab r)
  have hfar : r ≤ f 0 := by
    simpa [f] using ((Nat.le_add_right r 2).trans (Nat.add_two_le_nth_prime r))
  have hspan : f k ≤ f 0+L := by
    rw [show r+(k+1)-1 = r+k by omega, Nat.one_mul] at span
    simp only [f, Nat.add_zero]
    omega
  refine ⟨f 0,hr.trans hfar,?_⟩
  have maps : Set.MapsTo f (Finset.range k) ((Finset.Icc (f 0) (f 0+L)).filter Nat.Prime) := by
    intro j hj
    have hlt : j < k := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨grow.monotone (Nat.zero_le _),
      (grow.monotone hlt.le).trans hspan⟩,Nat.prime_nth_prime (r+j)⟩
  simpa using Finset.card_le_card_of_injOn f maps grow.injective.injOn

#print axioms intervals_of_consecutive_primes
end BoundedPrimeClusters
