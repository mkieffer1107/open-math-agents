import OMAStatements.S_oeis_a244349

/-!
Practical differences in strings of consecutive primes, OEIS A244349.
The input to `of_consecutive_primes` is the bounded-span theorem of Banks,
Freiberg and Turnage-Butterbaugh (Corollary 3, arXiv:1311.7003), in the
exact Lean signature of `MaynardBFT.consecutive_primes` in plby/lean-proofs.
-/

namespace A244349

open OMA.S_oeis_a244349

private def binaryParts (n : ℕ) : Finset ℕ :=
  n.bitIndices.toFinset.image (fun i => 2 ^ i)

private lemma sum_binaryParts (n : ℕ) : ∑ x ∈ binaryParts n, x = n := by
  rw [binaryParts, Finset.sum_image (Nat.pow_right_injective (by decide : 2 ≤ 2)).injOn]
  exact Finset.sum_toFinset_bitIndices_two_pow n

private lemma binaryParts_spec {x n a : ℕ} (hx : x ∈ binaryParts n) (hn : n ≤ 2 ^ a) :
    0 < x ∧ x ≤ n ∧ x ∣ 2 ^ a := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have h := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)
  exact ⟨by positivity, h, pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp (h.trans hn))⟩

/-- Binary expansions of the quotient and remainder give disjoint divisor sums. -/
theorem practical_mul_two_pow (j a : ℕ) (hj : 0 < j) (hja : j ≤ 2 ^ a) :
    IsPractical (j * 2 ^ a) := by
  refine ⟨by positivity, fun t _ ht => ?_⟩
  have hr := Nat.mod_lt t hj
  have hq := Nat.div_le_of_le_mul ht
  let R := binaryParts (t % j)
  let Q := binaryParts (t / j)
  let S := Q.image (fun x => j * x)
  have hrSpec {x} (hx : x ∈ R) := binaryParts_spec hx (hr.le.trans hja)
  have hqSpec {x} (hx : x ∈ Q) := binaryParts_spec hx hq
  have hdisj : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun x hx hs => ?_
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ (hqSpec hb).1)) ((hrSpec hx).2.1.trans_lt hr)
  refine ⟨R ∪ S, ?_, ?_⟩
  · intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact dvd_mul_of_dvd_right (hrSpec hx).2.2 j
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact mul_dvd_mul_left j (hqSpec hb).2.2
  · have hsumS : ∑ x ∈ S, x = j * (t / j) := by
      change ∑ x ∈ Q.image (fun x => j * x), x = _
      rw [Finset.sum_image, ← Finset.mul_sum, sum_binaryParts]
      intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_left hj h
    rw [Finset.sum_union hdisj, hsumS, sum_binaryParts, Nat.mod_add_div]

/-- Applying the uniform bounded-span theorem gives the full OEIS claim. -/
theorem of_consecutive_primes
    (runs : ∀ m : ℕ, 0 < m → ∃ C : ℕ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ a : ℤ,
      Int.gcd a (q : ℤ) = 1 → ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
        (∀ j, j < m → (Nat.nth Nat.Prime (r + j) : ℤ) ≡ a [ZMOD (q : ℤ)]) ∧
        Nat.nth Nat.Prime (r + m - 1) - Nat.nth Nat.Prime r ≤ q * C) :
    type_of% @OMA.S_oeis_a244349.main := by
  intro m hm
  obtain ⟨C, _, cluster⟩ := runs (m + 1) (by omega)
  let q := 2 ^ C
  have hq : 0 < q := by dsimp [q]; positivity
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨r, hr, congruent, span⟩ := cluster q hq 1 (by simp) N
  refine ⟨r + 1, ⟨by omega, ?_⟩, by omega⟩
  intro i j hij hj
  have hcon := (congruent i (by omega)).trans (congruent j (by omega)).symm
  obtain ⟨d, hd⟩ := (Int.natCast_modEq_iff.mp hcon).dvd'
  have hp := mono (show r + i < r + j by omega)
  have h₁ := mono.monotone (show r ≤ r + i by omega)
  have h₂ := mono.monotone (show r + j ≤ r + (m + 1) - 1 by omega)
  have hbound : q * d ≤ q * C := hd ▸ (tsub_le_tsub h₂ h₁).trans span
  have hdC := Nat.le_of_mul_le_mul_left hbound hq
  have hdpos : 0 < d := by
    by_contra! hz
    have hz' := Nat.eq_zero_of_le_zero hz
    have hdiff := Nat.sub_pos_of_lt hp
    rw [hd, hz', mul_zero] at hdiff
    exact (Nat.lt_irrefl _ hdiff)
  change IsPractical (Nat.nth Nat.Prime (r + 1 + j - 1) - Nat.nth Nat.Prime (r + 1 + i - 1))
  rw [show r + 1 + j - 1 = r + j by omega, show r + 1 + i - 1 = r + i by omega,
    hd, Nat.mul_comm]
  exact practical_mul_two_pow d C hdpos (hdC.trans (Nat.lt_two_pow_self.le))

end A244349

#print axioms A244349.practical_mul_two_pow
#print axioms A244349.of_consecutive_primes
