import Mathlib

/-! The combinatorial interpretation proposed by Geoffrey Critzer in OEIS
A117414 on April 26, 2023. The binomial-moment hypothesis below is precisely
the cardinality identity given by the marked-component bijection. -/

namespace A117414

open Finset Polynomial

abbrev Perm (n : ℕ) := Equiv.Perm (Fin (2 * n))

/-- Positions are zero-based; at even positions the next comparison is an ascent. -/
def UpDown {n : ℕ} (w : Perm n) : Prop :=
  ∀ i j : Fin (2 * n), i.val + 1 = j.val →
    if i.val % 2 = 0 then w i < w j else w j < w i

def pairs {n : ℕ} (w : Perm n) : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin n =>
    ((w ⟨2 * i.val, by omega⟩).val, (w ⟨2 * i.val + 1, by omega⟩).val)

/-- Delete the prefix ending at the last peak above the initial valley, then
repeat on the leftover suffix. The fuel is the number of available pairs. -/
def greedyCount : ℕ → List (ℕ × ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | fuel + 1, a :: rest =>
    1 + greedyCount fuel (((a :: rest).reverse.takeWhile (fun p => p.2 ≤ a.1)).reverse)

noncomputable def upDownPerms (n : ℕ) : Finset (Perm n) := by
  classical exact univ.filter UpDown

noncomputable def count (n k : ℕ) : ℕ :=
  ((upDownPerms n).filter (fun w => greedyCount n (pairs w) = k)).card

noncomputable def euler (n : ℕ) : ℕ := (upDownPerms n).card

def B (n : ℕ) : ℚ := (2 * n).factorial / 2 ^ n

noncomputable def Fneg : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1) ^ n / B n

noncomputable def numerator : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => C (1 / B n) * (X - 1) ^ n

/-- The OEIS row polynomial from its bivariate generating function. -/
noncomputable def triangle (n : ℕ) : Polynomial ℚ :=
  C (B n) * PowerSeries.coeff n (numerator * PowerSeries.map C Fneg⁻¹)

/-- Exact statement of Critzer's component-count conjecture. -/
def CritzerConjecture : Prop :=
  ∀ n k : ℕ, k ≤ n → (count n k : ℚ) = (triangle n).coeff k

/-- Both sides count alternating permutations with j marked components. -/
def MarkedMoments : Prop :=
  ∀ n j : ℕ, j ≤ n →
    ∑ k ∈ range (n + 1), count n k * k.choose j = (2*n).choose (2*j) * euler (n-j)

private theorem shifted_basis {n k : ℕ} (hk : k ≤ n) :
    (X : Polynomial ℚ) ^ k =
      ∑ j ∈ range (n + 1), (X - 1) ^ j * (k.choose j : Polynomial ℚ) := by
  have h := add_pow (X - 1 : Polynomial ℚ) 1 k
  simp only [sub_add_cancel, one_pow, mul_one] at h
  rw [h]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

noncomputable def countedRow (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (n+1), (X ^ k : Polynomial ℚ) * (count n k : Polynomial ℚ)

noncomputable def momentRow (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range (n+1), (X - 1) ^ j *
    (((2*n).choose (2*j) * euler (n-j) : ℕ) : Polynomial ℚ)

/-- The marked-component cardinality identity determines every row. -/
theorem row_from_moments (h : MarkedMoments) (n : ℕ) : countedRow n = momentRow n := by
  unfold countedRow momentRow
  calc
    _ = ∑ k ∈ range (n+1), ∑ j ∈ range (n+1),
        (X - 1) ^ j * ((count n k * k.choose j : ℕ) : Polynomial ℚ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [shifted_basis (show k ≤ n by simpa using hk), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum, ← Nat.cast_sum, h n j (by simpa using hj)]

private theorem count_zero_succ (n : ℕ) : count (n+1) 0 = 0 := by
  unfold count
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have h := (Finset.mem_filter.mp hw).2
  cases hpair : pairs w with
  | nil =>
    have hl := congrArg List.length hpair
    simp [pairs] at hl
  | cons a tl => simp [hpair, greedyCount] at h

private theorem count_zero_zero : count 0 0 = 1 := by
  classical
  have hU : upDownPerms 0 = univ := by
    apply Finset.filter_true_of_mem
    intro w _ i
    exact Fin.elim0 i
  simp [count, hU, greedyCount, Perm]

private theorem countedRow_coeff {n k : ℕ} (hk : k ≤ n) :
    (countedRow n).coeff k = (count n k : ℚ) := by
  unfold countedRow
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [show (count n k : Polynomial ℚ) = C (count n k : ℚ) by simp]
    simp
  · intro j _ hj
    rw [show (count n j : Polynomial ℚ) = C (count n j : ℚ) by simp]
    simp [Polynomial.coeff_X_pow, Ne.symm hj]
  · intro h
    exact False.elim <| h (Finset.mem_range.mpr (by omega))

private theorem B_ne_zero (n : ℕ) : B n ≠ 0 := by unfold B; positivity

private theorem B_factor (a b : ℕ) :
    B (a+b) = ((2*(a+b)).choose (2*b) : ℚ) * B a * B b := by
  have hc : ((2*a+2*b).factorial : ℚ) =
      ((2*a+2*b).choose (2*b) : ℚ) * (2*a).factorial * (2*b).factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial (2*a) (2*b)).symm
  unfold B
  rw [Nat.mul_add, hc, pow_add]
  field_simp

noncomputable def eulerSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (euler n : ℚ) / B n

private theorem moment_series (n : ℕ) :
    momentRow n = C (B n) *
      PowerSeries.coeff n (numerator * PowerSeries.map C eulerSeries) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa using hj
  have h := B_factor (n-j) j
  rw [Nat.sub_add_cancel hj'] at h
  simp only [numerator, eulerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  have hs : B n * (1/B j) * (euler (n-j) / B (n-j)) =
      (((2*n).choose (2*j) * euler (n-j) : ℕ) : ℚ) := by
    rw [h]
    push_cast
    field_simp [B_ne_zero]
  have hC : (((2*n).choose (2*j) * euler (n-j) : ℕ) : Polynomial ℚ) =
      C (B n) * C (1/B j) * C (euler (n-j) / B (n-j)) := by
    rw [← map_mul, ← map_mul, hs]
    simp
  rw [hC]
  ring

def evalZero : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0

private theorem eval_numerator : PowerSeries.map evalZero numerator = Fneg := by
  ext n
  simp [evalZero, numerator, Fneg, div_eq_inv_mul, mul_comm]

private theorem eval_countedRow (n : ℕ) :
    evalZero (countedRow n) = if n = 0 then 1 else 0 := by
  have h : evalZero (countedRow n) = (countedRow n).coeff 0 :=
    (Polynomial.coeff_zero_eq_eval_zero _).symm
  rw [h, countedRow_coeff (Nat.zero_le n)]
  cases n with
  | zero => simp [count_zero_zero]
  | succ n => simp [count_zero_succ]

private theorem eulerSeries_eq_inv (h : MarkedMoments) : eulerSeries = Fneg⁻¹ := by
  have hmap : PowerSeries.map evalZero (PowerSeries.map C eulerSeries) = eulerSeries := by
    ext n
    simp [evalZero]
  have hprod : Fneg * eulerSeries = 1 := by
    rw [← eval_numerator, ← hmap, ← map_mul]
    ext n
    have hh := congrArg evalZero ((row_from_moments h n).trans (moment_series n))
    rw [eval_countedRow, map_mul] at hh
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_one]
    have hC : evalZero (C (B n)) = B n := by simp [evalZero]
    rw [hC] at hh
    by_cases hn : n = 0
    · subst n
      simpa [B] using hh.symm
    · simp [hn] at hh ⊢
      exact hh.resolve_left (B_ne_zero n)
  have hc : PowerSeries.constantCoeff Fneg ≠ 0 := by simp [Fneg, B]
  calc
    eulerSeries = (Fneg⁻¹ * Fneg) * eulerSeries := by
      rw [PowerSeries.inv_mul_cancel _ hc, one_mul]
    _ = Fneg⁻¹ := by rw [mul_assoc, hprod, mul_one]

/-- The marked-component bijection alone implies the exact generating-function
conjecture, including its secant-number normalization. -/
theorem of_marked_moments (h : MarkedMoments) : CritzerConjecture := by
  intro n k hk
  rw [← countedRow_coeff hk, row_from_moments h, moment_series, eulerSeries_eq_inv h]
  rfl

end A117414

#print axioms A117414.of_marked_moments
