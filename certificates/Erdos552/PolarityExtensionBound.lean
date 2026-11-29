import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Arithmetic and summation in the finite-plane polarity extension bound. -/

namespace PolarityExtension

/-- When `e` incidences have been lost and at most one survives, this bounds
    the number of ordered pairs in the original neighborhood. -/
theorem lostPairs (m e : ℕ) (hm : m ≤ e + 1) :
    m * (m - 1) ≤ e * (e - 1) + 2 * e := by
  cases e with
  | zero => interval_cases m <;> decide
  | succ k =>
    calc
      m * (m-1) ≤ (k+1+1)*(k+1) := Nat.mul_le_mul hm (by omega)
      _ = (k+1)*((k+1)-1)+2*(k+1) := by
        rw [Nat.add_sub_cancel]
        ring

/-- Summing the per-vertex incidence budget gives the joint bound on all new
    old-neighborhood degrees. Real coercions permit ordinary subtraction. -/
theorem jointCount {V X : Type*} [Fintype V] [Fintype X]
    (h t : X → ℝ) (j K : V → ℝ) (s : ℝ)
    (hK : ∀ v, 0 ≤ K v) (hj : ∀ v, 0 ≤ j v)
    (hcap : ∀ v, K v ≤ 1 + j v)
    (pairs : (∑ x, h x * (h x - 1)) ≤ ∑ v, (K v * (K v - 1) + 2*j v*K v))
    (inter : ∑ x, h x = ∑ v, j v)
    (wedges : (∑ v, j v * (j v - 1)) + (∑ x, t x * (t x - 1)) ≤ s*(s-1)) :
    (∑ x, h x * (h x - 7)) + 3*(∑ x, t x * (t x - 1)) ≤ 3*s*(s-1) := by
  have hv (v : V) : K v * (K v - 1) + 2*j v*K v ≤ 3*(j v*(j v-1))+6*j v := by
    have hk := mul_nonneg (show 0 ≤ 1+j v-K v by linarith [hcap v])
      (show 0 ≤ K v+3*j v by linarith [hK v, hj v])
    nlinarith
  have hh : (∑ x, h x * (h x - 7)) = (∑ x, h x * (h x - 1)) - 6*(∑ x, h x) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hv v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs pairs
  rw [hh, inter]
  linarith

/-- Weighted Cauchy–Schwarz converts the mean-degree inequality into the
    quantitative lower bound on the number `s` of new vertices. -/
theorem quadratic (q s a b : ℝ) (hq : 4 ≤ q) (hdegree : q ≤ a+b)
    (hmean : (b-7/2)^2 + 3*(a-1/2)^2 ≤ 3*(s-1)+13) :
    (q-4)^2/4 - 10/3 ≤ s := by
  have hmono := mul_nonneg (show 0 ≤ a+b-q by linarith) (show 0 ≤ a+b+q-8 by linarith)
  nlinarith [sq_nonneg (b-3*a-2)]

end PolarityExtension

#print axioms PolarityExtension.lostPairs
#print axioms PolarityExtension.jointCount
#print axioms PolarityExtension.quadratic
