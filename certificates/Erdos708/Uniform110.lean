import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! An interval whose minimum product cover for eighty squarefree triple
products is exactly 110. The lower bound applies to every subset of the
interval. The matching upper bound exhibits and checks a subset. -/

namespace OMA.Uniform110

open Finset

def lower : Finset ℕ := {1009, 1013, 1019, 1021, 1031}
def upper : Finset ℕ := {1091, 1093, 1097, 1103}
def support := lower ∪ upper
def source : Finset ℕ := support.biUnion fun p => support.biUnion fun q =>
  ((support.filter fun r => p ∈ lower ∧ p < q ∧ q < r).image fun r => p * q * r)
def centre : ℕ := 4993823934128763127649593488564279741322687168762090261782581631713140044000586636272041165267155
def length : ℕ := 1247500721
def lo := centre - length / 2
def hi := centre + length / 2
def inside (b : ℕ) : Prop := lo ≤ b ∧ b ≤ hi
private def mass (b : ℕ) : ℕ := ∑ p ∈ support, b.factorization p
private def cap (p : ℕ) : ℕ := if p ∈ lower then 3 else 2

private theorem support_prime : ∀ p ∈ support, Nat.Prime p := by decide +kernel
private theorem mass_prime {p : ℕ} (hp : p ∈ support) : mass p = 1 := by
  simp [mass, (support_prime p hp).factorization, Finsupp.single_apply, hp]

private theorem mass_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    mass (a * b) = mass a + mass b := by
  simp [mass, Nat.factorization_mul ha hb, Finset.sum_add_distrib]

private theorem mass_prod {A : Finset ℕ} (h : ∀ a ∈ A, a ≠ 0) :
    mass (∏ a ∈ A, a) = ∑ a ∈ A, mass a := by
  simp only [mass, Nat.factorization_prod_apply h]
  exact Finset.sum_comm

private theorem extract {b : ℕ} (hb : b ≠ 0) (hm : 0 < mass b) :
    ∃ p ∈ support, ∃ x : ℕ, x ≠ 0 ∧ b = p * x ∧ mass b = mass x + 1 := by
  classical
  have some : ∃ p ∈ support, p ∣ b := by
    by_contra h
    have zero (p) (hp : p ∈ support) : b.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => h ⟨p, hp, hd⟩)
    have mz : mass b = 0 := Finset.sum_eq_zero zero
    omega
  obtain ⟨p, hp, x, hx⟩ := some
  have xp : x ≠ 0 := fun eq => hb (by simp [hx, eq])
  refine ⟨p, hp, x, xp, hx, ?_⟩
  rw [hx, mass_mul (support_prime p hp).ne_zero xp, mass_prime hp, Nat.add_comm]

private theorem lonely {d x y : ℕ} (hd : 0 < d) (hx : d ∣ x) (hy : d ∣ y)
    (h₁ : x < y + d) (h₂ : y < x + d) : x = y := by
  obtain ⟨j, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := hy
  rw [← Nat.mul_succ] at h₁ h₂
  have a := (Nat.mul_lt_mul_left hd).mp h₁
  have b := (Nat.mul_lt_mul_left hd).mp h₂
  have eq : j = k := by omega
  rw [eq]

private theorem gap {d k x : ℕ} (hd : 0 < d) (h₁ : d * k < x)
    (h₂ : x < d * (k + 1)) : ¬ d ∣ x := by
  rintro ⟨j, rfl⟩
  have a := (Nat.mul_lt_mul_left hd).mp h₁
  have b := (Nat.mul_lt_mul_left hd).mp h₂
  omega

private def phase (d : ℕ) : Prop :=
  (d ∣ centre ∧ hi < centre + d ∧ centre < lo + d) ∨
    (d * (lo / d) < lo ∧ hi < d * (lo / d + 1))
private instance (d : ℕ) : Decidable (phase d) := by unfold phase; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem phases : ∀ p ∈ support, ∀ q ∈ support, ∀ r ∈ support,
    phase (p * q * r) := by decide +kernel

private theorem off_centre {b : ℕ} (h : inside b) (ne : b ≠ centre) :
    mass b ≤ 2 := by
  have positive : 0 < lo := by decide +kernel
  have bnz := (lt_of_lt_of_le positive h.1).ne'
  by_contra! too_many
  obtain ⟨p, hp, x, nx, bx, bxm⟩ := extract bnz (by omega)
  obtain ⟨q, hq, y, ny, xy, xym⟩ := extract nx (by omega)
  obtain ⟨r, hr, z, _, yz, _⟩ := extract ny (by omega)
  have dvd : p * q * r ∣ b := ⟨z, by rw [bx, xy, yz]; ac_rfl⟩
  have pos := Nat.mul_pos (Nat.mul_pos (support_prime p hp).pos (support_prime q hq).pos)
    (support_prime r hr).pos
  rcases phases p hp q hq r hr with ⟨hc, top, bottom⟩ | ⟨bottom, top⟩
  · exact ne (lonely pos dvd hc (lt_of_le_of_lt h.2 top)
      (lt_of_lt_of_le bottom (Nat.add_le_add_right h.1 _)))
  · exact (gap pos (lt_of_lt_of_le bottom h.1) (lt_of_le_of_lt h.2 top)) dvd

private theorem centre_capacity : mass centre ≤ 23 := by
  have nonzero : centre ≠ 0 := by decide +kernel
  have phases' : ∀ p ∈ support, ¬ p ^ (cap p + 1) ∣ centre := by decide +kernel
  have one (p) (hp : p ∈ support) : centre.factorization p ≤ cap p := by
    have := mt ((support_prime p hp).pow_dvd_iff_le_factorization nonzero).mpr (phases' p hp)
    omega
  have total : ∑ p ∈ support, cap p = 23 := by decide +kernel
  calc
    mass centre ≤ ∑ p ∈ support, cap p := Finset.sum_le_sum one
    _ = 23 := total

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inputs : source.card = 80 ∧ source.max' (by decide) = length ∧ hi + 1 - lo = length :=
  by decide +kernel

private theorem source_mass {a : ℕ} (ha : a ∈ source) : a ≠ 0 ∧ mass a = 3 := by
  obtain ⟨p, hp, rest⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨q, hq, rest'⟩ := Finset.mem_biUnion.mp rest
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp rest'
  have memr := (Finset.mem_filter.mp hr).1
  have pp := (support_prime p hp).ne_zero
  have pq := (support_prime q hq).ne_zero
  have pr := (support_prime r memr).ne_zero
  exact ⟨mul_ne_zero (mul_ne_zero pp pq) pr, by
    rw [mass_mul (mul_ne_zero pp pq) pr, mass_mul pp pq,
      mass_prime hp, mass_prime hq, mass_prime memr]⟩

/-- Every covering subset of the specified interval has at least 110 sites. -/
theorem at_least_110 {B : Finset ℕ} (hb : ∀ b ∈ B, inside b)
    (hdiv : (∏ a ∈ source, a) ∣ ∏ b ∈ B, b) : 110 ≤ B.card := by
  classical
  have pos : 0 < lo := by decide +kernel
  have unz (a) (ha : a ∈ source) := (source_mass ha).1
  have bnz (b) (h : b ∈ B) := (lt_of_lt_of_le pos (hb b h).1).ne'
  have ma := Finset.prod_ne_zero_iff.mpr unz
  have mb := Finset.prod_ne_zero_iff.mpr bnz
  have mono : mass (∏ a ∈ source, a) ≤ mass (∏ b ∈ B, b) :=
    Finset.sum_le_sum (fun p _ => (Nat.factorization_le_iff_dvd ma mb).mpr hdiv p)
  have msource : (∑ a ∈ source, mass a) = 240 := by
    calc
      _ = ∑ _a ∈ source, 3 := Finset.sum_congr rfl (fun a ha => (source_mass ha).2)
      _ = 240 := by simp [inputs.1]
  rw [mass_prod unz, mass_prod bnz, msource] at mono
  have cap' (b) (h : b ∈ B) : mass b ≤ 2 + (if b = centre then 21 else 0) := by
    by_cases eq : b = centre
    · simpa [eq] using centre_capacity
    · simpa [eq] using off_centre (hb b h) eq
  have upper_bound := Finset.sum_le_sum cap'
  have bonus : (∑ b ∈ B, if b = centre then 21 else 0) ≤ 21 := by
    by_cases h : centre ∈ B <;> simp [h]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at upper_bound
  omega

private def offsets : List ℤ := [
    -623709520, -623707244, -623679969, -623666619, -623658149, -623606778, -623546867, -623508591,
    -623491370, -623490920, -623477188, -623475162, -623417421, -623379718, -623365862, -623358667,
    -623347214, -623323212, -623284343, -623239120, -623199001, -623184857, -623181764, -623169392,
    -623166299, -623150834, -623145365, -623065572, -623016600, -622999277, -622903808, -622895146,
    -622884583, -622768139, -622740572, -622701774, -622676249, -622672178, -622638551, -622632346,
    -622595753, -622568240, -622516963, -622465686, -622464188, -622444941, -622412129, -622357823,
    -622350040, -622306160, -622291899, -622251458, -622218029, -622162453, -622158602, -622143841,
    -622116741, -622078764, -622053850, -622047491, -622044571, -622039416, -622026013, -621948688,
    -621935374, -621687199, -621641976, -621620535, -621598073, -621585821, -621562338, -621548221,
    -621520708, -621481986, -621456511, -621419785, -621412694, -621240484, -621194899, -621144249,
    -621118203, -621112846, -621092878, -621064090, -621029410, -620922843, -620912533, -620907378,
    -620901192, -620898099, -620515813, -620500498, -620469868, -620448427, -620424264, -620402865,
    -620380447, -620077804, -620011439, -620011329, -619776371, -618993248, -617975167, -616957086,
    -615939005, -614920924, -613902843, -612884762, -611866681, 0]
def chosen : Finset ℕ := (offsets.map fun i => ((centre : ℤ) + i).toNat).toFinset
private instance (b : ℕ) : Decidable (inside b) := by unfold inside; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The displayed 110 sites lie in the window and pay the product of all 80 inputs. -/
theorem matching_cover : chosen.card = 110 ∧ (∀ b ∈ chosen, inside b) ∧
    (∏ a ∈ source, a) ∣ ∏ b ∈ chosen, b := by decide +kernel

end OMA.Uniform110

#print axioms OMA.Uniform110.at_least_110
#print axioms OMA.Uniform110.matching_cover
