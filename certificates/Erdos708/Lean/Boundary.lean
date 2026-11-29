import Mathlib

/-!
A concrete 43-element semiprime instance following @twb43-hash's two-group
lower construction for Erdős problem 708. The actual interval requires at
least 71 sites. The short arithmetic replay bounds the total exponent of the
11 support primes at every integer in the interval.
-/
namespace OMA.SemiprimeBoundary
open Finset

def source : Finset ℕ := {10201,10403,10609,10807,11009,11021,11227,11413,11449,11639,11663,11881,12091,12317,12769,13837,14039,14111,14317,14659,14873,14933,15049,15151,15251,15347,15481,15553,15707,15857,15943,16157,16171,16241,16459,16463,16789,16799,16837,17063,17113,17441,18419}
def support : Finset ℕ := {101,103,107,109,113,137,139,149,151,157,163}
private def small : Finset ℕ := {101,103,107,109,113}
def centre : ℕ := 303423511629848304608484329899279287811912723585117959661
def window : Finset ℕ := Icc (centre-9209) (centre+9209)
private def bonus (b : ℕ) : ℕ := if b=centre then 10 else if b-centre ∈ small then 1 else 0
private def mass (b : ℕ) : ℕ := ∑ p ∈ support, b.factorization p

theorem input_size : source.card=43 ∧ source.max' (by decide) = 18419 := by decide +kernel

theorem is_semiprime : ∀ a ∈ source, ∃ p ∈ support, ∃ q ∈ support, Nat.Prime p ∧ Nat.Prime q ∧ a=p*q := by
  decide +revert +kernel

private theorem support_prime : ∀ p ∈ support, Nat.Prime p := by decide +kernel
private theorem positive_sources : ∀ a ∈ source, 0 < a := by decide +kernel
private theorem positive_window {b : ℕ} (h : b ∈ window) : 0<b := by
  have := (Finset.mem_Icc.mp h).1
  have hbase : 0<centre-9209 := by decide +kernel
  omega

private abbrev lo := centre-9209
private abbrev hi := centre+9209

private def phase (p : ℕ) : Prop :=
  p∣centre ∧ ¬p^2∣centre ∧
    (if p ∈ small then
      p^2∣centre+p ∧ ¬p^3∣centre+p ∧ hi < centre+p+p^2 ∧ centre+p < lo+p^2
     else p^2*(lo/p^2)<lo ∧ hi<p^2*(lo/p^2+1))

private instance (p : ℕ) : Decidable (phase p) := by unfold phase; infer_instance
private theorem phases : ∀ p ∈ support, phase p := by decide +kernel
private theorem mixed : ∀ p ∈ support, ∀ q ∈ support, p ≠ q →
    Nat.Coprime p q ∧ hi < centre+p*q ∧ centre < lo+p*q := by decide +kernel

private theorem lonely {d x y : ℕ} (hd : 0<d) (hx : d∣x) (hy : d∣y)
    (h₁ : x<y+d) (h₂ : y<x+d) : x=y := by
  obtain ⟨j,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  rw [←Nat.mul_succ] at h₁ h₂
  have a := (Nat.mul_lt_mul_left hd).mp h₁
  have b := (Nat.mul_lt_mul_left hd).mp h₂
  have : j=k := by omega
  rw [this]

private theorem gap {d k x : ℕ} (hd : 0<d) (h₁ : d*k<x) (h₂ : x<d*(k+1)) : ¬d∣x := by
  rintro ⟨j,rfl⟩
  have a := (Nat.mul_lt_mul_left hd).mp h₁
  have b := (Nat.mul_lt_mul_left hd).mp h₂
  omega

private theorem upper_at {b : ℕ} (hb : b ∈ window) : mass b ≤ 1+bonus b := by
  obtain ⟨low,high⟩ := Finset.mem_Icc.mp hb
  have bnz := (positive_window hb).ne'
  have card : support.card=11 := by decide +kernel
  by_cases eq : b=centre
  · subst b
    have hc (p) (hp : p∈support) : centre.factorization p ≤ 1 := by
      have hh := (phases p hp).2.1
      have h := mt ((support_prime p hp).pow_dvd_iff_le_factorization bnz).mpr hh
      omega
    have bound := Finset.sum_le_sum hc
    simpa [mass,bonus,card] using bound
  by_cases ex : ∃ p ∈ support, p ∣ b
  · obtain ⟨p,hp,pb⟩ := ex
    have pp := support_prime p hp
    have phasep := (phases p hp).2.2
    have unique (q) (hq : q∈support) (ne : q≠p) : b.factorization q=0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro qb
      obtain ⟨cp,top,bottom⟩ := mixed p hp q hq ne.symm
      apply eq
      apply lonely (Nat.mul_pos pp.pos (support_prime q hq).pos)
        (cp.mul_dvd_of_dvd_of_dvd pb qb) (cp.mul_dvd_of_dvd_of_dvd (phases p hp).1 (phases q hq).1)
      · exact lt_of_le_of_lt high top
      · exact lt_of_lt_of_le bottom (Nat.add_le_add_right low _)
    rw [mass,Finset.sum_eq_single p (fun q hq hqp => unique q hq hqp) (by simp [hp])]
    by_cases sq : p^2∣b
    · by_cases sm : p∈small
      · rw [if_pos sm] at phasep
        obtain ⟨good,nocube,top,bottom⟩ := phasep
        have be := lonely (pow_pos pp.pos 2) sq good (lt_of_le_of_lt high top)
          (lt_of_lt_of_le bottom (Nat.add_le_add_right low _))
        have hpow : ¬p^3∣b := be ▸ nocube
        have h := mt (pp.pow_dvd_iff_le_factorization bnz).mpr hpow
        have off : b-centre∈small := by simpa [be] using sm
        simp [bonus,eq,off]; omega
      · rw [if_neg sm] at phasep
        exact False.elim (gap (pow_pos pp.pos 2) (lt_of_lt_of_le phasep.1 low) (lt_of_le_of_lt high phasep.2) sq)
    · have h := mt (pp.pow_dvd_iff_le_factorization bnz).mpr sq
      omega
  · have zeroes (p) (hp : p∈support) : b.factorization p=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => ex ⟨p,hp,h⟩)
    rw [mass,Finset.sum_eq_zero zeroes]
    omega

private theorem mass_prod {A : Finset ℕ} (pos : ∀ a ∈ A, 0<a) :
    mass (∏ a ∈ A,a) = ∑ a ∈ A, mass a := by
  simp only [mass,Nat.factorization_prod_apply (fun a ha => (pos a ha).ne')]
  exact Finset.sum_comm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem source_total : (∑ a ∈ source, mass a)=86 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bonus_total : (∑ b ∈ window, bonus b)=15 := by decide +kernel

/-- At least 71 elements of the displayed interval are necessary to cover its 43 semiprimes. -/
theorem at_least_71 {B : Finset ℕ} (hb : B ⊆ window) (hdiv : (∏ a ∈ source,a) ∣ ∏ b ∈ B,b) :
    71 ≤ B.card := by
  have hposB (b) (h : b ∈ B) := positive_window (hb h)
  have hA : (∏ a ∈ source,a) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a ha => (positive_sources a ha).ne')
  have hB : (∏ b ∈ B,b) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun b h => (hposB b h).ne')
  have mono : mass (∏ a ∈ source,a) ≤ mass (∏ b ∈ B,b) :=
    Finset.sum_le_sum (fun p _ => (Nat.factorization_le_iff_dvd hA hB).mpr hdiv p)
  rw [mass_prod positive_sources,mass_prod hposB,source_total] at mono
  have up := Finset.sum_le_sum (fun b (h : b ∈ B) => upper_at (hb h))
  have bonusBound : (∑ b ∈ B, bonus b) ≤ 15 := by
    rw [←bonus_total]
    exact Finset.sum_le_sum_of_subset_of_nonneg hb (by intros; omega)
  simp [Finset.sum_add_distrib] at up
  omega

end OMA.SemiprimeBoundary
#print axioms OMA.SemiprimeBoundary.at_least_71
