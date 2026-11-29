
namespace OMA.R_oeis_a373348_R1

private lemma binomial_lt_three (q : ℕ) (hq : 0 < q) : (q+1)^q < 3*q^q := by
  have hpos : (0:ℝ) < q := by exact_mod_cast hq
  have h := Real.add_one_le_exp (1/(q:ℝ))
  have hrat : ((q:ℝ)+1)/q ≤ Real.exp (1/q) := by
    convert h using 1
    field_simp
    ring
  have hin : 0 ≤ ((q:ℝ)+1)/q := by positivity
  have hpow := pow_le_pow_left₀ hin hrat q
  rw [← Real.exp_nat_mul, show (q:ℝ)*(1/q)=1 by field_simp] at hpow
  rw [div_pow] at hpow
  have hthree : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have result := (div_lt_iff₀ (pow_pos hpos q)).mp (hpow.trans_lt hthree)
  exact_mod_cast result

private lemma jump_upper {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hB : q ≤ 10^p) :
    witness p (q+1) < (witness p q * 10^p)*3 := by
  have h := Nat.mul_lt_mul_of_pos_left (binomial_lt_three q hq)
    (pow_pos hp (p-1))
  have he : q^(q-1)*q=q^q := by rw [← pow_succ, Nat.sub_add_cancel hq]
  calc
    witness p (q+1) = p^(p-1)*(q+1)^q := by simp [witness]
    _ < p^(p-1)*(3*q^q) := h
    _ = (witness p q * q)*3 := by unfold witness; rw [←he]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB)

private def digitLower (p q : ℕ) := 10^(p*q-1)

private lemma digitLower_succ {p q : ℕ} (hp : 0<p) (hq : 0<q) :
    digitLower p (q+1) = digitLower p q * 10^p := by
  unfold digitLower
  rw [←pow_add, Nat.mul_succ]
  congr 1
  have := Nat.mul_pos hp hq
  omega

private lemma fullDigits {p q : ℕ} (hp : 0<p) (hq : 0<q) :
    digitLower p q * 10 = 10^(p*q) := by
  unfold digitLower
  rw [←pow_succ,Nat.sub_add_cancel (Nat.mul_pos hp hq)]

/-- For every integer base at least thirteen, two consecutive larger integers
satisfy the decimal window. Their primality is a separate question. -/
private theorem first_consecutive_windows {p : ℕ} (hp : 13 ≤ p) :
    ∃ q, p < q ∧ Window p q ∧ Window p (q+1) ∧ (∀ j, p<j → Window p j → q ≤ j) := by
  classical
  have hp0 : 0 < p := by omega
  let B := 10^p
  have hB : 0 < B := pow_pos (by decide) _
  have hpB : p < B := (Nat.lt_two_pow_self (n:=p)).trans_le (Nat.pow_le_pow_left (by decide : 2≤10) p)
  have wB : 10^(p*B) ≤ witness p B := by
    change 10^(p*B) ≤ p^(p-1)*B^(B-1)
    calc
      _ = B^B := by rw [pow_mul]
      _ = B*B^(B-1) := by rw [mul_comm,←pow_succ,Nat.sub_add_cancel hB]
      _ ≤ _ := Nat.mul_le_mul_right _ (coefficient_large hp)
  let P := fun q => p < q ∧ digitLower p q ≤ witness p q
  have pb : P B := ⟨hpB,(Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans wB⟩
  have ex : ∃ q, P q := ⟨B,pb⟩
  let s := Nat.find ex
  have hs : P s := Nat.find_spec ex
  have hsB : s ≤ B := Nat.find_min' ex pb
  obtain ⟨hps,hslo⟩ := hs
  have hmiss : witness p (p+1) < digitLower p (p+1) := small_q (by omega) (by omega)
    (by nlinarith [Nat.mul_le_mul_left p hp])
  have hne : s ≠ p+1 := fun h => hmiss.not_ge (h ▸ hslo)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  have hpt : p < t := by omega
  have htlo : witness p t < digitLower p t := by
    by_contra! hh
    exact (Nat.find_min ex (show t < s by omega)) ⟨hpt,hh⟩
  have htop : witness p s < digitLower p s * 3 := by
    rw [ht, digitLower_succ hp0 (by omega)]
    exact (jump_upper hp0 (by omega) (show t ≤ 10^p by change t ≤ B; omega)).trans_le
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htlo.le))
  have hws : Window p s := ⟨hslo,htop.trans_le
      ((Nat.mul_le_mul_left (digitLower p s) (by decide : 3≤10)).trans_eq (fullDigits hp0 (by omega)))⟩
  have loc := window_location hp hps hws
  have mar := margin (p:=p) (by omega)
  have near : 10^p ≤ 2*s := by omega
  have hnext : digitLower p (s+1) ≤ witness p (s+1) := by
    rw [digitLower_succ hp0 (by omega)]
    exact (Nat.mul_le_mul_right _ hslo).trans (grow (by omega) near)
  have hnextUpper := jump_upper hp0 (show 0<s by omega) hsB
  refine ⟨s,hps,hws,⟨hnext,?_⟩,fun j hj hw => Nat.find_min' ex (show P j from ⟨hj,hw.1⟩)⟩
  calc
    witness p (s+1) < (witness p s * 10^p)*3 := hnextUpper
    _ ≤ ((digitLower p s * 3)*10^p)*3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htop.le)
    _ = digitLower p (s+1)*9 := by rw [digitLower_succ hp0 (by omega)]; ring
    _ < digitLower p (s+1)*10 := Nat.mul_lt_mul_of_pos_left (by decide) (pow_pos (by decide : 0<10) _)
    _ = 10^(p*(s+1)) := fullDigits hp0 (by omega)

/-- The window has exactly two or three members, all consecutive, for every
integer base p at least thirteen. The statement ranges over all larger q,
independently of whether p or q is prime. -/
theorem exact_digit_window {p : ℕ} (hp : 13 ≤ p) :
    ∃ s, p<s ∧ ∃ t ∈ ({1,2} : Finset ℕ), ∀ q, p<q →
      (Window p q ↔ q ∈ Finset.Icc s (s+t)) := by
  obtain ⟨s,hps,hs,hs1,first⟩ := first_consecutive_windows hp
  refine ⟨s,hps,?_⟩
  by_cases h2 : Window p (s+2)
  · refine ⟨2,by simp,fun q hq => ⟨fun w => Finset.mem_Icc.mpr
        ⟨first _ hq w,at_most_three hp hps hs w⟩,?_⟩⟩
    intro h
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
    rcases (show q=s ∨ q=s+1 ∨ q=s+2 by omega) with rfl | rfl | rfl
    · exact hs
    · exact hs1
    · exact h2
  · refine ⟨1,by simp,fun q hq => ⟨?_,?_⟩⟩
    · intro w
      have bound := at_most_three hp hps hs w
      have hn : q ≠ s+2 := fun eq => h2 (eq ▸ w)
      exact Finset.mem_Icc.mpr ⟨first _ hq w,by omega⟩
    · intro h
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
      rcases (show q=s ∨ q=s+1 by omega) with rfl | rfl
      · exact hs
      · exact hs1

#print axioms exact_digit_window
end OMA.R_oeis_a373348_R1
