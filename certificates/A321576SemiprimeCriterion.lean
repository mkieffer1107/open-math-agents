import Mathlib

/-!
# A prime-factor criterion for OEIS A321576

The semiprime-divisor approach appears in @gblacher2's reduction
https://github.com/lefttosolve2/open-math-agents/pull/112137.
The divisor-lifting observation also appears in @Value-DD's accepted reduction.
The multiplicative-order argument below proves that the two shorter Mersenne
numbers suffice in both directions. The case of equal exponents is related
to https://mathoverflow.net/questions/111422.

Formal proof by @mkieffer1107.
-/

namespace A321576

private lemma dvd_mersenne_iff {r k : ℕ} :
    r ∣ 2 ^ k - 1 ↔ (2 : ZMod r) ^ k = 1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_two_pow : 1 ≤ 2 ^ k),
    ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact eq_comm

private lemma all_divisors_modEq {N n : ℕ} (hN : N ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ∣ N → r ≡ 1 [MOD n]) :
    ∀ d : ℕ, d ∣ N → d ≡ 1 [MOD n] := by
  apply Nat.recOnMul
  · simp [hN]
  · intro _
    rfl
  · exact h
  · intro a b ha hb hd
    simpa only [one_mul] using
      (ha (dvd_trans (dvd_mul_right a b) hd)).mul (hb (dvd_trans (dvd_mul_left b a) hd))

/-- At a semiprime exponent, checking only the prime divisors of the two
smaller Mersenne numbers characterizes all divisors of the large one.
The two primes need not be distinct. -/
theorem semiprime_criterion {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (∀ d : ℕ, d ∣ 2 ^ (p * q) - 1 → d ≡ 1 [MOD p * q]) ↔
    (∀ r : ℕ, r.Prime → (r ∣ 2 ^ p - 1 ∨ r ∣ 2 ^ q - 1) → r ≡ 1 [MOD p * q]) := by
  constructor
  · intro h r _ hr
    apply h
    rcases hr with h | h
    · exact h.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p q))
    · exact h.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left q p))
  · intro h
    have hpq : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    have hpos : 1 < 2 ^ (p * q) := one_lt_pow₀ (by decide) (by omega)
    apply all_divisors_modEq (by omega)
    intro r hr hd
    let : Fact r.Prime := ⟨hr⟩
    let t := orderOf (2 : ZMod r)
    have hpow := dvd_mersenne_iff.mp hd
    have ht : t ∣ p * q := orderOf_dvd_of_pow_eq_one hpow
    obtain ⟨a, b, ha, hb, ht'⟩ := dvd_mul.mp ht
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl
    · apply h r hr
      right
      apply dvd_mersenne_iff.mpr
      apply orderOf_dvd_iff_pow_eq_one.mp
      change t ∣ q
      simpa only [ht', one_mul] using hb
    · rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
      · apply h r hr
        left
        apply dvd_mersenne_iff.mpr
        apply orderOf_dvd_iff_pow_eq_one.mp
        change t ∣ _
        simp [ht']
      · have hx : (2 : ZMod r) ≠ 0 := by
          intro hz
          simp [hz, Nat.ne_of_gt hpq] at hpow
        have hdvd := ZMod.orderOf_dvd_card_sub_one hx
        change t ∣ r - 1 at hdvd
        rw [ht'] at hdvd
        exact ((Nat.modEq_iff_dvd' hr.one_le).mpr hdvd).symm

/-- The full A321576 conjecture is equivalent to a test on two smaller
Mersenne numbers, allowing repeated prime exponents. -/
theorem full_criterion :
    (∀ n : ℕ, 1 < n → ¬ n.Prime →
      ∃ d : ℕ, d ∣ 2 ^ n - 1 ∧ ¬ (d ≡ 1 [MOD n])) ↔
    ∀ p q : ℕ, p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧
      (r ∣ 2 ^ p - 1 ∨ r ∣ 2 ^ q - 1) ∧ ¬ (r ≡ 1 [MOD p * q]) := by
  constructor
  · intro h p q hp hq
    obtain ⟨d, hd, hn⟩ := h (p * q) (one_lt_mul_of_lt_of_le hp.one_lt hq.one_le)
      (Nat.not_prime_mul hp.ne_one hq.ne_one)
    by_contra! he
    apply hn
    apply (semiprime_criterion hp hq).2 ?_ d hd
    intro r hr hrm
    exact he r hr hrm
  · intro h n hn hnp
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hnp (by simpa [hk] using hp)
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
    have hpq : p * q ∣ n := by
      rw [hk]
      exact mul_dvd_mul_left p hqk
    obtain ⟨r, hr, hsmall, hbad⟩ := h p q hp hq
    have hd : r ∣ 2 ^ (p * q) - 1 := by
      rcases hsmall with hs | hs
      · exact hs.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p q))
      · exact hs.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left q p))
    exact ⟨r, hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hpq), fun hm => hbad (hm.of_dvd hpq)⟩

end A321576

#print axioms A321576.semiprime_criterion

#print axioms A321576.full_criterion
