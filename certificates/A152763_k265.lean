import Mathlib

/-! A152763 at k = 265. The OEIS entry reports computation through k = 263.
The multiplier is prime. The functions below verify Lucas certificates for that
prime and for the prime factors of its predecessor. The verifier is adapted
from the Left to Solve FermatSuccessors verifier in OMA.Window424. The
Catalan recurrence and valuation induction adapt the project proof of A120069.
The exact ratio uses coprimality of the odd cofactor and the prime multiplier. -/

namespace Catalan265

/-- The number of positive divisors of the nth Catalan number (OEIS A152763). -/
def divisorCount (n : ℕ) : ℕ := (catalan n).divisors.card

lemma catalan_ratio (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n + 1), ← succ_mul_catalan_eq_centralBinom n] at h
  apply (mul_left_cancel₀ (a := n + 1) (by positivity))
  nlinarith only [h]

lemma catalan_ne_zero (n : ℕ) : catalan n ≠ 0 := by
  have h := succ_mul_catalan_eq_centralBinom n
  have hp := Nat.centralBinom_pos n
  intro hz
  simp [hz] at h
  omega

lemma catalan_valuation (n : ℕ) :
    padicValNat 2 (catalan n) + padicValNat 2 (n + 1).factorial = n := by
  induction n with
  | zero => simp [catalan_zero]
  | succ n ih =>
    have hr := congrArg (padicValNat 2) (catalan_ratio n)
    have hodd : ¬ 2 ∣ 2 * n + 1 := by omega
    rw [padicValNat.mul (by omega) (catalan_ne_zero _),
      padicValNat.mul (by positivity) (catalan_ne_zero _),
      padicValNat.mul (by decide) (by omega),
      padicValNat.eq_zero_of_not_dvd hodd, padicValNat.self (by decide)] at hr
    rw [Nat.factorial_succ (n + 1), padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    change padicValNat 2 (catalan (n + 1)) +
      (padicValNat 2 (n + 2) + padicValNat 2 (n + 1).factorial) = n + 1
    omega

lemma catalan_odd_at_mersenne (k : ℕ) : Odd (catalan (2^k-1)) := by
  have h := catalan_valuation (2^k-1)
  have H := sub_one_mul_padicValNat_factorial (p := 2) (2^k)
  have eig := Nat.digits_base_pow_mul (k := k) (by decide : 1 < 2) (by decide : 0 < 1)
  simp only [mul_one] at eig
  rw [eig] at H
  simp at H
  have p : 0 < 2^k := by positivity
  rw [Nat.sub_add_cancel (by omega)] at h
  have z : padicValNat 2 (catalan (2^k-1)) = 0 := by omega
  have nd := (padicValNat.eq_zero_iff.mp z).resolve_left (by decide)
  have := catalan_ne_zero (2^k-1)
  rw [Nat.odd_iff]
  omega

lemma normalized (k : ℕ) (hk : 3 ≤ k) :
    ∃ D : ℕ, Odd D ∧ catalan (2^k-2) = 2^(k-1)*D ∧
      catalan (2^k-1) = (2^(k+1)-3)*D := by
  have pk : 2 ≤ 2^k := le_trans (by decide : 2 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hk)
  have pk' : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
  have hr := catalan_ratio (2^k-2)
  rw [show 2^k-2+2 = 2^k by omega, show 2^k-2+1 = 2^k-1 by omega,
      show 2*(2^k-2)+1 = 2^(k+1)-3 by rw [pow_succ]; omega] at hr
  have e : 2^(k-1) * catalan (2^k-1) = (2^(k+1)-3) * catalan (2^k-2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = 2^k * catalan (2^k-1) := by rw [← mul_assoc, ← pk']
      _ = _ := hr.trans (by ring)
  have co : Nat.Coprime (2^(k-1)) (2^(k+1)-3) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left, Nat.odd_iff, pow_succ]
    omega
  have hd := co.dvd_of_dvd_mul_left (e ▸ dvd_mul_right _ _)
  obtain ⟨D, hD⟩ := hd
  have two : 0 < 2^(k-1) := by positivity
  have eD : catalan (2^k-1) = (2^(k+1)-3)*D := by
    apply Nat.eq_of_mul_eq_mul_left two
    rw [e, hD]
    ring
  obtain ⟨_, od⟩ := catalan_odd_at_mersenne k
  refine ⟨D, ?_, hD, eD⟩
  rw [eD] at od
  exact ((Nat.odd_mul.mp ⟨_, od⟩).2)

set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem prime_20857 : Nat.Prime 20857 := by
  apply prime_of_cert 20857 10 [2, 2, 2, 3, 11, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem prime_312709 : Nat.Prime 312709 := by
  apply prime_of_cert 312709 7 [2, 2, 3, 11, 23, 103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem prime_599479 : Nat.Prime 599479 := by
  apply prime_of_cert 599479 6 [2, 3, 11, 31, 293] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem prime_4327489 : Nat.Prime 4327489 := by
  apply prime_of_cert 4327489 7 [2, 2, 2, 2, 2, 2, 3, 3, 11, 683] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem prime_45697 : Nat.Prime 45697 := by
  apply prime_of_cert 45697 10 [2, 2, 2, 2, 2, 2, 2, 3, 7, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem prime_1761345169 : Nat.Prime 1761345169 := by
  apply prime_of_cert 1761345169 14 [2, 2, 2, 2, 3, 11, 73, 45697] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_45697

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem prime_2931542417 : Nat.Prime 2931542417 := by
  apply prime_of_cert 2931542417 3 [2, 2, 2, 2, 11, 1913, 8707] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem prime_98618273953 : Nat.Prime 98618273953 := by
  apply prime_of_cert 98618273953 5 [2, 2, 2, 2, 2, 3, 11, 151, 317, 1951] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
private theorem prime_118571099379011784113736688648896417641748464297615937576404566024103044751294461 : Nat.Prime 118571099379011784113736688648896417641748464297615937576404566024103044751294461 := by
  apply prime_of_cert 118571099379011784113736688648896417641748464297615937576404566024103044751294461 2 [2, 2, 3, 3, 5, 7, 13, 17, 23, 67, 89, 241, 353, 397, 683, 2113, 7393, 20857, 312709, 599479, 4327489, 1761345169, 2931542417, 98618273953] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_20857
  · exact prime_312709
  · exact prime_599479
  · exact prime_4327489
  · exact prime_1761345169
  · exact prime_2931542417
  · exact prime_98618273953

theorem exact_prime_ratio (k : ℕ) (hk : 3 ≤ k) (hp : Nat.Prime (2^(k+1)-3)) :
    2 * divisorCount (2^k-2) = k * divisorCount (2^k-1) := by
  let m := 2^(k+1)-3
  let n := 2^k-2
  obtain ⟨d, ho, hd, hm⟩ := normalized k hk
  have hdb : d ∣ n.centralBinom := by
    rw [← succ_mul_catalan_eq_centralBinom]
    exact dvd_mul_of_dvd_right (hd ▸ dvd_mul_left _ _) _
  have hf : n.centralBinom ∣ (2*n).factorial := by
    rw [Nat.centralBinom]
    refine ⟨n.factorial * (2*n-n).factorial, ?_⟩
    rw [← Nat.mul_assoc]
    exact (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2*n)).symm
  have hpow : 8 ≤ 2^k := le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hk)
  have hcop : m.Coprime d := hp.coprime_iff_not_dvd.mpr fun e => by
    have := hp.dvd_factorial.mp (e.trans (hdb.trans hf))
    dsimp [m,n] at *
    rw [pow_succ] at this
    omega
  unfold divisorCount
  rw [hd, hm, ((Nat.coprime_two_left.mpr ho).pow_left (k-1)).card_divisors_mul,
    hcop.card_divisors_mul, hp.divisors,
    ← ArithmeticFunction.sigma_zero_apply (2^(k-1)),
    ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two, Nat.sub_add_cancel (by omega)]
  have hnot : 1 ≠ 2^(k+1)-3 := hp.ne_one.symm
  simp [hnot]
  ring

-- The divisor-count ratio at k=265 is exactly 265/2.
set_option exponentiation.threshold 300 in
theorem exact_comparison : 2 * divisorCount (2^265-2) = 265 * divisorCount (2^265-1) :=
  exact_prime_ratio 265 (by decide) prime_118571099379011784113736688648896417641748464297615937576404566024103044751294461

private theorem divisorCount_pos (n : ℕ) : 0 < divisorCount n :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (catalan_ne_zero n)⟩

private theorem ratio_implies_lt {x y : ℕ} (hx : 0 < x) (h : 2 * y = 265 * x) : x < y := by
  omega

theorem comparison : divisorCount (2^265-1) < divisorCount (2^265-2) :=
  ratio_implies_lt (divisorCount_pos _) exact_comparison

end Catalan265

#print axioms Catalan265.exact_comparison
#print axioms Catalan265.comparison
