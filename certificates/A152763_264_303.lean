import Mathlib

/-! Exact divisor-count ratios at exponents 264 through 303 for OEIS A152763.
The final theorem proves the strict inequality throughout the interval. Each multiplier
factorization and each primality witness is checked by the Lean kernel. The digit counts
come from Kummer’s theorem. The Catalan recurrence and valuation induction adapt the
Left to Solve A120069 proof. The Lucas verifier adapts its OMA.Window424 proof. The
comparison is Jianing Song’s June 2022 conjecture in OEIS A152763. -/

namespace CatalanWindow

/-- Number of positive divisors of the nth Catalan number. -/
def a (n : ℕ) : ℕ := (catalan n).divisors.card

end CatalanWindow

namespace CatalanWindow.Structure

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



open Finset

lemma cardinal_on (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : n.primeFactors ⊆ S) :
    n.divisors.card = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
      ArithmeticFunction.isMultiplicative_sigma hn, Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_subset_one_on_sdiff hS
  · intro p hp
    have h : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hp).2
    simp [h]
  · intro p hp
    rw [ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]

end CatalanWindow.Structure

namespace CatalanWindow.Carry
open Finset

/-- Kummer's carries under doubling are exactly the odd quotients. -/
lemma carry_iff_odd_quotient (n q : ℕ) (hq : 0 < q) :
    q ≤ n % q + n % q ↔ Odd ((2 * n) / q) := by
  rw [two_mul, Nat.add_div hq, Nat.odd_iff]
  split_ifs <;> omega

/-- Kummer's theorem, written using the parities of the successive quotients of 2n. -/
theorem central_exponent (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p (2*n) < b) :
    n.centralBinom.factorization p =
      ((Ico 1 b).filter fun j => Odd ((2*n)/p^j)).card := by
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (by simpa [two_mul] using hb)]
  congr 1
  ext j
  simp only [Finset.mem_filter, ← two_mul]
  exact and_congr_right fun _ => by simpa only [two_mul] using carry_iff_odd_quotient n (p^j) (pow_pos hp.pos j)

/-- At the odd primes in 2^(k+1)-3, neither Catalan denominator contributes. -/
theorem odd_part_exponent (k p d : ℕ) (hk : 3 ≤ k) (hp : p.Prime)
    (hpm : p ∣ 2^(k+1)-3) (hd : catalan (2^k-2) = 2^(k-1)*d) :
    d.factorization p = ((2^k-2).centralBinom).factorization p := by
  let n := 2^k-2
  let m := 2^(k+1)-3
  have base : 8 ≤ 2^k := le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hk)
  have hm : m=2*n+1 := by dsimp [m,n]; rw [pow_succ]; omega
  have oddm : Odd m := ⟨n,hm⟩
  have pne : p ≠ 2 := by
    intro eq
    subst p
    change 2 ∣ m at hpm
    rw [hm] at hpm
    omega
  have hpn : ¬ p ∣ n+1 := by
    intro h
    have := dvd_mul_of_dvd_right h 2
    have hp1 : p ∣ 1 := by
      have hg : p ∣ 2*(n+1)-m := Nat.dvd_sub this hpm
      rwa [show 2*(n+1)-m=1 by omega] at hg
    exact hp.not_dvd_one hp1
  have hn := CatalanWindow.Structure.catalan_ne_zero n
  have hdn : d ≠ 0 := by rintro rfl; simp at hd; exact hn hd
  have h2 : ¬ p ∣ 2^(k-1) := fun e => pne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow e))
  have hcb := succ_mul_catalan_eq_centralBinom n
  change catalan n = _ at hd
  change _ = n.centralBinom.factorization p
  rw [← hcb, Nat.factorization_mul (by omega) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpn, zero_add, hd, Nat.factorization_mul (by positivity) hdn,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2, zero_add]

/-- The exact divisor-count ratio cancels primes outside the multiplier. -/
theorem count_product (m d : ℕ) (hm : m ≠ 0) (hd : d ≠ 0) :
    (m*d).divisors.card * (∏ p ∈ m.primeFactors, (d.factorization p + 1)) =
      d.divisors.card * ∏ p ∈ m.primeFactors, (m.factorization p + d.factorization p + 1) := by
  let S := m.primeFactors ∪ d.primeFactors
  have hs : m.primeFactors ⊆ S := Finset.subset_union_left
  have hs' : d.primeFactors ⊆ S := Finset.subset_union_right
  rw [CatalanWindow.Structure.cardinal_on (m*d) (mul_ne_zero hm hd) S (by simp [S, Nat.primeFactors_mul hm hd]),
    CatalanWindow.Structure.cardinal_on d hd S hs', Nat.factorization_mul hm hd]
  simp only [Finsupp.add_apply]
  rw [← Finset.prod_sdiff hs, ← Finset.prod_sdiff hs]
  have e : (∏ p ∈ S \ m.primeFactors, (m.factorization p + d.factorization p + 1)) =
      ∏ p ∈ S \ m.primeFactors, (d.factorization p + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have z : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hp).2
    simp [z]
  rw [e]; ring

/-- The sum grows at most logarithmically in the multiplier. -/
def carries (m p : ℕ) : ℕ :=
  ((Icc 1 (Nat.log p (m-1))).filter fun j => Odd ((m-1)/p^j)).card

lemma carries_eq (k p d : ℕ) (hk : 3 ≤ k) (hp : p ∈ (2^(k+1)-3).primeFactors)
    (hd : catalan (2^k-2) = 2^(k-1)*d) :
    d.factorization p = carries (2^(k+1)-3) p := by
  obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
  have base : 8 ≤ 2^k := le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hk)
  have h : 2*(2^k-2) = (2^(k+1)-3)-1 := by rw [pow_succ]; omega
  rw [odd_part_exponent _ _ _ hk prime dvd hd, central_exponent _ _ _ prime (Nat.lt_succ_self _), h]
  unfold carries
  congr 1

open CatalanWindow

/-- Cross-multiplied exact ratio using the primes of 2^(k+1)-3 and small integer quotients only. -/
theorem exact_ratio (k : ℕ) (hk : 3 ≤ k) :
    let m := 2^(k+1)-3
    a (2^k-1) * (k * ∏ p ∈ m.primeFactors, (carries m p + 1)) =
      a (2^k-2) * ∏ p ∈ m.primeFactors, (m.factorization p + carries m p + 1) := by
  intro m
  obtain ⟨d, ho, hd, hm⟩ := CatalanWindow.Structure.normalized k hk
  have hp : 2^4 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : m ≠ 0 := by unfold m; omega
  have dn : d ≠ 0 := by rintro rfl; simp at ho
  have prod1 : (∏ p ∈ m.primeFactors, (carries m p + 1)) =
      ∏ p ∈ m.primeFactors, (d.factorization p + 1) := by
    exact Finset.prod_congr rfl fun p hp => by rw [carries_eq _ _ _ hk hp hd]
  have prod2 : (∏ p ∈ m.primeFactors, (m.factorization p + carries m p + 1)) =
      ∏ p ∈ m.primeFactors, (m.factorization p + d.factorization p + 1) := by
    exact Finset.prod_congr rfl fun p hp => by rw [carries_eq _ _ _ hk hp hd]
  unfold a
  rw [prod1, prod2, hd, hm, ((Nat.coprime_two_left.mpr ho).pow_left (k-1)).card_divisors_mul,
    ← ArithmeticFunction.sigma_zero_apply (2^(k-1)),
    ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two, Nat.sub_add_cancel (by omega)]
  have h := count_product m d hn dn
  change (m*d).divisors.card * _ = _
  linear_combination k * h

end CatalanWindow.Carry

namespace CatalanWindow.Verifier
open Finset CatalanWindow

abbrev Factors := List (ℕ × ℕ)

def value (f : Factors) : ℕ := (f.map fun z => z.1^z.2).prod
def support (f : Factors) : Finset ℕ := (f.map Prod.fst).toFinset
def exponent (f : Factors) (p : ℕ) : ℕ := (f.lookup p).getD 0

lemma mem_support_of_dvd (f : Factors) (h : ∀ z ∈ f, Nat.Prime z.1) (p : ℕ)
    (hp : p.Prime) (hd : p ∣ value f) : p ∈ support f := by
  induction f with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons z f ih =>
    change p ∣ z.1^z.2 * value f at hd
    rcases hp.dvd_mul.mp hd with hz | hf
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (h z (by simp))).mp (hp.dvd_of_dvd_pow hz)
      simp [support, eq]
    · have := ih (fun a ha => h a (by simp [ha])) hf
      simpa [support] using Or.inr (a := p=z.1) this

def valuationTests (m : ℕ) (f : Factors) : Bool := f.all fun z =>
  decide (0 < exponent f z.1) && decide (z.1^(exponent f z.1) ∣ m) &&
    decide (¬z.1^(exponent f z.1+1) ∣ m)

def gainNumerator (m : ℕ) (f : Factors) : ℕ :=
  ∏ p ∈ support f, (exponent f p + CatalanWindow.Carry.carries m p + 1)

def gainDenominator (m : ℕ) (f : Factors) : ℕ :=
  ∏ p ∈ support f, (CatalanWindow.Carry.carries m p + 1)

/-- Evaluate the comparison from certified prime factors and computed Kummer carries. -/
theorem ratio_factors (k : ℕ) (f : Factors) (h : ∀ z ∈ f, Nat.Prime z.1)
    (ch : decide (3≤k) && (2^(k+1)-3 == value f) && valuationTests (2^(k+1)-3) f) :
    let m := 2^(k+1)-3
    a (2^k-1)*(k*gainDenominator m f) = a (2^k-2)*gainNumerator m f := by
  intro m
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ch
  obtain ⟨⟨hk,hval⟩,hv⟩ := ch
  simp only [valuationTests, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hpos : 0 < m := by
    have hp : 2^4 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [m]; omega
  have items (p : ℕ) (hp : p ∈ support f) : p.Prime ∧ 0 < exponent f p ∧
      p^(exponent f p) ∣ m ∧ ¬p^(exponent f p+1) ∣ m := by
    obtain ⟨z,hz,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    subst p
    have test := hv z hz
    exact ⟨h z hz, test.1.1, test.1.2, test.2⟩
  have hs : m.primeFactors = support f := by
    ext p
    constructor
    · intro hp
      have dvd := Nat.dvd_of_mem_primeFactors hp
      exact mem_support_of_dvd f h p (Nat.prime_of_mem_primeFactors hp) (hval ▸ dvd)
    · intro hp
      obtain ⟨prime,pos,dvd,_⟩ := items p hp
      have hd : p ∣ p^(exponent f p) := dvd_pow_self _ pos.ne'
      exact Nat.mem_primeFactors.mpr ⟨prime,hd.trans dvd,hpos.ne'⟩
  have ev (p : ℕ) (hp : p ∈ support f) : m.factorization p = exponent f p := by
    obtain ⟨prime,_,dvd,ndvd⟩ := items p hp
    have rule (n : ℕ) : p^n ∣ m ↔ n ≤ m.factorization p :=
      prime.pow_dvd_iff_le_factorization hpos.ne'
    have lo := (rule _).mp dvd
    have hi : ¬exponent f p+1 ≤ m.factorization p := fun h => ndvd ((rule _).mpr h)
    omega
  have ratio := CatalanWindow.Carry.exact_ratio k hk
  change a (2^k-1)*(k*∏ p ∈ m.primeFactors, (CatalanWindow.Carry.carries m p+1)) =
    a (2^k-2)*∏ p ∈ m.primeFactors, (m.factorization p + CatalanWindow.Carry.carries m p+1) at ratio
  rw [hs] at ratio
  unfold gainDenominator gainNumerator
  rw [ratio]
  congr 1
  exact Finset.prod_congr rfl fun p hp => by rw [ev p hp]

theorem reduced_ratio (k n d c : ℕ) (f : Factors) (h : ∀ z ∈ f, Nat.Prime z.1)
    (ch : decide (3≤k) && (2^(k+1)-3 == value f) && valuationTests (2^(k+1)-3) f)
    (values : decide (0<c) && (k*gainDenominator (2^(k+1)-3) f == c*n) &&
      (gainNumerator (2^(k+1)-3) f == c*d)) :
    d*a (2^k-2) = n*a (2^k-1) := by
  have eq := ratio_factors k f h ch
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at values
  dsimp only at eq
  rw [values.1.2, values.2] at eq
  apply Nat.eq_of_mul_eq_mul_left values.1.1
  calc
    c*(d*a (2^k-2)) = a (2^k-2)*(c*d) := by ring
    _ = a (2^k-1)*(c*n) := eq.symm
    _ = c*(n*a (2^k-1)) := by ring

theorem comparison_of_ratio (k n d : ℕ) (hd : d<n)
    (e : d*a (2^k-2) = n*a (2^k-1)) : a (2^k-1) < a (2^k-2) := by
  have pos : 0 < a (2^k-1) := Finset.card_pos.mpr ⟨1,
    Nat.one_mem_divisors.mpr (CatalanWindow.Structure.catalan_ne_zero _)⟩
  by_contra! h
  have hle := Nat.mul_le_mul_left d h
  have hlt := Nat.mul_lt_mul_of_pos_right hd pos
  omega

end CatalanWindow.Verifier


namespace CatalanWindow.Lucas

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

end CatalanWindow.Lucas

namespace CatalanWindow.Certificates

set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

private theorem prime_1013 : Nat.Prime 1013 := by
  apply CatalanWindow.Lucas.prime_of_cert 1013 3 [2, 2, 11, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1019 : Nat.Prime 1019 := by
  apply CatalanWindow.Lucas.prime_of_cert 1019 2 [2, 509] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1021 : Nat.Prime 1021 := by
  apply CatalanWindow.Lucas.prime_of_cert 1021 10 [2, 2, 3, 5, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1031 : Nat.Prime 1031 := by
  apply CatalanWindow.Lucas.prime_of_cert 1031 14 [2, 5, 103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1033 : Nat.Prime 1033 := by
  apply CatalanWindow.Lucas.prime_of_cert 1033 5 [2, 2, 2, 3, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1039 : Nat.Prime 1039 := by
  apply CatalanWindow.Lucas.prime_of_cert 1039 3 [2, 3, 173] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1049 : Nat.Prime 1049 := by
  apply CatalanWindow.Lucas.prime_of_cert 1049 3 [2, 2, 2, 131] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1051 : Nat.Prime 1051 := by
  apply CatalanWindow.Lucas.prime_of_cert 1051 7 [2, 3, 5, 5, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1063 : Nat.Prime 1063 := by
  apply CatalanWindow.Lucas.prime_of_cert 1063 3 [2, 3, 3, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1069 : Nat.Prime 1069 := by
  apply CatalanWindow.Lucas.prime_of_cert 1069 6 [2, 2, 3, 89] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1091 : Nat.Prime 1091 := by
  apply CatalanWindow.Lucas.prime_of_cert 1091 2 [2, 5, 109] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1129 : Nat.Prime 1129 := by
  apply CatalanWindow.Lucas.prime_of_cert 1129 11 [2, 2, 2, 3, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1151 : Nat.Prime 1151 := by
  apply CatalanWindow.Lucas.prime_of_cert 1151 17 [2, 5, 5, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1163 : Nat.Prime 1163 := by
  apply CatalanWindow.Lucas.prime_of_cert 1163 5 [2, 7, 83] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1187 : Nat.Prime 1187 := by
  apply CatalanWindow.Lucas.prime_of_cert 1187 2 [2, 593] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1201 : Nat.Prime 1201 := by
  apply CatalanWindow.Lucas.prime_of_cert 1201 11 [2, 2, 2, 2, 3, 5, 5] (by decide +kernel)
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

private theorem prime_1217 : Nat.Prime 1217 := by
  apply CatalanWindow.Lucas.prime_of_cert 1217 3 [2, 2, 2, 2, 2, 2, 19] (by decide +kernel)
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

private theorem prime_1229 : Nat.Prime 1229 := by
  apply CatalanWindow.Lucas.prime_of_cert 1229 2 [2, 2, 307] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1231 : Nat.Prime 1231 := by
  apply CatalanWindow.Lucas.prime_of_cert 1231 3 [2, 3, 5, 41] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1237 : Nat.Prime 1237 := by
  apply CatalanWindow.Lucas.prime_of_cert 1237 2 [2, 2, 3, 103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1249 : Nat.Prime 1249 := by
  apply CatalanWindow.Lucas.prime_of_cert 1249 7 [2, 2, 2, 2, 2, 3, 13] (by decide +kernel)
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

private theorem prime_1277 : Nat.Prime 1277 := by
  apply CatalanWindow.Lucas.prime_of_cert 1277 2 [2, 2, 11, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1297 : Nat.Prime 1297 := by
  apply CatalanWindow.Lucas.prime_of_cert 1297 10 [2, 2, 2, 2, 3, 3, 3, 3] (by decide +kernel)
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
  · norm_num

private theorem prime_1301 : Nat.Prime 1301 := by
  apply CatalanWindow.Lucas.prime_of_cert 1301 2 [2, 2, 5, 5, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1303 : Nat.Prime 1303 := by
  apply CatalanWindow.Lucas.prime_of_cert 1303 6 [2, 3, 7, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1307 : Nat.Prime 1307 := by
  apply CatalanWindow.Lucas.prime_of_cert 1307 2 [2, 653] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1319 : Nat.Prime 1319 := by
  apply CatalanWindow.Lucas.prime_of_cert 1319 13 [2, 659] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1327 : Nat.Prime 1327 := by
  apply CatalanWindow.Lucas.prime_of_cert 1327 3 [2, 3, 13, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1361 : Nat.Prime 1361 := by
  apply CatalanWindow.Lucas.prime_of_cert 1361 3 [2, 2, 2, 2, 5, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1367 : Nat.Prime 1367 := by
  apply CatalanWindow.Lucas.prime_of_cert 1367 5 [2, 683] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1381 : Nat.Prime 1381 := by
  apply CatalanWindow.Lucas.prime_of_cert 1381 2 [2, 2, 3, 5, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1409 : Nat.Prime 1409 := by
  apply CatalanWindow.Lucas.prime_of_cert 1409 3 [2, 2, 2, 2, 2, 2, 2, 11] (by decide +kernel)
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
  · norm_num

private theorem prime_1439 : Nat.Prime 1439 := by
  apply CatalanWindow.Lucas.prime_of_cert 1439 7 [2, 719] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1451 : Nat.Prime 1451 := by
  apply CatalanWindow.Lucas.prime_of_cert 1451 2 [2, 5, 5, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1481 : Nat.Prime 1481 := by
  apply CatalanWindow.Lucas.prime_of_cert 1481 3 [2, 2, 2, 5, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1483 : Nat.Prime 1483 := by
  apply CatalanWindow.Lucas.prime_of_cert 1483 2 [2, 3, 13, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1487 : Nat.Prime 1487 := by
  apply CatalanWindow.Lucas.prime_of_cert 1487 5 [2, 743] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1493 : Nat.Prime 1493 := by
  apply CatalanWindow.Lucas.prime_of_cert 1493 2 [2, 2, 373] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1531 : Nat.Prime 1531 := by
  apply CatalanWindow.Lucas.prime_of_cert 1531 2 [2, 3, 3, 5, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1543 : Nat.Prime 1543 := by
  apply CatalanWindow.Lucas.prime_of_cert 1543 5 [2, 3, 257] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1549 : Nat.Prime 1549 := by
  apply CatalanWindow.Lucas.prime_of_cert 1549 2 [2, 2, 3, 3, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1567 : Nat.Prime 1567 := by
  apply CatalanWindow.Lucas.prime_of_cert 1567 3 [2, 3, 3, 3, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1571 : Nat.Prime 1571 := by
  apply CatalanWindow.Lucas.prime_of_cert 1571 2 [2, 5, 157] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1583 : Nat.Prime 1583 := by
  apply CatalanWindow.Lucas.prime_of_cert 1583 5 [2, 7, 113] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1597 : Nat.Prime 1597 := by
  apply CatalanWindow.Lucas.prime_of_cert 1597 11 [2, 2, 3, 7, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1607 : Nat.Prime 1607 := by
  apply CatalanWindow.Lucas.prime_of_cert 1607 5 [2, 11, 73] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1609 : Nat.Prime 1609 := by
  apply CatalanWindow.Lucas.prime_of_cert 1609 7 [2, 2, 2, 3, 67] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1613 : Nat.Prime 1613 := by
  apply CatalanWindow.Lucas.prime_of_cert 1613 3 [2, 2, 13, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1627 : Nat.Prime 1627 := by
  apply CatalanWindow.Lucas.prime_of_cert 1627 3 [2, 3, 271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1637 : Nat.Prime 1637 := by
  apply CatalanWindow.Lucas.prime_of_cert 1637 2 [2, 2, 409] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1663 : Nat.Prime 1663 := by
  apply CatalanWindow.Lucas.prime_of_cert 1663 3 [2, 3, 277] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1667 : Nat.Prime 1667 := by
  apply CatalanWindow.Lucas.prime_of_cert 1667 2 [2, 7, 7, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1723 : Nat.Prime 1723 := by
  apply CatalanWindow.Lucas.prime_of_cert 1723 3 [2, 3, 7, 41] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1733 : Nat.Prime 1733 := by
  apply CatalanWindow.Lucas.prime_of_cert 1733 2 [2, 2, 433] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1747 : Nat.Prime 1747 := by
  apply CatalanWindow.Lucas.prime_of_cert 1747 2 [2, 3, 3, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1759 : Nat.Prime 1759 := by
  apply CatalanWindow.Lucas.prime_of_cert 1759 6 [2, 3, 293] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1777 : Nat.Prime 1777 := by
  apply CatalanWindow.Lucas.prime_of_cert 1777 5 [2, 2, 2, 2, 3, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1801 : Nat.Prime 1801 := by
  apply CatalanWindow.Lucas.prime_of_cert 1801 11 [2, 2, 2, 3, 3, 5, 5] (by decide +kernel)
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

private theorem prime_1811 : Nat.Prime 1811 := by
  apply CatalanWindow.Lucas.prime_of_cert 1811 6 [2, 5, 181] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1823 : Nat.Prime 1823 := by
  apply CatalanWindow.Lucas.prime_of_cert 1823 5 [2, 911] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1831 : Nat.Prime 1831 := by
  apply CatalanWindow.Lucas.prime_of_cert 1831 3 [2, 3, 5, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1847 : Nat.Prime 1847 := by
  apply CatalanWindow.Lucas.prime_of_cert 1847 5 [2, 13, 71] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1871 : Nat.Prime 1871 := by
  apply CatalanWindow.Lucas.prime_of_cert 1871 14 [2, 5, 11, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1879 : Nat.Prime 1879 := by
  apply CatalanWindow.Lucas.prime_of_cert 1879 6 [2, 3, 313] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1889 : Nat.Prime 1889 := by
  apply CatalanWindow.Lucas.prime_of_cert 1889 3 [2, 2, 2, 2, 2, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1901 : Nat.Prime 1901 := by
  apply CatalanWindow.Lucas.prime_of_cert 1901 2 [2, 2, 5, 5, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1907 : Nat.Prime 1907 := by
  apply CatalanWindow.Lucas.prime_of_cert 1907 2 [2, 953] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_1913 : Nat.Prime 1913 := by
  apply CatalanWindow.Lucas.prime_of_cert 1913 3 [2, 2, 2, 239] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1931 : Nat.Prime 1931 := by
  apply CatalanWindow.Lucas.prime_of_cert 1931 2 [2, 5, 193] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1949 : Nat.Prime 1949 := by
  apply CatalanWindow.Lucas.prime_of_cert 1949 2 [2, 2, 487] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1951 : Nat.Prime 1951 := by
  apply CatalanWindow.Lucas.prime_of_cert 1951 3 [2, 3, 5, 5, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1997 : Nat.Prime 1997 := by
  apply CatalanWindow.Lucas.prime_of_cert 1997 2 [2, 2, 499] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1999 : Nat.Prime 1999 := by
  apply CatalanWindow.Lucas.prime_of_cert 1999 3 [2, 3, 3, 3, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2011 : Nat.Prime 2011 := by
  apply CatalanWindow.Lucas.prime_of_cert 2011 3 [2, 3, 5, 67] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2017 : Nat.Prime 2017 := by
  apply CatalanWindow.Lucas.prime_of_cert 2017 5 [2, 2, 2, 2, 2, 3, 3, 7] (by decide +kernel)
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
  · norm_num

private theorem prime_2027 : Nat.Prime 2027 := by
  apply CatalanWindow.Lucas.prime_of_cert 2027 2 [2, 1013] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_1013

private theorem prime_2029 : Nat.Prime 2029 := by
  apply CatalanWindow.Lucas.prime_of_cert 2029 2 [2, 2, 3, 13, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2039 : Nat.Prime 2039 := by
  apply CatalanWindow.Lucas.prime_of_cert 2039 7 [2, 1019] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_1019

private theorem prime_2113 : Nat.Prime 2113 := by
  apply CatalanWindow.Lucas.prime_of_cert 2113 5 [2, 2, 2, 2, 2, 2, 3, 11] (by decide +kernel)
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
  · norm_num

private theorem prime_2161 : Nat.Prime 2161 := by
  apply CatalanWindow.Lucas.prime_of_cert 2161 23 [2, 2, 2, 2, 3, 3, 3, 5] (by decide +kernel)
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
  · norm_num

private theorem prime_2239 : Nat.Prime 2239 := by
  apply CatalanWindow.Lucas.prime_of_cert 2239 3 [2, 3, 373] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2251 : Nat.Prime 2251 := by
  apply CatalanWindow.Lucas.prime_of_cert 2251 7 [2, 3, 3, 5, 5, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2267 : Nat.Prime 2267 := by
  apply CatalanWindow.Lucas.prime_of_cert 2267 2 [2, 11, 103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2287 : Nat.Prime 2287 := by
  apply CatalanWindow.Lucas.prime_of_cert 2287 19 [2, 3, 3, 127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2293 : Nat.Prime 2293 := by
  apply CatalanWindow.Lucas.prime_of_cert 2293 2 [2, 2, 3, 191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2333 : Nat.Prime 2333 := by
  apply CatalanWindow.Lucas.prime_of_cert 2333 2 [2, 2, 11, 53] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2341 : Nat.Prime 2341 := by
  apply CatalanWindow.Lucas.prime_of_cert 2341 7 [2, 2, 3, 3, 5, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2383 : Nat.Prime 2383 := by
  apply CatalanWindow.Lucas.prime_of_cert 2383 5 [2, 3, 397] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2399 : Nat.Prime 2399 := by
  apply CatalanWindow.Lucas.prime_of_cert 2399 11 [2, 11, 109] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2417 : Nat.Prime 2417 := by
  apply CatalanWindow.Lucas.prime_of_cert 2417 3 [2, 2, 2, 2, 151] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2459 : Nat.Prime 2459 := by
  apply CatalanWindow.Lucas.prime_of_cert 2459 2 [2, 1229] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_1229

private theorem prime_2503 : Nat.Prime 2503 := by
  apply CatalanWindow.Lucas.prime_of_cert 2503 3 [2, 3, 3, 139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2557 : Nat.Prime 2557 := by
  apply CatalanWindow.Lucas.prime_of_cert 2557 2 [2, 2, 3, 3, 71] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2591 : Nat.Prime 2591 := by
  apply CatalanWindow.Lucas.prime_of_cert 2591 7 [2, 5, 7, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2617 : Nat.Prime 2617 := by
  apply CatalanWindow.Lucas.prime_of_cert 2617 5 [2, 2, 2, 3, 109] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2621 : Nat.Prime 2621 := by
  apply CatalanWindow.Lucas.prime_of_cert 2621 2 [2, 2, 5, 131] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2647 : Nat.Prime 2647 := by
  apply CatalanWindow.Lucas.prime_of_cert 2647 3 [2, 3, 3, 3, 7, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2693 : Nat.Prime 2693 := by
  apply CatalanWindow.Lucas.prime_of_cert 2693 2 [2, 2, 673] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2719 : Nat.Prime 2719 := by
  apply CatalanWindow.Lucas.prime_of_cert 2719 3 [2, 3, 3, 151] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2753 : Nat.Prime 2753 := by
  apply CatalanWindow.Lucas.prime_of_cert 2753 3 [2, 2, 2, 2, 2, 2, 43] (by decide +kernel)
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

private theorem prime_2777 : Nat.Prime 2777 := by
  apply CatalanWindow.Lucas.prime_of_cert 2777 3 [2, 2, 2, 347] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2801 : Nat.Prime 2801 := by
  apply CatalanWindow.Lucas.prime_of_cert 2801 3 [2, 2, 2, 2, 5, 5, 7] (by decide +kernel)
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

private theorem prime_2819 : Nat.Prime 2819 := by
  apply CatalanWindow.Lucas.prime_of_cert 2819 2 [2, 1409] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_1409

private theorem prime_2861 : Nat.Prime 2861 := by
  apply CatalanWindow.Lucas.prime_of_cert 2861 2 [2, 2, 5, 11, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2879 : Nat.Prime 2879 := by
  apply CatalanWindow.Lucas.prime_of_cert 2879 7 [2, 1439] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_1439

private theorem prime_2903 : Nat.Prime 2903 := by
  apply CatalanWindow.Lucas.prime_of_cert 2903 5 [2, 1451] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_1451

private theorem prime_3011 : Nat.Prime 3011 := by
  apply CatalanWindow.Lucas.prime_of_cert 3011 2 [2, 5, 7, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3049 : Nat.Prime 3049 := by
  apply CatalanWindow.Lucas.prime_of_cert 3049 11 [2, 2, 2, 3, 127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3067 : Nat.Prime 3067 := by
  apply CatalanWindow.Lucas.prime_of_cert 3067 2 [2, 3, 7, 73] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3167 : Nat.Prime 3167 := by
  apply CatalanWindow.Lucas.prime_of_cert 3167 5 [2, 1583] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_1583

private theorem prime_3259 : Nat.Prime 3259 := by
  apply CatalanWindow.Lucas.prime_of_cert 3259 3 [2, 3, 3, 181] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3299 : Nat.Prime 3299 := by
  apply CatalanWindow.Lucas.prime_of_cert 3299 2 [2, 17, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3313 : Nat.Prime 3313 := by
  apply CatalanWindow.Lucas.prime_of_cert 3313 10 [2, 2, 2, 2, 3, 3, 23] (by decide +kernel)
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

private theorem prime_3319 : Nat.Prime 3319 := by
  apply CatalanWindow.Lucas.prime_of_cert 3319 6 [2, 3, 7, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3389 : Nat.Prime 3389 := by
  apply CatalanWindow.Lucas.prime_of_cert 3389 3 [2, 2, 7, 11, 11] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3413 : Nat.Prime 3413 := by
  apply CatalanWindow.Lucas.prime_of_cert 3413 2 [2, 2, 853] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3449 : Nat.Prime 3449 := by
  apply CatalanWindow.Lucas.prime_of_cert 3449 3 [2, 2, 2, 431] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3469 : Nat.Prime 3469 := by
  apply CatalanWindow.Lucas.prime_of_cert 3469 2 [2, 2, 3, 17, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3491 : Nat.Prime 3491 := by
  apply CatalanWindow.Lucas.prime_of_cert 3491 2 [2, 5, 349] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3511 : Nat.Prime 3511 := by
  apply CatalanWindow.Lucas.prime_of_cert 3511 7 [2, 3, 3, 3, 5, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3517 : Nat.Prime 3517 := by
  apply CatalanWindow.Lucas.prime_of_cert 3517 2 [2, 2, 3, 293] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3539 : Nat.Prime 3539 := by
  apply CatalanWindow.Lucas.prime_of_cert 3539 2 [2, 29, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3583 : Nat.Prime 3583 := by
  apply CatalanWindow.Lucas.prime_of_cert 3583 3 [2, 3, 3, 199] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3593 : Nat.Prime 3593 := by
  apply CatalanWindow.Lucas.prime_of_cert 3593 3 [2, 2, 2, 449] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3623 : Nat.Prime 3623 := by
  apply CatalanWindow.Lucas.prime_of_cert 3623 5 [2, 1811] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_1811

private theorem prime_3659 : Nat.Prime 3659 := by
  apply CatalanWindow.Lucas.prime_of_cert 3659 2 [2, 31, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3761 : Nat.Prime 3761 := by
  apply CatalanWindow.Lucas.prime_of_cert 3761 3 [2, 2, 2, 2, 5, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3877 : Nat.Prime 3877 := by
  apply CatalanWindow.Lucas.prime_of_cert 3877 2 [2, 2, 3, 17, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3911 : Nat.Prime 3911 := by
  apply CatalanWindow.Lucas.prime_of_cert 3911 13 [2, 5, 17, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3917 : Nat.Prime 3917 := by
  apply CatalanWindow.Lucas.prime_of_cert 3917 2 [2, 2, 11, 89] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3931 : Nat.Prime 3931 := by
  apply CatalanWindow.Lucas.prime_of_cert 3931 2 [2, 3, 5, 131] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4001 : Nat.Prime 4001 := by
  apply CatalanWindow.Lucas.prime_of_cert 4001 3 [2, 2, 2, 2, 2, 5, 5, 5] (by decide +kernel)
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
  · norm_num

private theorem prime_4073 : Nat.Prime 4073 := by
  apply CatalanWindow.Lucas.prime_of_cert 4073 3 [2, 2, 2, 509] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4079 : Nat.Prime 4079 := by
  apply CatalanWindow.Lucas.prime_of_cert 4079 11 [2, 2039] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_2039

private theorem prime_4159 : Nat.Prime 4159 := by
  apply CatalanWindow.Lucas.prime_of_cert 4159 3 [2, 3, 3, 3, 7, 11] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4243 : Nat.Prime 4243 := by
  apply CatalanWindow.Lucas.prime_of_cert 4243 2 [2, 3, 7, 101] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4253 : Nat.Prime 4253 := by
  apply CatalanWindow.Lucas.prime_of_cert 4253 2 [2, 2, 1063] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1063

private theorem prime_4441 : Nat.Prime 4441 := by
  apply CatalanWindow.Lucas.prime_of_cert 4441 21 [2, 2, 2, 3, 5, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4481 : Nat.Prime 4481 := by
  apply CatalanWindow.Lucas.prime_of_cert 4481 3 [2, 2, 2, 2, 2, 2, 2, 5, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4603 : Nat.Prime 4603 := by
  apply CatalanWindow.Lucas.prime_of_cert 4603 2 [2, 3, 13, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4691 : Nat.Prime 4691 := by
  apply CatalanWindow.Lucas.prime_of_cert 4691 2 [2, 5, 7, 67] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4789 : Nat.Prime 4789 := by
  apply CatalanWindow.Lucas.prime_of_cert 4789 2 [2, 2, 3, 3, 7, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4799 : Nat.Prime 4799 := by
  apply CatalanWindow.Lucas.prime_of_cert 4799 7 [2, 2399] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_2399

private theorem prime_4831 : Nat.Prime 4831 := by
  apply CatalanWindow.Lucas.prime_of_cert 4831 3 [2, 3, 5, 7, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4943 : Nat.Prime 4943 := by
  apply CatalanWindow.Lucas.prime_of_cert 4943 7 [2, 7, 353] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4969 : Nat.Prime 4969 := by
  apply CatalanWindow.Lucas.prime_of_cert 4969 11 [2, 2, 2, 3, 3, 3, 23] (by decide +kernel)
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

private theorem prime_5051 : Nat.Prime 5051 := by
  apply CatalanWindow.Lucas.prime_of_cert 5051 2 [2, 5, 5, 101] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5119 : Nat.Prime 5119 := by
  apply CatalanWindow.Lucas.prime_of_cert 5119 3 [2, 3, 853] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5179 : Nat.Prime 5179 := by
  apply CatalanWindow.Lucas.prime_of_cert 5179 2 [2, 3, 863] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5189 : Nat.Prime 5189 := by
  apply CatalanWindow.Lucas.prime_of_cert 5189 2 [2, 2, 1297] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1297

private theorem prime_5197 : Nat.Prime 5197 := by
  apply CatalanWindow.Lucas.prime_of_cert 5197 7 [2, 2, 3, 433] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5231 : Nat.Prime 5231 := by
  apply CatalanWindow.Lucas.prime_of_cert 5231 7 [2, 5, 523] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5333 : Nat.Prime 5333 := by
  apply CatalanWindow.Lucas.prime_of_cert 5333 2 [2, 2, 31, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5413 : Nat.Prime 5413 := by
  apply CatalanWindow.Lucas.prime_of_cert 5413 5 [2, 2, 3, 11, 41] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5417 : Nat.Prime 5417 := by
  apply CatalanWindow.Lucas.prime_of_cert 5417 3 [2, 2, 2, 677] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5431 : Nat.Prime 5431 := by
  apply CatalanWindow.Lucas.prime_of_cert 5431 3 [2, 3, 5, 181] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5471 : Nat.Prime 5471 := by
  apply CatalanWindow.Lucas.prime_of_cert 5471 7 [2, 5, 547] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5531 : Nat.Prime 5531 := by
  apply CatalanWindow.Lucas.prime_of_cert 5531 10 [2, 5, 7, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5563 : Nat.Prime 5563 := by
  apply CatalanWindow.Lucas.prime_of_cert 5563 2 [2, 3, 3, 3, 103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5591 : Nat.Prime 5591 := by
  apply CatalanWindow.Lucas.prime_of_cert 5591 11 [2, 5, 13, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5867 : Nat.Prime 5867 := by
  apply CatalanWindow.Lucas.prime_of_cert 5867 5 [2, 7, 419] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5881 : Nat.Prime 5881 := by
  apply CatalanWindow.Lucas.prime_of_cert 5881 31 [2, 2, 2, 3, 5, 7, 7] (by decide +kernel)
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

private theorem prime_5981 : Nat.Prime 5981 := by
  apply CatalanWindow.Lucas.prime_of_cert 5981 3 [2, 2, 5, 13, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6079 : Nat.Prime 6079 := by
  apply CatalanWindow.Lucas.prime_of_cert 6079 17 [2, 3, 1013] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1013

private theorem prime_6101 : Nat.Prime 6101 := by
  apply CatalanWindow.Lucas.prime_of_cert 6101 2 [2, 2, 5, 5, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6197 : Nat.Prime 6197 := by
  apply CatalanWindow.Lucas.prime_of_cert 6197 2 [2, 2, 1549] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1549

private theorem prime_6221 : Nat.Prime 6221 := by
  apply CatalanWindow.Lucas.prime_of_cert 6221 3 [2, 2, 5, 311] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6277 : Nat.Prime 6277 := by
  apply CatalanWindow.Lucas.prime_of_cert 6277 2 [2, 2, 3, 523] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6287 : Nat.Prime 6287 := by
  apply CatalanWindow.Lucas.prime_of_cert 6287 7 [2, 7, 449] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6491 : Nat.Prime 6491 := by
  apply CatalanWindow.Lucas.prime_of_cert 6491 2 [2, 5, 11, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6581 : Nat.Prime 6581 := by
  apply CatalanWindow.Lucas.prime_of_cert 6581 14 [2, 2, 5, 7, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6599 : Nat.Prime 6599 := by
  apply CatalanWindow.Lucas.prime_of_cert 6599 13 [2, 3299] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_3299

private theorem prime_6779 : Nat.Prime 6779 := by
  apply CatalanWindow.Lucas.prime_of_cert 6779 2 [2, 3389] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_3389

private theorem prime_6841 : Nat.Prime 6841 := by
  apply CatalanWindow.Lucas.prime_of_cert 6841 22 [2, 2, 2, 3, 3, 5, 19] (by decide +kernel)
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

private theorem prime_6863 : Nat.Prime 6863 := by
  apply CatalanWindow.Lucas.prime_of_cert 6863 5 [2, 47, 73] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6911 : Nat.Prime 6911 := by
  apply CatalanWindow.Lucas.prime_of_cert 6911 7 [2, 5, 691] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6967 : Nat.Prime 6967 := by
  apply CatalanWindow.Lucas.prime_of_cert 6967 5 [2, 3, 3, 3, 3, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_6983 : Nat.Prime 6983 := by
  apply CatalanWindow.Lucas.prime_of_cert 6983 5 [2, 3491] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_3491

private theorem prime_7039 : Nat.Prime 7039 := by
  apply CatalanWindow.Lucas.prime_of_cert 7039 3 [2, 3, 3, 17, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7079 : Nat.Prime 7079 := by
  apply CatalanWindow.Lucas.prime_of_cert 7079 7 [2, 3539] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_3539

private theorem prime_7109 : Nat.Prime 7109 := by
  apply CatalanWindow.Lucas.prime_of_cert 7109 2 [2, 2, 1777] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1777

private theorem prime_7177 : Nat.Prime 7177 := by
  apply CatalanWindow.Lucas.prime_of_cert 7177 10 [2, 2, 2, 3, 13, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7187 : Nat.Prime 7187 := by
  apply CatalanWindow.Lucas.prime_of_cert 7187 2 [2, 3593] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_3593

private theorem prime_7211 : Nat.Prime 7211 := by
  apply CatalanWindow.Lucas.prime_of_cert 7211 2 [2, 5, 7, 103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7283 : Nat.Prime 7283 := by
  apply CatalanWindow.Lucas.prime_of_cert 7283 2 [2, 11, 331] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7307 : Nat.Prime 7307 := by
  apply CatalanWindow.Lucas.prime_of_cert 7307 2 [2, 13, 281] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7393 : Nat.Prime 7393 := by
  apply CatalanWindow.Lucas.prime_of_cert 7393 5 [2, 2, 2, 2, 2, 3, 7, 11] (by decide +kernel)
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
  · norm_num

private theorem prime_7481 : Nat.Prime 7481 := by
  apply CatalanWindow.Lucas.prime_of_cert 7481 6 [2, 2, 2, 5, 11, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7741 : Nat.Prime 7741 := by
  apply CatalanWindow.Lucas.prime_of_cert 7741 7 [2, 2, 3, 3, 5, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7919 : Nat.Prime 7919 := by
  apply CatalanWindow.Lucas.prime_of_cert 7919 7 [2, 37, 107] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_8069 : Nat.Prime 8069 := by
  apply CatalanWindow.Lucas.prime_of_cert 8069 2 [2, 2, 2017] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2017

private theorem prime_8117 : Nat.Prime 8117 := by
  apply CatalanWindow.Lucas.prime_of_cert 8117 2 [2, 2, 2029] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2029

private theorem prime_8167 : Nat.Prime 8167 := by
  apply CatalanWindow.Lucas.prime_of_cert 8167 3 [2, 3, 1361] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1361

private theorem prime_8231 : Nat.Prime 8231 := by
  apply CatalanWindow.Lucas.prime_of_cert 8231 11 [2, 5, 823] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_8243 : Nat.Prime 8243 := by
  apply CatalanWindow.Lucas.prime_of_cert 8243 2 [2, 13, 317] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_8291 : Nat.Prime 8291 := by
  apply CatalanWindow.Lucas.prime_of_cert 8291 2 [2, 5, 829] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_8353 : Nat.Prime 8353 := by
  apply CatalanWindow.Lucas.prime_of_cert 8353 5 [2, 2, 2, 2, 2, 3, 3, 29] (by decide +kernel)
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
  · norm_num

private theorem prime_8693 : Nat.Prime 8693 := by
  apply CatalanWindow.Lucas.prime_of_cert 8693 2 [2, 2, 41, 53] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_8707 : Nat.Prime 8707 := by
  apply CatalanWindow.Lucas.prime_of_cert 8707 5 [2, 3, 1451] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1451

private theorem prime_8741 : Nat.Prime 8741 := by
  apply CatalanWindow.Lucas.prime_of_cert 8741 2 [2, 2, 5, 19, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_8831 : Nat.Prime 8831 := by
  apply CatalanWindow.Lucas.prime_of_cert 8831 7 [2, 5, 883] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_8963 : Nat.Prime 8963 := by
  apply CatalanWindow.Lucas.prime_of_cert 8963 2 [2, 4481] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_4481

private theorem prime_9257 : Nat.Prime 9257 := by
  apply CatalanWindow.Lucas.prime_of_cert 9257 3 [2, 2, 2, 13, 89] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_9371 : Nat.Prime 9371 := by
  apply CatalanWindow.Lucas.prime_of_cert 9371 2 [2, 5, 937] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_9631 : Nat.Prime 9631 := by
  apply CatalanWindow.Lucas.prime_of_cert 9631 3 [2, 3, 3, 5, 107] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_9787 : Nat.Prime 9787 := by
  apply CatalanWindow.Lucas.prime_of_cert 9787 3 [2, 3, 7, 233] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_9851 : Nat.Prime 9851 := by
  apply CatalanWindow.Lucas.prime_of_cert 9851 2 [2, 5, 5, 197] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_9887 : Nat.Prime 9887 := by
  apply CatalanWindow.Lucas.prime_of_cert 9887 5 [2, 4943] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_4943

private theorem prime_10151 : Nat.Prime 10151 := by
  apply CatalanWindow.Lucas.prime_of_cert 10151 7 [2, 5, 5, 7, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_10181 : Nat.Prime 10181 := by
  apply CatalanWindow.Lucas.prime_of_cert 10181 2 [2, 2, 5, 509] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_10457 : Nat.Prime 10457 := by
  apply CatalanWindow.Lucas.prime_of_cert 10457 3 [2, 2, 2, 1307] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1307

private theorem prime_10477 : Nat.Prime 10477 := by
  apply CatalanWindow.Lucas.prime_of_cert 10477 2 [2, 2, 3, 3, 3, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_10729 : Nat.Prime 10729 := by
  apply CatalanWindow.Lucas.prime_of_cert 10729 7 [2, 2, 2, 3, 3, 149] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_10903 : Nat.Prime 10903 := by
  apply CatalanWindow.Lucas.prime_of_cert 10903 3 [2, 3, 23, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_10939 : Nat.Prime 10939 := by
  apply CatalanWindow.Lucas.prime_of_cert 10939 3 [2, 3, 1823] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1823

private theorem prime_10993 : Nat.Prime 10993 := by
  apply CatalanWindow.Lucas.prime_of_cert 10993 7 [2, 2, 2, 2, 3, 229] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_11119 : Nat.Prime 11119 := by
  apply CatalanWindow.Lucas.prime_of_cert 11119 3 [2, 3, 17, 109] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_11321 : Nat.Prime 11321 := by
  apply CatalanWindow.Lucas.prime_of_cert 11321 3 [2, 2, 2, 5, 283] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_11467 : Nat.Prime 11467 := by
  apply CatalanWindow.Lucas.prime_of_cert 11467 5 [2, 3, 3, 7, 7, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_11491 : Nat.Prime 11491 := by
  apply CatalanWindow.Lucas.prime_of_cert 11491 3 [2, 3, 5, 383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_11597 : Nat.Prime 11597 := by
  apply CatalanWindow.Lucas.prime_of_cert 11597 3 [2, 2, 13, 223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_11657 : Nat.Prime 11657 := by
  apply CatalanWindow.Lucas.prime_of_cert 11657 3 [2, 2, 2, 31, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_11831 : Nat.Prime 11831 := by
  apply CatalanWindow.Lucas.prime_of_cert 11831 7 [2, 5, 7, 13, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_11909 : Nat.Prime 11909 := by
  apply CatalanWindow.Lucas.prime_of_cert 11909 2 [2, 2, 13, 229] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_12007 : Nat.Prime 12007 := by
  apply CatalanWindow.Lucas.prime_of_cert 12007 13 [2, 3, 3, 23, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_12203 : Nat.Prime 12203 := by
  apply CatalanWindow.Lucas.prime_of_cert 12203 2 [2, 6101] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_6101

private theorem prime_12277 : Nat.Prime 12277 := by
  apply CatalanWindow.Lucas.prime_of_cert 12277 2 [2, 2, 3, 3, 11, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_12409 : Nat.Prime 12409 := by
  apply CatalanWindow.Lucas.prime_of_cert 12409 7 [2, 2, 2, 3, 11, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_12491 : Nat.Prime 12491 := by
  apply CatalanWindow.Lucas.prime_of_cert 12491 2 [2, 5, 1249] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1249

private theorem prime_12613 : Nat.Prime 12613 := by
  apply CatalanWindow.Lucas.prime_of_cert 12613 2 [2, 2, 3, 1051] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1051

private theorem prime_12689 : Nat.Prime 12689 := by
  apply CatalanWindow.Lucas.prime_of_cert 12689 3 [2, 2, 2, 2, 13, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_12703 : Nat.Prime 12703 := by
  apply CatalanWindow.Lucas.prime_of_cert 12703 3 [2, 3, 29, 73] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_12713 : Nat.Prime 12713 := by
  apply CatalanWindow.Lucas.prime_of_cert 12713 3 [2, 2, 2, 7, 227] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_12983 : Nat.Prime 12983 := by
  apply CatalanWindow.Lucas.prime_of_cert 12983 5 [2, 6491] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_6491

private theorem prime_13177 : Nat.Prime 13177 := by
  apply CatalanWindow.Lucas.prime_of_cert 13177 5 [2, 2, 2, 3, 3, 3, 61] (by decide +kernel)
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

private theorem prime_13337 : Nat.Prime 13337 := by
  apply CatalanWindow.Lucas.prime_of_cert 13337 3 [2, 2, 2, 1667] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1667

private theorem prime_13723 : Nat.Prime 13723 := by
  apply CatalanWindow.Lucas.prime_of_cert 13723 2 [2, 3, 2287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2287

private theorem prime_13883 : Nat.Prime 13883 := by
  apply CatalanWindow.Lucas.prime_of_cert 13883 2 [2, 11, 631] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_14293 : Nat.Prime 14293 := by
  apply CatalanWindow.Lucas.prime_of_cert 14293 6 [2, 2, 3, 3, 397] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_14423 : Nat.Prime 14423 := by
  apply CatalanWindow.Lucas.prime_of_cert 14423 5 [2, 7211] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_7211

private theorem prime_14479 : Nat.Prime 14479 := by
  apply CatalanWindow.Lucas.prime_of_cert 14479 3 [2, 3, 19, 127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_15601 : Nat.Prime 15601 := by
  apply CatalanWindow.Lucas.prime_of_cert 15601 23 [2, 2, 2, 2, 3, 5, 5, 13] (by decide +kernel)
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
  · norm_num

private theorem prime_16007 : Nat.Prime 16007 := by
  apply CatalanWindow.Lucas.prime_of_cert 16007 5 [2, 53, 151] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_16487 : Nat.Prime 16487 := by
  apply CatalanWindow.Lucas.prime_of_cert 16487 5 [2, 8243] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_8243

private theorem prime_16657 : Nat.Prime 16657 := by
  apply CatalanWindow.Lucas.prime_of_cert 16657 5 [2, 2, 2, 2, 3, 347] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_16741 : Nat.Prime 16741 := by
  apply CatalanWindow.Lucas.prime_of_cert 16741 6 [2, 2, 3, 3, 3, 5, 31] (by decide +kernel)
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

private theorem prime_17167 : Nat.Prime 17167 := by
  apply CatalanWindow.Lucas.prime_of_cert 17167 3 [2, 3, 2861] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2861

private theorem prime_17231 : Nat.Prime 17231 := by
  apply CatalanWindow.Lucas.prime_of_cert 17231 13 [2, 5, 1723] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1723

private theorem prime_17239 : Nat.Prime 17239 := by
  apply CatalanWindow.Lucas.prime_of_cert 17239 6 [2, 3, 13, 13, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_17419 : Nat.Prime 17419 := by
  apply CatalanWindow.Lucas.prime_of_cert 17419 3 [2, 3, 2903] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2903

private theorem prime_17981 : Nat.Prime 17981 := by
  apply CatalanWindow.Lucas.prime_of_cert 17981 2 [2, 2, 5, 29, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_18379 : Nat.Prime 18379 := by
  apply CatalanWindow.Lucas.prime_of_cert 18379 3 [2, 3, 3, 1021] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1021

private theorem prime_18413 : Nat.Prime 18413 := by
  apply CatalanWindow.Lucas.prime_of_cert 18413 2 [2, 2, 4603] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_4603

private theorem prime_18793 : Nat.Prime 18793 := by
  apply CatalanWindow.Lucas.prime_of_cert 18793 5 [2, 2, 2, 3, 3, 3, 3, 29] (by decide +kernel)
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
  · norm_num

private theorem prime_19301 : Nat.Prime 19301 := by
  apply CatalanWindow.Lucas.prime_of_cert 19301 2 [2, 2, 5, 5, 193] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_19333 : Nat.Prime 19333 := by
  apply CatalanWindow.Lucas.prime_of_cert 19333 2 [2, 2, 3, 3, 3, 179] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_19423 : Nat.Prime 19423 := by
  apply CatalanWindow.Lucas.prime_of_cert 19423 3 [2, 3, 3, 13, 83] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_19991 : Nat.Prime 19991 := by
  apply CatalanWindow.Lucas.prime_of_cert 19991 11 [2, 5, 1999] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1999

private theorem prime_20101 : Nat.Prime 20101 := by
  apply CatalanWindow.Lucas.prime_of_cert 20101 6 [2, 2, 3, 5, 5, 67] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_20357 : Nat.Prime 20357 := by
  apply CatalanWindow.Lucas.prime_of_cert 20357 2 [2, 2, 7, 727] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_20593 : Nat.Prime 20593 := by
  apply CatalanWindow.Lucas.prime_of_cert 20593 5 [2, 2, 2, 2, 3, 3, 11, 13] (by decide +kernel)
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
  · norm_num

private theorem prime_20707 : Nat.Prime 20707 := by
  apply CatalanWindow.Lucas.prime_of_cert 20707 5 [2, 3, 7, 17, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_20731 : Nat.Prime 20731 := by
  apply CatalanWindow.Lucas.prime_of_cert 20731 2 [2, 3, 5, 691] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_20857 : Nat.Prime 20857 := by
  apply CatalanWindow.Lucas.prime_of_cert 20857 10 [2, 2, 2, 3, 11, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_21067 : Nat.Prime 21067 := by
  apply CatalanWindow.Lucas.prime_of_cert 21067 2 [2, 3, 3511] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3511

private theorem prime_21169 : Nat.Prime 21169 := by
  apply CatalanWindow.Lucas.prime_of_cert 21169 13 [2, 2, 2, 2, 3, 3, 3, 7, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_21377 : Nat.Prime 21377 := by
  apply CatalanWindow.Lucas.prime_of_cert 21377 3 [2, 2, 2, 2, 2, 2, 2, 167] (by decide +kernel)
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
  · norm_num

private theorem prime_21433 : Nat.Prime 21433 := by
  apply CatalanWindow.Lucas.prime_of_cert 21433 5 [2, 2, 2, 3, 19, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_21521 : Nat.Prime 21521 := by
  apply CatalanWindow.Lucas.prime_of_cert 21521 3 [2, 2, 2, 2, 5, 269] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_21613 : Nat.Prime 21613 := by
  apply CatalanWindow.Lucas.prime_of_cert 21613 2 [2, 2, 3, 1801] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1801

private theorem prime_21683 : Nat.Prime 21683 := by
  apply CatalanWindow.Lucas.prime_of_cert 21683 2 [2, 37, 293] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_21839 : Nat.Prime 21839 := by
  apply CatalanWindow.Lucas.prime_of_cert 21839 11 [2, 61, 179] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_21863 : Nat.Prime 21863 := by
  apply CatalanWindow.Lucas.prime_of_cert 21863 5 [2, 17, 643] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_22157 : Nat.Prime 22157 := by
  apply CatalanWindow.Lucas.prime_of_cert 22157 2 [2, 2, 29, 191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_22273 : Nat.Prime 22273 := by
  apply CatalanWindow.Lucas.prime_of_cert 22273 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 29] (by decide +kernel)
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

private theorem prime_22447 : Nat.Prime 22447 := by
  apply CatalanWindow.Lucas.prime_of_cert 22447 3 [2, 3, 3, 29, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_22619 : Nat.Prime 22619 := by
  apply CatalanWindow.Lucas.prime_of_cert 22619 2 [2, 43, 263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_22639 : Nat.Prime 22639 := by
  apply CatalanWindow.Lucas.prime_of_cert 22639 6 [2, 3, 7, 7, 7, 11] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_22709 : Nat.Prime 22709 := by
  apply CatalanWindow.Lucas.prime_of_cert 22709 2 [2, 2, 7, 811] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_23269 : Nat.Prime 23269 := by
  apply CatalanWindow.Lucas.prime_of_cert 23269 6 [2, 2, 3, 7, 277] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_24007 : Nat.Prime 24007 := by
  apply CatalanWindow.Lucas.prime_of_cert 24007 17 [2, 3, 4001] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_4001

private theorem prime_24407 : Nat.Prime 24407 := by
  apply CatalanWindow.Lucas.prime_of_cert 24407 5 [2, 12203] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_12203

private theorem prime_25171 : Nat.Prime 25171 := by
  apply CatalanWindow.Lucas.prime_of_cert 25171 3 [2, 3, 5, 839] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_25939 : Nat.Prime 25939 := by
  apply CatalanWindow.Lucas.prime_of_cert 25939 3 [2, 3, 3, 11, 131] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_26357 : Nat.Prime 26357 := by
  apply CatalanWindow.Lucas.prime_of_cert 26357 2 [2, 2, 11, 599] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_27191 : Nat.Prime 27191 := by
  apply CatalanWindow.Lucas.prime_of_cert 27191 26 [2, 5, 2719] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2719

private theorem prime_27539 : Nat.Prime 27539 := by
  apply CatalanWindow.Lucas.prime_of_cert 27539 2 [2, 7, 7, 281] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_27743 : Nat.Prime 27743 := by
  apply CatalanWindow.Lucas.prime_of_cert 27743 5 [2, 11, 13, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_27941 : Nat.Prime 27941 := by
  apply CatalanWindow.Lucas.prime_of_cert 27941 2 [2, 2, 5, 11, 127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_27953 : Nat.Prime 27953 := by
  apply CatalanWindow.Lucas.prime_of_cert 27953 3 [2, 2, 2, 2, 1747] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1747

private theorem prime_28657 : Nat.Prime 28657 := by
  apply CatalanWindow.Lucas.prime_of_cert 28657 5 [2, 2, 2, 2, 3, 3, 199] (by decide +kernel)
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

private theorem prime_28687 : Nat.Prime 28687 := by
  apply CatalanWindow.Lucas.prime_of_cert 28687 6 [2, 3, 7, 683] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_29867 : Nat.Prime 29867 := by
  apply CatalanWindow.Lucas.prime_of_cert 29867 2 [2, 109, 137] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_30089 : Nat.Prime 30089 := by
  apply CatalanWindow.Lucas.prime_of_cert 30089 3 [2, 2, 2, 3761] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3761

private theorem prime_30671 : Nat.Prime 30671 := by
  apply CatalanWindow.Lucas.prime_of_cert 30671 11 [2, 5, 3067] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3067

private theorem prime_33191 : Nat.Prime 33191 := by
  apply CatalanWindow.Lucas.prime_of_cert 33191 7 [2, 5, 3319] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3319

private theorem prime_34721 : Nat.Prime 34721 := by
  apply CatalanWindow.Lucas.prime_of_cert 34721 3 [2, 2, 2, 2, 2, 5, 7, 31] (by decide +kernel)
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
  · norm_num

private theorem prime_35801 : Nat.Prime 35801 := by
  apply CatalanWindow.Lucas.prime_of_cert 35801 3 [2, 2, 2, 5, 5, 179] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_35831 : Nat.Prime 35831 := by
  apply CatalanWindow.Lucas.prime_of_cert 35831 11 [2, 5, 3583] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3583

private theorem prime_35963 : Nat.Prime 35963 := by
  apply CatalanWindow.Lucas.prime_of_cert 35963 2 [2, 17981] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_17981

private theorem prime_36919 : Nat.Prime 36919 := by
  apply CatalanWindow.Lucas.prime_of_cert 36919 3 [2, 3, 3, 7, 293] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_37019 : Nat.Prime 37019 := by
  apply CatalanWindow.Lucas.prime_of_cert 37019 2 [2, 83, 223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_38333 : Nat.Prime 38333 := by
  apply CatalanWindow.Lucas.prime_of_cert 38333 2 [2, 2, 7, 37, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_38447 : Nat.Prime 38447 := by
  apply CatalanWindow.Lucas.prime_of_cert 38447 5 [2, 47, 409] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_38603 : Nat.Prime 38603 := by
  apply CatalanWindow.Lucas.prime_of_cert 38603 2 [2, 19301] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_19301

private theorem prime_38959 : Nat.Prime 38959 := by
  apply CatalanWindow.Lucas.prime_of_cert 38959 3 [2, 3, 43, 151] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_39383 : Nat.Prime 39383 := by
  apply CatalanWindow.Lucas.prime_of_cert 39383 5 [2, 7, 29, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_41047 : Nat.Prime 41047 := by
  apply CatalanWindow.Lucas.prime_of_cert 41047 5 [2, 3, 6841] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_6841

private theorem prime_41179 : Nat.Prime 41179 := by
  apply CatalanWindow.Lucas.prime_of_cert 41179 3 [2, 3, 6863] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_6863

private theorem prime_41513 : Nat.Prime 41513 := by
  apply CatalanWindow.Lucas.prime_of_cert 41513 3 [2, 2, 2, 5189] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5189

private theorem prime_41729 : Nat.Prime 41729 := by
  apply CatalanWindow.Lucas.prime_of_cert 41729 3 [2, 2, 2, 2, 2, 2, 2, 2, 163] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_41849 : Nat.Prime 41849 := by
  apply CatalanWindow.Lucas.prime_of_cert 41849 3 [2, 2, 2, 5231] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5231

private theorem prime_42139 : Nat.Prime 42139 := by
  apply CatalanWindow.Lucas.prime_of_cert 42139 2 [2, 3, 3, 2341] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2341

private theorem prime_43051 : Nat.Prime 43051 := by
  apply CatalanWindow.Lucas.prime_of_cert 43051 2 [2, 3, 5, 5, 7, 41] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_43649 : Nat.Prime 43649 := by
  apply CatalanWindow.Lucas.prime_of_cert 43649 3 [2, 2, 2, 2, 2, 2, 2, 11, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_44641 : Nat.Prime 44641 := by
  apply CatalanWindow.Lucas.prime_of_cert 44641 19 [2, 2, 2, 2, 2, 3, 3, 5, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_45307 : Nat.Prime 45307 := by
  apply CatalanWindow.Lucas.prime_of_cert 45307 2 [2, 3, 3, 3, 839] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_45697 : Nat.Prime 45697 := by
  apply CatalanWindow.Lucas.prime_of_cert 45697 10 [2, 2, 2, 2, 2, 2, 2, 3, 7, 17] (by decide +kernel)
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

private theorem prime_46021 : Nat.Prime 46021 := by
  apply CatalanWindow.Lucas.prime_of_cert 46021 2 [2, 2, 3, 5, 13, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_46261 : Nat.Prime 46261 := by
  apply CatalanWindow.Lucas.prime_of_cert 46261 2 [2, 2, 3, 3, 5, 257] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_47303 : Nat.Prime 47303 := by
  apply CatalanWindow.Lucas.prime_of_cert 47303 5 [2, 67, 353] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_47387 : Nat.Prime 47387 := by
  apply CatalanWindow.Lucas.prime_of_cert 47387 2 [2, 19, 29, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_47807 : Nat.Prime 47807 := by
  apply CatalanWindow.Lucas.prime_of_cert 47807 5 [2, 11, 41, 53] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_47917 : Nat.Prime 47917 := by
  apply CatalanWindow.Lucas.prime_of_cert 47917 5 [2, 2, 3, 3, 11, 11, 11] (by decide +kernel)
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

private theorem prime_48029 : Nat.Prime 48029 := by
  apply CatalanWindow.Lucas.prime_of_cert 48029 2 [2, 2, 12007] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_12007

private theorem prime_48341 : Nat.Prime 48341 := by
  apply CatalanWindow.Lucas.prime_of_cert 48341 3 [2, 2, 5, 2417] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2417

private theorem prime_48817 : Nat.Prime 48817 := by
  apply CatalanWindow.Lucas.prime_of_cert 48817 5 [2, 2, 2, 2, 3, 3, 3, 113] (by decide +kernel)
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
  · norm_num

private theorem prime_53593 : Nat.Prime 53593 := by
  apply CatalanWindow.Lucas.prime_of_cert 53593 5 [2, 2, 2, 3, 7, 11, 29] (by decide +kernel)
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

private theorem prime_55487 : Nat.Prime 55487 := by
  apply CatalanWindow.Lucas.prime_of_cert 55487 5 [2, 27743] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_27743

private theorem prime_56713 : Nat.Prime 56713 := by
  apply CatalanWindow.Lucas.prime_of_cert 56713 5 [2, 2, 2, 3, 17, 139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_57193 : Nat.Prime 57193 := by
  apply CatalanWindow.Lucas.prime_of_cert 57193 5 [2, 2, 2, 3, 2383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2383

private theorem prime_57221 : Nat.Prime 57221 := by
  apply CatalanWindow.Lucas.prime_of_cert 57221 2 [2, 2, 5, 2861] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2861

private theorem prime_57787 : Nat.Prime 57787 := by
  apply CatalanWindow.Lucas.prime_of_cert 57787 2 [2, 3, 9631] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_9631

private theorem prime_62017 : Nat.Prime 62017 := by
  apply CatalanWindow.Lucas.prime_of_cert 62017 10 [2, 2, 2, 2, 2, 2, 3, 17, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_62459 : Nat.Prime 62459 := by
  apply CatalanWindow.Lucas.prime_of_cert 62459 6 [2, 11, 17, 167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_62653 : Nat.Prime 62653 := by
  apply CatalanWindow.Lucas.prime_of_cert 62653 2 [2, 2, 3, 23, 227] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_62743 : Nat.Prime 62743 := by
  apply CatalanWindow.Lucas.prime_of_cert 62743 7 [2, 3, 10457] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_10457

private theorem prime_62929 : Nat.Prime 62929 := by
  apply CatalanWindow.Lucas.prime_of_cert 62929 14 [2, 2, 2, 2, 3, 3, 19, 23] (by decide +kernel)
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
  · norm_num

private theorem prime_64033 : Nat.Prime 64033 := by
  apply CatalanWindow.Lucas.prime_of_cert 64033 5 [2, 2, 2, 2, 2, 3, 23, 29] (by decide +kernel)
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
  · norm_num

private theorem prime_64373 : Nat.Prime 64373 := by
  apply CatalanWindow.Lucas.prime_of_cert 64373 2 [2, 2, 7, 11, 11, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_65729 : Nat.Prime 65729 := by
  apply CatalanWindow.Lucas.prime_of_cert 65729 3 [2, 2, 2, 2, 2, 2, 13, 79] (by decide +kernel)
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
  · norm_num

private theorem prime_66383 : Nat.Prime 66383 := by
  apply CatalanWindow.Lucas.prime_of_cert 66383 5 [2, 33191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_33191

private theorem prime_66601 : Nat.Prime 66601 := by
  apply CatalanWindow.Lucas.prime_of_cert 66601 7 [2, 2, 2, 3, 3, 5, 5, 37] (by decide +kernel)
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
  · norm_num

private theorem prime_66629 : Nat.Prime 66629 := by
  apply CatalanWindow.Lucas.prime_of_cert 66629 2 [2, 2, 16657] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_16657

private theorem prime_69677 : Nat.Prime 69677 := by
  apply CatalanWindow.Lucas.prime_of_cert 69677 2 [2, 2, 17419] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_17419

private theorem prime_70001 : Nat.Prime 70001 := by
  apply CatalanWindow.Lucas.prime_of_cert 70001 3 [2, 2, 2, 2, 5, 5, 5, 5, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_71699 : Nat.Prime 71699 := by
  apply CatalanWindow.Lucas.prime_of_cert 71699 2 [2, 11, 3259] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3259

private theorem prime_73517 : Nat.Prime 73517 := by
  apply CatalanWindow.Lucas.prime_of_cert 73517 2 [2, 2, 18379] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_18379

private theorem prime_75679 : Nat.Prime 75679 := by
  apply CatalanWindow.Lucas.prime_of_cert 75679 6 [2, 3, 12613] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_12613

private theorem prime_75703 : Nat.Prime 75703 := by
  apply CatalanWindow.Lucas.prime_of_cert 75703 5 [2, 3, 11, 31, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_76147 : Nat.Prime 76147 := by
  apply CatalanWindow.Lucas.prime_of_cert 76147 2 [2, 3, 7, 7, 7, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_76667 : Nat.Prime 76667 := by
  apply CatalanWindow.Lucas.prime_of_cert 76667 2 [2, 38333] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_38333

private theorem prime_77029 : Nat.Prime 77029 := by
  apply CatalanWindow.Lucas.prime_of_cert 77029 2 [2, 2, 3, 7, 7, 131] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_77731 : Nat.Prime 77731 := by
  apply CatalanWindow.Lucas.prime_of_cert 77731 2 [2, 3, 5, 2591] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2591

private theorem prime_79691 : Nat.Prime 79691 := by
  apply CatalanWindow.Lucas.prime_of_cert 79691 10 [2, 5, 13, 613] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_79841 : Nat.Prime 79841 := by
  apply CatalanWindow.Lucas.prime_of_cert 79841 3 [2, 2, 2, 2, 2, 5, 499] (by decide +kernel)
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

private theorem prime_82981 : Nat.Prime 82981 := by
  apply CatalanWindow.Lucas.prime_of_cert 82981 2 [2, 2, 3, 3, 5, 461] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_83459 : Nat.Prime 83459 := by
  apply CatalanWindow.Lucas.prime_of_cert 83459 2 [2, 41729] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_41729

private theorem prime_83591 : Nat.Prime 83591 := by
  apply CatalanWindow.Lucas.prime_of_cert 83591 7 [2, 5, 13, 643] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_84059 : Nat.Prime 84059 := by
  apply CatalanWindow.Lucas.prime_of_cert 84059 2 [2, 13, 53, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_84349 : Nat.Prime 84349 := by
  apply CatalanWindow.Lucas.prime_of_cert 84349 2 [2, 2, 3, 3, 3, 11, 71] (by decide +kernel)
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

private theorem prime_84589 : Nat.Prime 84589 := by
  apply CatalanWindow.Lucas.prime_of_cert 84589 2 [2, 2, 3, 7, 19, 53] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_85733 : Nat.Prime 85733 := by
  apply CatalanWindow.Lucas.prime_of_cert 85733 2 [2, 2, 21433] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_21433

private theorem prime_86441 : Nat.Prime 86441 := by
  apply CatalanWindow.Lucas.prime_of_cert 86441 3 [2, 2, 2, 5, 2161] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2161

private theorem prime_86579 : Nat.Prime 86579 := by
  apply CatalanWindow.Lucas.prime_of_cert 86579 2 [2, 73, 593] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_87517 : Nat.Prime 87517 := by
  apply CatalanWindow.Lucas.prime_of_cert 87517 2 [2, 2, 3, 3, 11, 13, 17] (by decide +kernel)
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

private theorem prime_92951 : Nat.Prime 92951 := by
  apply CatalanWindow.Lucas.prime_of_cert 92951 11 [2, 5, 5, 11, 13, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_93077 : Nat.Prime 93077 := by
  apply CatalanWindow.Lucas.prime_of_cert 93077 2 [2, 2, 23269] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_23269

private theorem prime_94309 : Nat.Prime 94309 := by
  apply CatalanWindow.Lucas.prime_of_cert 94309 6 [2, 2, 3, 29, 271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_95971 : Nat.Prime 95971 := by
  apply CatalanWindow.Lucas.prime_of_cert 95971 3 [2, 3, 5, 7, 457] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_96059 : Nat.Prime 96059 := by
  apply CatalanWindow.Lucas.prime_of_cert 96059 2 [2, 48029] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_48029

private theorem prime_97301 : Nat.Prime 97301 := by
  apply CatalanWindow.Lucas.prime_of_cert 97301 2 [2, 2, 5, 5, 7, 139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_97499 : Nat.Prime 97499 := by
  apply CatalanWindow.Lucas.prime_of_cert 97499 2 [2, 29, 41, 41] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_101081 : Nat.Prime 101081 := by
  apply CatalanWindow.Lucas.prime_of_cert 101081 6 [2, 2, 2, 5, 7, 19, 19] (by decide +kernel)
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

private theorem prime_101203 : Nat.Prime 101203 := by
  apply CatalanWindow.Lucas.prime_of_cert 101203 7 [2, 3, 101, 167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_102679 : Nat.Prime 102679 := by
  apply CatalanWindow.Lucas.prime_of_cert 102679 3 [2, 3, 109, 157] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_112643 : Nat.Prime 112643 := by
  apply CatalanWindow.Lucas.prime_of_cert 112643 2 [2, 17, 3313] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3313

private theorem prime_117797 : Nat.Prime 117797 := by
  apply CatalanWindow.Lucas.prime_of_cert 117797 2 [2, 2, 7, 7, 601] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_117877 : Nat.Prime 117877 := by
  apply CatalanWindow.Lucas.prime_of_cert 117877 2 [2, 2, 3, 11, 19, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_120661 : Nat.Prime 120661 := by
  apply CatalanWindow.Lucas.prime_of_cert 120661 2 [2, 2, 3, 5, 2011] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2011

private theorem prime_122173 : Nat.Prime 122173 := by
  apply CatalanWindow.Lucas.prime_of_cert 122173 2 [2, 2, 3, 10181] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_10181

private theorem prime_124793 : Nat.Prime 124793 := by
  apply CatalanWindow.Lucas.prime_of_cert 124793 3 [2, 2, 2, 19, 821] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_124909 : Nat.Prime 124909 := by
  apply CatalanWindow.Lucas.prime_of_cert 124909 18 [2, 2, 3, 7, 1487] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1487

private theorem prime_128747 : Nat.Prime 128747 := by
  apply CatalanWindow.Lucas.prime_of_cert 128747 2 [2, 64373] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_64373

private theorem prime_130241 : Nat.Prime 130241 := by
  apply CatalanWindow.Lucas.prime_of_cert 130241 3 [2, 2, 2, 2, 2, 2, 5, 11, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_131321 : Nat.Prime 131321 := by
  apply CatalanWindow.Lucas.prime_of_cert 131321 3 [2, 2, 2, 5, 7, 7, 67] (by decide +kernel)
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

private theorem prime_134683 : Nat.Prime 134683 := by
  apply CatalanWindow.Lucas.prime_of_cert 134683 5 [2, 3, 22447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_22447

private theorem prime_140977 : Nat.Prime 140977 := by
  apply CatalanWindow.Lucas.prime_of_cert 140977 5 [2, 2, 2, 2, 3, 3, 11, 89] (by decide +kernel)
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
  · norm_num

private theorem prime_141961 : Nat.Prime 141961 := by
  apply CatalanWindow.Lucas.prime_of_cert 141961 31 [2, 2, 2, 3, 5, 7, 13, 13] (by decide +kernel)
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
  · norm_num

private theorem prime_143501 : Nat.Prime 143501 := by
  apply CatalanWindow.Lucas.prime_of_cert 143501 2 [2, 2, 5, 5, 5, 7, 41] (by decide +kernel)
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

private theorem prime_144709 : Nat.Prime 144709 := by
  apply CatalanWindow.Lucas.prime_of_cert 144709 7 [2, 2, 3, 31, 389] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_145549 : Nat.Prime 145549 := by
  apply CatalanWindow.Lucas.prime_of_cert 145549 2 [2, 2, 3, 3, 13, 311] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_149893 : Nat.Prime 149893 := by
  apply CatalanWindow.Lucas.prime_of_cert 149893 2 [2, 2, 3, 12491] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12491

private theorem prime_151027 : Nat.Prime 151027 := by
  apply CatalanWindow.Lucas.prime_of_cert 151027 2 [2, 3, 25171] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_25171

private theorem prime_169327 : Nat.Prime 169327 := by
  apply CatalanWindow.Lucas.prime_of_cert 169327 3 [2, 3, 3, 23, 409] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_172321 : Nat.Prime 172321 := by
  apply CatalanWindow.Lucas.prime_of_cert 172321 13 [2, 2, 2, 2, 2, 3, 5, 359] (by decide +kernel)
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
  · norm_num

private theorem prime_172883 : Nat.Prime 172883 := by
  apply CatalanWindow.Lucas.prime_of_cert 172883 2 [2, 86441] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_86441

private theorem prime_173099 : Nat.Prime 173099 := by
  apply CatalanWindow.Lucas.prime_of_cert 173099 2 [2, 23, 53, 71] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_179057 : Nat.Prime 179057 := by
  apply CatalanWindow.Lucas.prime_of_cert 179057 3 [2, 2, 2, 2, 19, 19, 31] (by decide +kernel)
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

private theorem prime_179203 : Nat.Prime 179203 := by
  apply CatalanWindow.Lucas.prime_of_cert 179203 2 [2, 3, 29867] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_29867

private theorem prime_194813 : Nat.Prime 194813 := by
  apply CatalanWindow.Lucas.prime_of_cert 194813 2 [2, 2, 113, 431] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_194911 : Nat.Prime 194911 := by
  apply CatalanWindow.Lucas.prime_of_cert 194911 6 [2, 3, 5, 73, 89] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_201791 : Nat.Prime 201791 := by
  apply CatalanWindow.Lucas.prime_of_cert 201791 7 [2, 5, 17, 1187] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1187

private theorem prime_202889 : Nat.Prime 202889 := by
  apply CatalanWindow.Lucas.prime_of_cert 202889 3 [2, 2, 2, 7, 3623] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3623

private theorem prime_204427 : Nat.Prime 204427 := by
  apply CatalanWindow.Lucas.prime_of_cert 204427 5 [2, 3, 3, 41, 277] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_205201 : Nat.Prime 205201 := by
  apply CatalanWindow.Lucas.prime_of_cert 205201 14 [2, 2, 2, 2, 3, 3, 3, 5, 5, 19] (by decide +kernel)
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

private theorem prime_207331 : Nat.Prime 207331 := by
  apply CatalanWindow.Lucas.prime_of_cert 207331 2 [2, 3, 5, 6911] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6911

private theorem prime_214373 : Nat.Prime 214373 := by
  apply CatalanWindow.Lucas.prime_of_cert 214373 2 [2, 2, 53593] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_53593

private theorem prime_214399 : Nat.Prime 214399 := by
  apply CatalanWindow.Lucas.prime_of_cert 214399 3 [2, 3, 3, 43, 277] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_218681 : Nat.Prime 218681 := by
  apply CatalanWindow.Lucas.prime_of_cert 218681 13 [2, 2, 2, 5, 7, 11, 71] (by decide +kernel)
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

private theorem prime_218843 : Nat.Prime 218843 := by
  apply CatalanWindow.Lucas.prime_of_cert 218843 2 [2, 13, 19, 443] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_236749 : Nat.Prime 236749 := by
  apply CatalanWindow.Lucas.prime_of_cert 236749 2 [2, 2, 3, 109, 181] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_247601 : Nat.Prime 247601 := by
  apply CatalanWindow.Lucas.prime_of_cert 247601 3 [2, 2, 2, 2, 5, 5, 619] (by decide +kernel)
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

private theorem prime_248813 : Nat.Prime 248813 := by
  apply CatalanWindow.Lucas.prime_of_cert 248813 2 [2, 2, 17, 3659] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3659

private theorem prime_257867 : Nat.Prime 257867 := by
  apply CatalanWindow.Lucas.prime_of_cert 257867 2 [2, 7, 113, 163] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_260483 : Nat.Prime 260483 := by
  apply CatalanWindow.Lucas.prime_of_cert 260483 2 [2, 130241] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_130241

private theorem prime_262231 : Nat.Prime 262231 := by
  apply CatalanWindow.Lucas.prime_of_cert 262231 12 [2, 3, 5, 8741] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8741

private theorem prime_273551 : Nat.Prime 273551 := by
  apply CatalanWindow.Lucas.prime_of_cert 273551 11 [2, 5, 5, 5471] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5471

private theorem prime_298583 : Nat.Prime 298583 := by
  apply CatalanWindow.Lucas.prime_of_cert 298583 5 [2, 337, 443] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_301907 : Nat.Prime 301907 := by
  apply CatalanWindow.Lucas.prime_of_cert 301907 2 [2, 11, 13723] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_13723

private theorem prime_302429 : Nat.Prime 302429 := by
  apply CatalanWindow.Lucas.prime_of_cert 302429 2 [2, 2, 7, 7, 1543] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1543

private theorem prime_307129 : Nat.Prime 307129 := by
  apply CatalanWindow.Lucas.prime_of_cert 307129 31 [2, 2, 2, 3, 67, 191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_312709 : Nat.Prime 312709 := by
  apply CatalanWindow.Lucas.prime_of_cert 312709 7 [2, 2, 3, 11, 23, 103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_327409 : Nat.Prime 327409 := by
  apply CatalanWindow.Lucas.prime_of_cert 327409 7 [2, 2, 2, 2, 3, 19, 359] (by decide +kernel)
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

private theorem prime_329293 : Nat.Prime 329293 := by
  apply CatalanWindow.Lucas.prime_of_cert 329293 5 [2, 2, 3, 3, 3, 3049] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3049

private theorem prime_349831 : Nat.Prime 349831 := by
  apply CatalanWindow.Lucas.prime_of_cert 349831 6 [2, 3, 3, 5, 13, 13, 23] (by decide +kernel)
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

private theorem prime_352867 : Nat.Prime 352867 := by
  apply CatalanWindow.Lucas.prime_of_cert 352867 2 [2, 3, 23, 2557] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2557

private theorem prime_403391 : Nat.Prime 403391 := by
  apply CatalanWindow.Lucas.prime_of_cert 403391 7 [2, 5, 13, 29, 107] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_406817 : Nat.Prime 406817 := by
  apply CatalanWindow.Lucas.prime_of_cert 406817 3 [2, 2, 2, 2, 2, 12713] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12713

private theorem prime_408431 : Nat.Prime 408431 := by
  apply CatalanWindow.Lucas.prime_of_cert 408431 7 [2, 5, 11, 47, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_410617 : Nat.Prime 410617 := by
  apply CatalanWindow.Lucas.prime_of_cert 410617 5 [2, 2, 2, 3, 3, 3, 1901] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1901

private theorem prime_413737 : Nat.Prime 413737 := by
  apply CatalanWindow.Lucas.prime_of_cert 413737 5 [2, 2, 2, 3, 17239] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_17239

private theorem prime_413951 : Nat.Prime 413951 := by
  apply CatalanWindow.Lucas.prime_of_cert 413951 13 [2, 5, 5, 17, 487] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_430511 : Nat.Prime 430511 := by
  apply CatalanWindow.Lucas.prime_of_cert 430511 7 [2, 5, 43051] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_43051

private theorem prime_441913 : Nat.Prime 441913 := by
  apply CatalanWindow.Lucas.prime_of_cert 441913 5 [2, 2, 2, 3, 18413] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_18413

private theorem prime_443869 : Nat.Prime 443869 := by
  apply CatalanWindow.Lucas.prime_of_cert 443869 2 [2, 2, 3, 47, 787] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_454219 : Nat.Prime 454219 := by
  apply CatalanWindow.Lucas.prime_of_cert 454219 2 [2, 3, 75703] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_75703

private theorem prime_460403 : Nat.Prime 460403 := by
  apply CatalanWindow.Lucas.prime_of_cert 460403 2 [2, 211, 1091] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1091

private theorem prime_460721 : Nat.Prime 460721 := by
  apply CatalanWindow.Lucas.prime_of_cert 460721 3 [2, 2, 2, 2, 5, 13, 443] (by decide +kernel)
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

private theorem prime_473471 : Nat.Prime 473471 := by
  apply CatalanWindow.Lucas.prime_of_cert 473471 11 [2, 5, 113, 419] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_489061 : Nat.Prime 489061 := by
  apply CatalanWindow.Lucas.prime_of_cert 489061 17 [2, 2, 3, 3, 5, 11, 13, 19] (by decide +kernel)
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
  · norm_num

private theorem prime_492763 : Nat.Prime 492763 := by
  apply CatalanWindow.Lucas.prime_of_cert 492763 2 [2, 3, 17, 4831] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4831

private theorem prime_495559 : Nat.Prime 495559 := by
  apply CatalanWindow.Lucas.prime_of_cert 495559 3 [2, 3, 3, 3, 3, 7, 19, 23] (by decide +kernel)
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
  · norm_num

private theorem prime_506731 : Nat.Prime 506731 := by
  apply CatalanWindow.Lucas.prime_of_cert 506731 12 [2, 3, 5, 7, 19, 127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_510907 : Nat.Prime 510907 := by
  apply CatalanWindow.Lucas.prime_of_cert 510907 3 [2, 3, 11, 7741] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7741

private theorem prime_553517 : Nat.Prime 553517 := by
  apply CatalanWindow.Lucas.prime_of_cert 553517 2 [2, 2, 71, 1949] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1949

private theorem prime_583909 : Nat.Prime 583909 := by
  apply CatalanWindow.Lucas.prime_of_cert 583909 2 [2, 2, 3, 13, 19, 197] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_594403 : Nat.Prime 594403 := by
  apply CatalanWindow.Lucas.prime_of_cert 594403 5 [2, 3, 157, 631] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_599479 : Nat.Prime 599479 := by
  apply CatalanWindow.Lucas.prime_of_cert 599479 6 [2, 3, 11, 31, 293] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_635471 : Nat.Prime 635471 := by
  apply CatalanWindow.Lucas.prime_of_cert 635471 14 [2, 5, 11, 53, 109] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_674017 : Nat.Prime 674017 := by
  apply CatalanWindow.Lucas.prime_of_cert 674017 5 [2, 2, 2, 2, 2, 3, 7, 17, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_680263 : Nat.Prime 680263 := by
  apply CatalanWindow.Lucas.prime_of_cert 680263 3 [2, 3, 11, 11, 937] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_707671 : Nat.Prime 707671 := by
  apply CatalanWindow.Lucas.prime_of_cert 707671 3 [2, 3, 3, 3, 5, 2621] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2621

private theorem prime_735311 : Nat.Prime 735311 := by
  apply CatalanWindow.Lucas.prime_of_cert 735311 11 [2, 5, 23, 23, 139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_751823 : Nat.Prime 751823 := by
  apply CatalanWindow.Lucas.prime_of_cert 751823 5 [2, 199, 1889] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1889

private theorem prime_760553 : Nat.Prime 760553 := by
  apply CatalanWindow.Lucas.prime_of_cert 760553 3 [2, 2, 2, 13, 71, 103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_762121 : Nat.Prime 762121 := by
  apply CatalanWindow.Lucas.prime_of_cert 762121 7 [2, 2, 2, 3, 3, 5, 29, 73] (by decide +kernel)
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
  · norm_num

private theorem prime_776921 : Nat.Prime 776921 := by
  apply CatalanWindow.Lucas.prime_of_cert 776921 3 [2, 2, 2, 5, 19423] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_19423

private theorem prime_778409 : Nat.Prime 778409 := by
  apply CatalanWindow.Lucas.prime_of_cert 778409 3 [2, 2, 2, 97301] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_97301

private theorem prime_781531 : Nat.Prime 781531 := by
  apply CatalanWindow.Lucas.prime_of_cert 781531 2 [2, 3, 5, 109, 239] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_817709 : Nat.Prime 817709 := by
  apply CatalanWindow.Lucas.prime_of_cert 817709 2 [2, 2, 204427] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_204427

private theorem prime_819491 : Nat.Prime 819491 := by
  apply CatalanWindow.Lucas.prime_of_cert 819491 21 [2, 5, 7, 23, 509] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_827903 : Nat.Prime 827903 := by
  apply CatalanWindow.Lucas.prime_of_cert 827903 5 [2, 413951] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_413951

private theorem prime_845863 : Nat.Prime 845863 := by
  apply CatalanWindow.Lucas.prime_of_cert 845863 5 [2, 3, 140977] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_140977

private theorem prime_864379 : Nat.Prime 864379 := by
  apply CatalanWindow.Lucas.prime_of_cert 864379 10 [2, 3, 3, 3, 16007] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_16007

private theorem prime_885551 : Nat.Prime 885551 := by
  apply CatalanWindow.Lucas.prime_of_cert 885551 7 [2, 5, 5, 89, 199] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_885977 : Nat.Prime 885977 := by
  apply CatalanWindow.Lucas.prime_of_cert 885977 3 [2, 2, 2, 7, 13, 1217] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1217

private theorem prime_891829 : Nat.Prime 891829 := by
  apply CatalanWindow.Lucas.prime_of_cert 891829 2 [2, 2, 3, 3, 7, 3539] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3539

private theorem prime_894427 : Nat.Prime 894427 := by
  apply CatalanWindow.Lucas.prime_of_cert 894427 2 [2, 3, 13, 11467] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11467

private theorem prime_896299 : Nat.Prime 896299 := by
  apply CatalanWindow.Lucas.prime_of_cert 896299 2 [2, 3, 13, 11491] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11491

private theorem prime_908741 : Nat.Prime 908741 := by
  apply CatalanWindow.Lucas.prime_of_cert 908741 2 [2, 2, 5, 7, 6491] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6491

private theorem prime_921889 : Nat.Prime 921889 := by
  apply CatalanWindow.Lucas.prime_of_cert 921889 26 [2, 2, 2, 2, 2, 3, 3, 3, 11, 97] (by decide +kernel)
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

private theorem prime_923147 : Nat.Prime 923147 := by
  apply CatalanWindow.Lucas.prime_of_cert 923147 2 [2, 7, 233, 283] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_946997 : Nat.Prime 946997 := by
  apply CatalanWindow.Lucas.prime_of_cert 946997 2 [2, 2, 236749] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_236749

private theorem prime_965611 : Nat.Prime 965611 := by
  apply CatalanWindow.Lucas.prime_of_cert 965611 10 [2, 3, 3, 5, 10729] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_10729

private theorem prime_966659 : Nat.Prime 966659 := by
  apply CatalanWindow.Lucas.prime_of_cert 966659 2 [2, 7, 11, 6277] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6277

private theorem prime_1003679 : Nat.Prime 1003679 := by
  apply CatalanWindow.Lucas.prime_of_cert 1003679 19 [2, 13, 38603] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_38603

private theorem prime_1012031 : Nat.Prime 1012031 := by
  apply CatalanWindow.Lucas.prime_of_cert 1012031 11 [2, 5, 101203] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_101203

private theorem prime_1012463 : Nat.Prime 1012463 := by
  apply CatalanWindow.Lucas.prime_of_cert 1012463 5 [2, 11, 46021] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_46021

private theorem prime_1030429 : Nat.Prime 1030429 := by
  apply CatalanWindow.Lucas.prime_of_cert 1030429 6 [2, 2, 3, 3, 3, 7, 29, 47] (by decide +kernel)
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
  · norm_num

private theorem prime_1079339 : Nat.Prime 1079339 := by
  apply CatalanWindow.Lucas.prime_of_cert 1079339 2 [2, 13, 41513] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_41513

private theorem prime_1089191 : Nat.Prime 1089191 := by
  apply CatalanWindow.Lucas.prime_of_cert 1089191 11 [2, 5, 17, 43, 149] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1183123 : Nat.Prime 1183123 := by
  apply CatalanWindow.Lucas.prime_of_cert 1183123 3 [2, 3, 3, 65729] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_65729

private theorem prime_1287731 : Nat.Prime 1287731 := by
  apply CatalanWindow.Lucas.prime_of_cert 1287731 6 [2, 5, 131, 983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_1438831 : Nat.Prime 1438831 := by
  apply CatalanWindow.Lucas.prime_of_cert 1438831 3 [2, 3, 3, 3, 5, 73, 73] (by decide +kernel)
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

private theorem prime_1455781 : Nat.Prime 1455781 := by
  apply CatalanWindow.Lucas.prime_of_cert 1455781 6 [2, 2, 3, 5, 19, 1277] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1277

private theorem prime_1583521 : Nat.Prime 1583521 := by
  apply CatalanWindow.Lucas.prime_of_cert 1583521 17 [2, 2, 2, 2, 2, 3, 5, 3299] (by decide +kernel)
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
  · exact prime_3299

private theorem prime_1722013 : Nat.Prime 1722013 := by
  apply CatalanWindow.Lucas.prime_of_cert 1722013 2 [2, 2, 3, 143501] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_143501

private theorem prime_1821371 : Nat.Prime 1821371 := by
  apply CatalanWindow.Lucas.prime_of_cert 1821371 2 [2, 5, 23, 7919] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7919

private theorem prime_1979353 : Nat.Prime 1979353 := by
  apply CatalanWindow.Lucas.prime_of_cert 1979353 5 [2, 2, 2, 3, 3, 37, 743] (by decide +kernel)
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

private theorem prime_2024063 : Nat.Prime 2024063 := by
  apply CatalanWindow.Lucas.prime_of_cert 2024063 5 [2, 1012031] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_1012031

private theorem prime_2047141 : Nat.Prime 2047141 := by
  apply CatalanWindow.Lucas.prime_of_cert 2047141 10 [2, 2, 3, 3, 3, 5, 17, 223] (by decide +kernel)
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
  · norm_num

private theorem prime_2100031 : Nat.Prime 2100031 := by
  apply CatalanWindow.Lucas.prime_of_cert 2100031 6 [2, 3, 5, 70001] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_70001

private theorem prime_2107247 : Nat.Prime 2107247 := by
  apply CatalanWindow.Lucas.prime_of_cert 2107247 5 [2, 79, 13337] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_13337

private theorem prime_2148907 : Nat.Prime 2148907 := by
  apply CatalanWindow.Lucas.prime_of_cert 2148907 2 [2, 3, 557, 643] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2178383 : Nat.Prime 2178383 := by
  apply CatalanWindow.Lucas.prime_of_cert 2178383 5 [2, 1089191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_1089191

private theorem prime_2300651 : Nat.Prime 2300651 := by
  apply CatalanWindow.Lucas.prime_of_cert 2300651 2 [2, 5, 5, 11, 47, 89] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2310871 : Nat.Prime 2310871 := by
  apply CatalanWindow.Lucas.prime_of_cert 2310871 3 [2, 3, 5, 77029] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_77029

private theorem prime_2318957 : Nat.Prime 2318957 := by
  apply CatalanWindow.Lucas.prime_of_cert 2318957 2 [2, 2, 29, 19991] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_19991

private theorem prime_2339107 : Nat.Prime 2339107 := by
  apply CatalanWindow.Lucas.prime_of_cert 2339107 5 [2, 3, 7, 11, 61, 83] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2362981 : Nat.Prime 2362981 := by
  apply CatalanWindow.Lucas.prime_of_cert 2362981 2 [2, 2, 3, 5, 39383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_39383

private theorem prime_2388983 : Nat.Prime 2388983 := by
  apply CatalanWindow.Lucas.prime_of_cert 2388983 5 [2, 103, 11597] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_11597

private theorem prime_2629943 : Nat.Prime 2629943 := by
  apply CatalanWindow.Lucas.prime_of_cert 2629943 5 [2, 7, 19, 9887] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_9887

private theorem prime_2637707 : Nat.Prime 2637707 := by
  apply CatalanWindow.Lucas.prime_of_cert 2637707 2 [2, 43, 30671] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_30671

private theorem prime_2648533 : Nat.Prime 2648533 := by
  apply CatalanWindow.Lucas.prime_of_cert 2648533 2 [2, 2, 3, 17, 12983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12983

private theorem prime_2653333 : Nat.Prime 2653333 := by
  apply CatalanWindow.Lucas.prime_of_cert 2653333 2 [2, 2, 3, 11, 20101] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_20101

private theorem prime_2721053 : Nat.Prime 2721053 := by
  apply CatalanWindow.Lucas.prime_of_cert 2721053 2 [2, 2, 680263] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_680263

private theorem prime_2856001 : Nat.Prime 2856001 := by
  apply CatalanWindow.Lucas.prime_of_cert 2856001 13 [2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 7, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem prime_2914693 : Nat.Prime 2914693 := by
  apply CatalanWindow.Lucas.prime_of_cert 2914693 6 [2, 2, 3, 11, 71, 311] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2963027 : Nat.Prime 2963027 := by
  apply CatalanWindow.Lucas.prime_of_cert 2963027 2 [2, 11, 134683] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_134683

private theorem prime_3227129 : Nat.Prime 3227129 := by
  apply CatalanWindow.Lucas.prime_of_cert 3227129 3 [2, 2, 2, 403391] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_403391

private theorem prime_3384973 : Nat.Prime 3384973 := by
  apply CatalanWindow.Lucas.prime_of_cert 3384973 2 [2, 2, 3, 3, 17, 5531] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5531

private theorem prime_3526283 : Nat.Prime 3526283 := by
  apply CatalanWindow.Lucas.prime_of_cert 3526283 2 [2, 127, 13883] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_13883

private theorem prime_4289111 : Nat.Prime 4289111 := by
  apply CatalanWindow.Lucas.prime_of_cert 4289111 13 [2, 5, 7, 71, 863] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4327489 : Nat.Prime 4327489 := by
  apply CatalanWindow.Lucas.prime_of_cert 4327489 7 [2, 2, 2, 2, 2, 2, 3, 3, 11, 683] (by decide +kernel)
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

private theorem prime_4408769 : Nat.Prime 4408769 := by
  apply CatalanWindow.Lucas.prime_of_cert 4408769 3 [2, 2, 2, 2, 2, 2, 7, 13, 757] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_4419131 : Nat.Prime 4419131 := by
  apply CatalanWindow.Lucas.prime_of_cert 4419131 2 [2, 5, 441913] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_441913

private theorem prime_4527469 : Nat.Prime 4527469 := by
  apply CatalanWindow.Lucas.prime_of_cert 4527469 6 [2, 2, 3, 3, 3, 11, 37, 103] (by decide +kernel)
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
  · norm_num

private theorem prime_4614937 : Nat.Prime 4614937 := by
  apply CatalanWindow.Lucas.prime_of_cert 4614937 5 [2, 2, 2, 3, 37, 5197] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5197

private theorem prime_5157419 : Nat.Prime 5157419 := by
  apply CatalanWindow.Lucas.prime_of_cert 5157419 2 [2, 7, 29, 12703] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12703

private theorem prime_5213357 : Nat.Prime 5213357 := by
  apply CatalanWindow.Lucas.prime_of_cert 5213357 2 [2, 2, 17, 76667] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_76667

private theorem prime_5494649 : Nat.Prime 5494649 := by
  apply CatalanWindow.Lucas.prime_of_cert 5494649 3 [2, 2, 2, 19, 37, 977] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_5695853 : Nat.Prime 5695853 := by
  apply CatalanWindow.Lucas.prime_of_cert 5695853 2 [2, 2, 173, 8231] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8231

private theorem prime_5946709 : Nat.Prime 5946709 := by
  apply CatalanWindow.Lucas.prime_of_cert 5946709 2 [2, 2, 3, 495559] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_495559

private theorem prime_5951987 : Nat.Prime 5951987 := by
  apply CatalanWindow.Lucas.prime_of_cert 5951987 2 [2, 23, 47, 2753] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2753

private theorem prime_6328099 : Nat.Prime 6328099 := by
  apply CatalanWindow.Lucas.prime_of_cert 6328099 2 [2, 3, 3, 3, 7, 16741] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_16741

private theorem prime_6820367 : Nat.Prime 6820367 := by
  apply CatalanWindow.Lucas.prime_of_cert 6820367 5 [2, 7, 17, 28657] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_28657

private theorem prime_6954733 : Nat.Prime 6954733 := by
  apply CatalanWindow.Lucas.prime_of_cert 6954733 5 [2, 2, 3, 3, 61, 3167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3167

private theorem prime_7269929 : Nat.Prime 7269929 := by
  apply CatalanWindow.Lucas.prime_of_cert 7269929 3 [2, 2, 2, 908741] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_908741

private theorem prime_7289741 : Nat.Prime 7289741 := by
  apply CatalanWindow.Lucas.prime_of_cert 7289741 2 [2, 2, 5, 37, 9851] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_9851

private theorem prime_7903033 : Nat.Prime 7903033 := by
  apply CatalanWindow.Lucas.prime_of_cert 7903033 7 [2, 2, 2, 3, 329293] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_329293

private theorem prime_8059061 : Nat.Prime 8059061 := by
  apply CatalanWindow.Lucas.prime_of_cert 8059061 2 [2, 2, 5, 43, 9371] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_9371

private theorem prime_8467601 : Nat.Prime 8467601 := by
  apply CatalanWindow.Lucas.prime_of_cert 8467601 3 [2, 2, 2, 2, 5, 5, 21169] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_21169

private theorem prime_8578223 : Nat.Prime 8578223 := by
  apply CatalanWindow.Lucas.prime_of_cert 8578223 5 [2, 4289111] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_4289111

private theorem prime_8916233 : Nat.Prime 8916233 := by
  apply CatalanWindow.Lucas.prime_of_cert 8916233 3 [2, 2, 2, 13, 85733] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_85733

private theorem prime_8930123 : Nat.Prime 8930123 := by
  apply CatalanWindow.Lucas.prime_of_cert 8930123 2 [2, 59, 75679] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_75679

private theorem prime_9501127 : Nat.Prime 9501127 := by
  apply CatalanWindow.Lucas.prime_of_cert 9501127 3 [2, 3, 1583521] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1583521

private theorem prime_9740651 : Nat.Prime 9740651 := by
  apply CatalanWindow.Lucas.prime_of_cert 9740651 2 [2, 5, 5, 194813] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_194813

private theorem prime_10111417 : Nat.Prime 10111417 := by
  apply CatalanWindow.Lucas.prime_of_cert 10111417 10 [2, 2, 2, 3, 7, 139, 433] (by decide +kernel)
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

private theorem prime_10339261 : Nat.Prime 10339261 := by
  apply CatalanWindow.Lucas.prime_of_cert 10339261 6 [2, 2, 3, 5, 172321] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_172321

private theorem prime_10346459 : Nat.Prime 10346459 := by
  apply CatalanWindow.Lucas.prime_of_cert 10346459 2 [2, 23, 37, 6079] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6079

private theorem prime_10610779 : Nat.Prime 10610779 := by
  apply CatalanWindow.Lucas.prime_of_cert 10610779 3 [2, 3, 19, 93077] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_93077

private theorem prime_10813729 : Nat.Prime 10813729 := by
  apply CatalanWindow.Lucas.prime_of_cert 10813729 7 [2, 2, 2, 2, 2, 3, 112643] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_112643

private theorem prime_10901257 : Nat.Prime 10901257 := by
  apply CatalanWindow.Lucas.prime_of_cert 10901257 7 [2, 2, 2, 3, 454219] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_454219

private theorem prime_11319311 : Nat.Prime 11319311 := by
  apply CatalanWindow.Lucas.prime_of_cert 11319311 11 [2, 5, 853, 1327] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1327

private theorem prime_11376047 : Nat.Prime 11376047 := by
  apply CatalanWindow.Lucas.prime_of_cert 11376047 5 [2, 11, 71, 7283] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7283

private theorem prime_11461577 : Nat.Prime 11461577 := by
  apply CatalanWindow.Lucas.prime_of_cert 11461577 3 [2, 2, 2, 7, 59, 3469] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3469

private theorem prime_11675929 : Nat.Prime 11675929 := by
  apply CatalanWindow.Lucas.prime_of_cert 11675929 7 [2, 2, 2, 3, 11, 47, 941] (by decide +kernel)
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

private theorem prime_11969017 : Nat.Prime 11969017 := by
  apply CatalanWindow.Lucas.prime_of_cert 11969017 15 [2, 2, 2, 3, 23, 21683] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_21683

private theorem prime_12702119 : Nat.Prime 12702119 := by
  apply CatalanWindow.Lucas.prime_of_cert 12702119 19 [2, 11, 13, 23, 1931] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1931

private theorem prime_12766393 : Nat.Prime 12766393 := by
  apply CatalanWindow.Lucas.prime_of_cert 12766393 7 [2, 2, 2, 3, 3, 281, 631] (by decide +kernel)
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

private theorem prime_15284881 : Nat.Prime 15284881 := by
  apply CatalanWindow.Lucas.prime_of_cert 15284881 17 [2, 2, 2, 2, 3, 3, 5, 13, 23, 71] (by decide +kernel)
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

private theorem prime_16139329 : Nat.Prime 16139329 := by
  apply CatalanWindow.Lucas.prime_of_cert 16139329 11 [2, 2, 2, 2, 2, 2, 3, 84059] (by decide +kernel)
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
  · exact prime_84059

private theorem prime_17172823 : Nat.Prime 17172823 := by
  apply CatalanWindow.Lucas.prime_of_cert 17172823 3 [2, 3, 17, 31, 5431] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5431

private theorem prime_18665789 : Nat.Prime 18665789 := by
  apply CatalanWindow.Lucas.prime_of_cert 18665789 2 [2, 2, 23, 202889] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_202889

private theorem prime_20000689 : Nat.Prime 20000689 := by
  apply CatalanWindow.Lucas.prime_of_cert 20000689 13 [2, 2, 2, 2, 3, 269, 1549] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1549

private theorem prime_20030383 : Nat.Prime 20030383 := by
  apply CatalanWindow.Lucas.prime_of_cert 20030383 6 [2, 3, 3, 3, 59, 6287] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6287

private theorem prime_21018287 : Nat.Prime 21018287 := by
  apply CatalanWindow.Lucas.prime_of_cert 21018287 5 [2, 167, 62929] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_62929

private theorem prime_21157699 : Nat.Prime 21157699 := by
  apply CatalanWindow.Lucas.prime_of_cert 21157699 2 [2, 3, 3526283] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3526283

private theorem prime_22152919 : Nat.Prime 22152919 := by
  apply CatalanWindow.Lucas.prime_of_cert 22152919 3 [2, 3, 1847, 1999] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1847
  · exact prime_1999

private theorem prime_22282289 : Nat.Prime 22282289 := by
  apply CatalanWindow.Lucas.prime_of_cert 22282289 6 [2, 2, 2, 2, 7, 19, 37, 283] (by decide +kernel)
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
  · norm_num

private theorem prime_23786837 : Nat.Prime 23786837 := by
  apply CatalanWindow.Lucas.prime_of_cert 23786837 2 [2, 2, 5946709] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_5946709

private theorem prime_26023799 : Nat.Prime 26023799 := by
  apply CatalanWindow.Lucas.prime_of_cert 26023799 7 [2, 317, 41047] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_41047

private theorem prime_26487997 : Nat.Prime 26487997 := by
  apply CatalanWindow.Lucas.prime_of_cert 26487997 2 [2, 2, 3, 23, 95971] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_95971

private theorem prime_26566531 : Nat.Prime 26566531 := by
  apply CatalanWindow.Lucas.prime_of_cert 26566531 3 [2, 3, 5, 885551] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_885551

private theorem prime_30108613 : Nat.Prime 30108613 := by
  apply CatalanWindow.Lucas.prime_of_cert 30108613 2 [2, 2, 3, 29, 241, 359] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_36011189 : Nat.Prime 36011189 := by
  apply CatalanWindow.Lucas.prime_of_cert 36011189 2 [2, 2, 823, 10939] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_10939

private theorem prime_39113693 : Nat.Prime 39113693 := by
  apply CatalanWindow.Lucas.prime_of_cert 39113693 3 [2, 2, 29, 31, 73, 149] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_39874399 : Nat.Prime 39874399 := by
  apply CatalanWindow.Lucas.prime_of_cert 39874399 3 [2, 3, 137, 179, 271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_40481261 : Nat.Prime 40481261 := by
  apply CatalanWindow.Lucas.prime_of_cert 40481261 2 [2, 2, 5, 2024063] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2024063

private theorem prime_41706857 : Nat.Prime 41706857 := by
  apply CatalanWindow.Lucas.prime_of_cert 41706857 3 [2, 2, 2, 5213357] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5213357

private theorem prime_42749701 : Nat.Prime 42749701 := by
  apply CatalanWindow.Lucas.prime_of_cert 42749701 2 [2, 2, 3, 5, 5, 7, 20357] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_20357

private theorem prime_49549217 : Nat.Prime 49549217 := by
  apply CatalanWindow.Lucas.prime_of_cert 49549217 3 [2, 2, 2, 2, 2, 37, 41849] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_41849

private theorem prime_51913009 : Nat.Prime 51913009 := by
  apply CatalanWindow.Lucas.prime_of_cert 51913009 13 [2, 2, 2, 2, 3, 3, 3, 7, 17167] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_17167

private theorem prime_52047599 : Nat.Prime 52047599 := by
  apply CatalanWindow.Lucas.prime_of_cert 52047599 7 [2, 26023799] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_26023799

private theorem prime_55654969 : Nat.Prime 55654969 := by
  apply CatalanWindow.Lucas.prime_of_cert 55654969 7 [2, 2, 2, 3, 2318957] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2318957

private theorem prime_65463337 : Nat.Prime 65463337 := by
  apply CatalanWindow.Lucas.prime_of_cert 65463337 5 [2, 2, 2, 3, 3, 3, 23, 13177] (by decide +kernel)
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
  · exact prime_13177

private theorem prime_67590701 : Nat.Prime 67590701 := by
  apply CatalanWindow.Lucas.prime_of_cert 67590701 2 [2, 2, 5, 5, 47, 73, 197] (by decide +kernel)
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

private theorem prime_75594899 : Nat.Prime 75594899 := by
  apply CatalanWindow.Lucas.prime_of_cert 75594899 2 [2, 41, 921889] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_921889

private theorem prime_75797179 : Nat.Prime 75797179 := by
  apply CatalanWindow.Lucas.prime_of_cert 75797179 2 [2, 3, 2693, 4691] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2693
  · exact prime_4691

private theorem prime_79259153 : Nat.Prime 79259153 := by
  apply CatalanWindow.Lucas.prime_of_cert 79259153 3 [2, 2, 2, 2, 7, 707671] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_707671

private theorem prime_80453677 : Nat.Prime 80453677 := by
  apply CatalanWindow.Lucas.prime_of_cert 80453677 2 [2, 2, 3, 19, 352867] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_352867

private theorem prime_81697883 : Nat.Prime 81697883 := by
  apply CatalanWindow.Lucas.prime_of_cert 81697883 2 [2, 7, 163, 35801] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_35801

private theorem prime_89774857 : Nat.Prime 89774857 := by
  apply CatalanWindow.Lucas.prime_of_cert 89774857 10 [2, 2, 2, 3, 3, 449, 2777] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2777

private theorem prime_95700439 : Nat.Prime 95700439 := by
  apply CatalanWindow.Lucas.prime_of_cert 95700439 6 [2, 3, 3, 419, 12689] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12689

private theorem prime_99714079 : Nat.Prime 99714079 := by
  apply CatalanWindow.Lucas.prime_of_cert 99714079 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 149] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem prime_103082563 : Nat.Prime 103082563 := by
  apply CatalanWindow.Lucas.prime_of_cert 103082563 2 [2, 3, 3, 11, 11, 19, 47, 53] (by decide +kernel)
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
  · norm_num

private theorem prime_103770083 : Nat.Prime 103770083 := by
  apply CatalanWindow.Lucas.prime_of_cert 103770083 2 [2, 13, 31, 128747] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_128747

private theorem prime_106760713 : Nat.Prime 106760713 := by
  apply CatalanWindow.Lucas.prime_of_cert 106760713 7 [2, 2, 2, 3, 71, 62653] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_62653

private theorem prime_106918859 : Nat.Prime 106918859 := by
  apply CatalanWindow.Lucas.prime_of_cert 106918859 2 [2, 23, 1237, 1879] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1237
  · exact prime_1879

private theorem prime_111300799 : Nat.Prime 111300799 := by
  apply CatalanWindow.Lucas.prime_of_cert 111300799 3 [2, 3, 7, 1327, 1997] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1327
  · exact prime_1997

private theorem prime_116545573 : Nat.Prime 116545573 := by
  apply CatalanWindow.Lucas.prime_of_cert 116545573 5 [2, 2, 3, 3, 11, 13, 22639] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_22639

private theorem prime_127191517 : Nat.Prime 127191517 := by
  apply CatalanWindow.Lucas.prime_of_cert 127191517 2 [2, 2, 3, 127, 83459] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_83459

private theorem prime_133062011 : Nat.Prime 133062011 := by
  apply CatalanWindow.Lucas.prime_of_cert 133062011 2 [2, 5, 919, 14479] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_14479

private theorem prime_139137743 : Nat.Prime 139137743 := by
  apply CatalanWindow.Lucas.prime_of_cert 139137743 5 [2, 151, 460721] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_460721

private theorem prime_139693943 : Nat.Prime 139693943 := by
  apply CatalanWindow.Lucas.prime_of_cert 139693943 5 [2, 691, 101081] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_101081

private theorem prime_150415477 : Nat.Prime 150415477 := by
  apply CatalanWindow.Lucas.prime_of_cert 150415477 2 [2, 2, 3, 19, 409, 1613] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1613

private theorem prime_150423491 : Nat.Prime 150423491 := by
  apply CatalanWindow.Lucas.prime_of_cert 150423491 7 [2, 5, 7, 2148907] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2148907

private theorem prime_151189799 : Nat.Prime 151189799 := by
  apply CatalanWindow.Lucas.prime_of_cert 151189799 13 [2, 75594899] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_75594899

private theorem prime_153729293 : Nat.Prime 153729293 := by
  apply CatalanWindow.Lucas.prime_of_cert 153729293 2 [2, 2, 47, 817709] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_817709

private theorem prime_154481291 : Nat.Prime 154481291 := by
  apply CatalanWindow.Lucas.prime_of_cert 154481291 2 [2, 5, 37, 359, 1163] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1163

private theorem prime_159088717 : Nat.Prime 159088717 := by
  apply CatalanWindow.Lucas.prime_of_cert 159088717 2 [2, 2, 3, 3, 4419131] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4419131

private theorem prime_161446613 : Nat.Prime 161446613 := by
  apply CatalanWindow.Lucas.prime_of_cert 161446613 2 [2, 2, 79, 510907] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_510907

private theorem prime_163026319 : Nat.Prime 163026319 := by
  apply CatalanWindow.Lucas.prime_of_cert 163026319 6 [2, 3, 7, 13, 298583] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_298583

private theorem prime_166166461 : Nat.Prime 166166461 := by
  apply CatalanWindow.Lucas.prime_of_cert 166166461 6 [2, 2, 3, 3, 5, 923147] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_923147

private theorem prime_171564461 : Nat.Prime 171564461 := by
  apply CatalanWindow.Lucas.prime_of_cert 171564461 2 [2, 2, 5, 8578223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8578223

private theorem prime_176896763 : Nat.Prime 176896763 := by
  apply CatalanWindow.Lucas.prime_of_cert 176896763 2 [2, 7, 7, 7, 257867] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_257867

private theorem prime_186879037 : Nat.Prime 186879037 := by
  apply CatalanWindow.Lucas.prime_of_cert 186879037 5 [2, 2, 3, 31, 97, 5179] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5179

private theorem prime_191069009 : Nat.Prime 191069009 := by
  apply CatalanWindow.Lucas.prime_of_cert 191069009 3 [2, 2, 2, 2, 13, 367, 2503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2503

private theorem prime_193627741 : Nat.Prime 193627741 := by
  apply CatalanWindow.Lucas.prime_of_cert 193627741 10 [2, 2, 3, 5, 3227129] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3227129

private theorem prime_193974899 : Nat.Prime 193974899 := by
  apply CatalanWindow.Lucas.prime_of_cert 193974899 2 [2, 13, 349, 21377] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_21377

private theorem prime_199411049 : Nat.Prime 199411049 := by
  apply CatalanWindow.Lucas.prime_of_cert 199411049 3 [2, 2, 2, 97, 313, 821] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_205420583 : Nat.Prime 205420583 := by
  apply CatalanWindow.Lucas.prime_of_cert 205420583 5 [2, 1637, 62743] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime_1637
  · exact prime_62743

private theorem prime_258054817 : Nat.Prime 258054817 := by
  apply CatalanWindow.Lucas.prime_of_cert 258054817 5 [2, 2, 2, 2, 2, 3, 47, 57193] (by decide +kernel)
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
  · exact prime_57193

private theorem prime_283661761 : Nat.Prime 283661761 := by
  apply CatalanWindow.Lucas.prime_of_cert 283661761 14 [2, 2, 2, 2, 2, 2, 3, 5, 23, 29, 443] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem prime_285017497 : Nat.Prime 285017497 := by
  apply CatalanWindow.Lucas.prime_of_cert 285017497 5 [2, 2, 2, 3, 1049, 11321] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1049
  · exact prime_11321

private theorem prime_285033811 : Nat.Prime 285033811 := by
  apply CatalanWindow.Lucas.prime_of_cert 285033811 2 [2, 3, 5, 9501127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_9501127

private theorem prime_295160911 : Nat.Prime 295160911 := by
  apply CatalanWindow.Lucas.prime_of_cert 295160911 6 [2, 3, 5, 11, 894427] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_894427

private theorem prime_317107309 : Nat.Prime 317107309 := by
  apply CatalanWindow.Lucas.prime_of_cert 317107309 10 [2, 2, 3, 7, 31, 47, 2591] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2591

private theorem prime_322429787 : Nat.Prime 322429787 := by
  apply CatalanWindow.Lucas.prime_of_cert 322429787 2 [2, 7, 17, 17, 79691] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_79691

private theorem prime_324508687 : Nat.Prime 324508687 := by
  apply CatalanWindow.Lucas.prime_of_cert 324508687 3 [2, 3, 41, 1033, 1277] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1033
  · exact prime_1277

private theorem prime_353793527 : Nat.Prime 353793527 := by
  apply CatalanWindow.Lucas.prime_of_cert 353793527 5 [2, 176896763] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_176896763

private theorem prime_405994903 : Nat.Prime 405994903 := by
  apply CatalanWindow.Lucas.prime_of_cert 405994903 3 [2, 3, 73, 149, 6221] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6221

private theorem prime_408487913 : Nat.Prime 408487913 := by
  apply CatalanWindow.Lucas.prime_of_cert 408487913 3 [2, 2, 2, 7, 7, 23, 45307] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_45307

private theorem prime_412616773 : Nat.Prime 412616773 := by
  apply CatalanWindow.Lucas.prime_of_cert 412616773 2 [2, 2, 3, 3, 11461577] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11461577

private theorem prime_416380793 : Nat.Prime 416380793 := by
  apply CatalanWindow.Lucas.prime_of_cert 416380793 3 [2, 2, 2, 52047599] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_52047599

private theorem prime_420993193 : Nat.Prime 420993193 := by
  apply CatalanWindow.Lucas.prime_of_cert 420993193 5 [2, 2, 2, 3, 97, 139, 1301] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1301

private theorem prime_422563357 : Nat.Prime 422563357 := by
  apply CatalanWindow.Lucas.prime_of_cert 422563357 11 [2, 2, 3, 3, 17, 31, 22273] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_22273

private theorem prime_427042853 : Nat.Prime 427042853 := by
  apply CatalanWindow.Lucas.prime_of_cert 427042853 2 [2, 2, 106760713] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_106760713

private theorem prime_491069461 : Nat.Prime 491069461 := by
  apply CatalanWindow.Lucas.prime_of_cert 491069461 2 [2, 2, 3, 5, 7, 43, 27191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_27191

private theorem prime_494890127 : Nat.Prime 494890127 := by
  apply CatalanWindow.Lucas.prime_of_cert 494890127 5 [2, 23, 241, 44641] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_44641

private theorem prime_539818387 : Nat.Prime 539818387 := by
  apply CatalanWindow.Lucas.prime_of_cert 539818387 2 [2, 3, 19, 97, 48817] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_48817

private theorem prime_641480459 : Nat.Prime 641480459 := by
  apply CatalanWindow.Lucas.prime_of_cert 641480459 2 [2, 31, 10346459] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_10346459

private theorem prime_648082573 : Nat.Prime 648082573 := by
  apply CatalanWindow.Lucas.prime_of_cert 648082573 2 [2, 2, 3, 41, 113, 11657] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11657

private theorem prime_659951333 : Nat.Prime 659951333 := by
  apply CatalanWindow.Lucas.prime_of_cert 659951333 2 [2, 2, 3413, 48341] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3413
  · exact prime_48341

private theorem prime_662729761 : Nat.Prime 662729761 := by
  apply CatalanWindow.Lucas.prime_of_cert 662729761 19 [2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 43, 139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem prime_683995217 : Nat.Prime 683995217 := by
  apply CatalanWindow.Lucas.prime_of_cert 683995217 3 [2, 2, 2, 2, 42749701] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_42749701

private theorem prime_702240139 : Nat.Prime 702240139 := by
  apply CatalanWindow.Lucas.prime_of_cert 702240139 2 [2, 3, 3, 3, 43, 302429] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_302429

private theorem prime_713605111 : Nat.Prime 713605111 := by
  apply CatalanWindow.Lucas.prime_of_cert 713605111 3 [2, 3, 5, 23786837] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_23786837

private theorem prime_722331091 : Nat.Prime 722331091 := by
  apply CatalanWindow.Lucas.prime_of_cert 722331091 3 [2, 3, 3, 5, 13, 307, 2011] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2011

private theorem prime_782688733 : Nat.Prime 782688733 := by
  apply CatalanWindow.Lucas.prime_of_cert 782688733 2 [2, 2, 3, 7, 97, 96059] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_96059

private theorem prime_873710759 : Nat.Prime 873710759 := by
  apply CatalanWindow.Lucas.prime_of_cert 873710759 11 [2, 31, 587, 24007] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_24007

private theorem prime_907439887 : Nat.Prime 907439887 := by
  apply CatalanWindow.Lucas.prime_of_cert 907439887 3 [2, 3, 3, 19, 2653333] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2653333

private theorem prime_912848821 : Nat.Prime 912848821 := by
  apply CatalanWindow.Lucas.prime_of_cert 912848821 10 [2, 2, 3, 5, 13, 199, 5881] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5881

private theorem prime_914273809 : Nat.Prime 914273809 := by
  apply CatalanWindow.Lucas.prime_of_cert 914273809 19 [2, 2, 2, 2, 3, 7, 2721053] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2721053

private theorem prime_922375759 : Nat.Prime 922375759 := by
  apply CatalanWindow.Lucas.prime_of_cert 922375759 3 [2, 3, 153729293] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_153729293

private theorem prime_1157278919 : Nat.Prime 1157278919 := by
  apply CatalanWindow.Lucas.prime_of_cert 1157278919 11 [2, 31, 18665789] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_18665789

private theorem prime_1235438333 : Nat.Prime 1235438333 := by
  apply CatalanWindow.Lucas.prime_of_cert 1235438333 2 [2, 2, 43, 983, 7307] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7307

private theorem prime_1282960919 : Nat.Prime 1282960919 := by
  apply CatalanWindow.Lucas.prime_of_cert 1282960919 7 [2, 641480459] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_641480459

private theorem prime_1303653233 : Nat.Prime 1303653233 := by
  apply CatalanWindow.Lucas.prime_of_cert 1303653233 3 [2, 2, 2, 2, 7, 7, 19, 87517] (by decide +kernel)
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
  · exact prime_87517

private theorem prime_1454893771 : Nat.Prime 1454893771 := by
  apply CatalanWindow.Lucas.prime_of_cert 1454893771 7 [2, 3, 5, 11, 4408769] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4408769

private theorem prime_1558007197 : Nat.Prime 1558007197 := by
  apply CatalanWindow.Lucas.prime_of_cert 1558007197 2 [2, 2, 3, 109, 349, 3413] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3413

private theorem prime_1579498357 : Nat.Prime 1579498357 := by
  apply CatalanWindow.Lucas.prime_of_cert 1579498357 2 [2, 2, 3, 17, 47, 257, 641] (by decide +kernel)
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

private theorem prime_1747421519 : Nat.Prime 1747421519 := by
  apply CatalanWindow.Lucas.prime_of_cert 1747421519 7 [2, 873710759] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_873710759

private theorem prime_1761345169 : Nat.Prime 1761345169 := by
  apply CatalanWindow.Lucas.prime_of_cert 1761345169 14 [2, 2, 2, 2, 3, 11, 73, 45697] (by decide +kernel)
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

private theorem prime_2070970943 : Nat.Prime 2070970943 := by
  apply CatalanWindow.Lucas.prime_of_cert 2070970943 5 [2, 103, 1483, 6779] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1483
  · exact prime_6779

private theorem prime_2135084803 : Nat.Prime 2135084803 := by
  apply CatalanWindow.Lucas.prime_of_cert 2135084803 3 [2, 3, 23, 59, 262231] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_262231

private theorem prime_2436607801 : Nat.Prime 2436607801 := by
  apply CatalanWindow.Lucas.prime_of_cert 2436607801 14 [2, 2, 2, 3, 3, 5, 5, 11, 109, 1129] (by decide +kernel)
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
  · exact prime_1129

private theorem prime_2661240221 : Nat.Prime 2661240221 := by
  apply CatalanWindow.Lucas.prime_of_cert 2661240221 3 [2, 2, 5, 133062011] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_133062011

private theorem prime_2831196761 : Nat.Prime 2831196761 := by
  apply CatalanWindow.Lucas.prime_of_cert 2831196761 3 [2, 2, 2, 5, 7, 10111417] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_10111417

private theorem prime_2893073213 : Nat.Prime 2893073213 := by
  apply CatalanWindow.Lucas.prime_of_cert 2893073213 2 [2, 2, 4789, 151027] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_4789
  · exact prime_151027

private theorem prime_2919310181 : Nat.Prime 2919310181 := by
  apply CatalanWindow.Lucas.prime_of_cert 2919310181 2 [2, 2, 5, 151, 966659] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_966659

private theorem prime_2931542417 : Nat.Prime 2931542417 := by
  apply CatalanWindow.Lucas.prime_of_cert 2931542417 3 [2, 2, 2, 2, 11, 1913, 8707] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1913
  · exact prime_8707

private theorem prime_3987439901 : Nat.Prime 3987439901 := by
  apply CatalanWindow.Lucas.prime_of_cert 3987439901 2 [2, 2, 5, 5, 39874399] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_39874399

private theorem prime_4081491077 : Nat.Prime 4081491077 := by
  apply CatalanWindow.Lucas.prime_of_cert 4081491077 2 [2, 2, 13, 79, 521, 1907] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1907

private theorem prime_4207696457 : Nat.Prime 4207696457 := by
  apply CatalanWindow.Lucas.prime_of_cert 4207696457 3 [2, 2, 2, 11119, 47303] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11119
  · exact prime_47303

private theorem prime_4910694611 : Nat.Prime 4910694611 := by
  apply CatalanWindow.Lucas.prime_of_cert 4910694611 6 [2, 5, 491069461] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_491069461

private theorem prime_5123615899 : Nat.Prime 5123615899 := by
  apply CatalanWindow.Lucas.prime_of_cert 5123615899 2 [2, 3, 5867, 145549] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_5867
  · exact prime_145549

private theorem prime_5403007321 : Nat.Prime 5403007321 := by
  apply CatalanWindow.Lucas.prime_of_cert 5403007321 7 [2, 2, 2, 3, 5, 17, 2648533] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2648533

private theorem prime_5471405267 : Nat.Prime 5471405267 := by
  apply CatalanWindow.Lucas.prime_of_cert 5471405267 2 [2, 37, 47, 71, 22157] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_22157

private theorem prime_5841593581 : Nat.Prime 5841593581 := by
  apply CatalanWindow.Lucas.prime_of_cert 5841593581 2 [2, 2, 3, 5, 317, 307129] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_307129

private theorem prime_5914901873 : Nat.Prime 5914901873 := by
  apply CatalanWindow.Lucas.prime_of_cert 5914901873 3 [2, 2, 2, 2, 11, 47, 149, 4799] (by decide +kernel)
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
  · exact prime_4799

private theorem prime_6623642681 : Nat.Prime 6623642681 := by
  apply CatalanWindow.Lucas.prime_of_cert 6623642681 3 [2, 2, 2, 5, 17, 9740651] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_9740651

private theorem prime_7476158933 : Nat.Prime 7476158933 := by
  apply CatalanWindow.Lucas.prime_of_cert 7476158933 2 [2, 2, 11, 83, 2047141] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2047141

private theorem prime_7840131251 : Nat.Prime 7840131251 := by
  apply CatalanWindow.Lucas.prime_of_cert 7840131251 2 [2, 5, 5, 5, 5, 5, 7, 179203] (by decide +kernel)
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
  · exact prime_179203

private theorem prime_8051828461 : Nat.Prime 8051828461 := by
  apply CatalanWindow.Lucas.prime_of_cert 8051828461 6 [2, 2, 3, 5, 13, 41, 73, 3449] (by decide +kernel)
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
  · exact prime_3449

private theorem prime_8689669889 : Nat.Prime 8689669889 := by
  apply CatalanWindow.Lucas.prime_of_cert 8689669889 3 [2, 2, 2, 2, 2, 2, 2, 2, 41, 827903] (by decide +kernel)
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
  · exact prime_827903

private theorem prime_10369321169 : Nat.Prime 10369321169 := by
  apply CatalanWindow.Lucas.prime_of_cert 10369321169 3 [2, 2, 2, 2, 648082573] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_648082573

private theorem prime_10795379269 : Nat.Prime 10795379269 := by
  apply CatalanWindow.Lucas.prime_of_cert 10795379269 6 [2, 2, 3, 23, 39113693] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_39113693

private theorem prime_14006274329 : Nat.Prime 14006274329 := by
  apply CatalanWindow.Lucas.prime_of_cert 14006274329 3 [2, 2, 2, 8167, 214373] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8167
  · exact prime_214373

private theorem prime_14619646807 : Nat.Prime 14619646807 := by
  apply CatalanWindow.Lucas.prime_of_cert 14619646807 3 [2, 3, 2436607801] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2436607801

private theorem prime_15794983571 : Nat.Prime 15794983571 := by
  apply CatalanWindow.Lucas.prime_of_cert 15794983571 2 [2, 5, 1579498357] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1579498357

private theorem prime_16201904867 : Nat.Prime 16201904867 := by
  apply CatalanWindow.Lucas.prime_of_cert 16201904867 2 [2, 7, 1157278919] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1157278919

private theorem prime_20082674063 : Nat.Prime 20082674063 := by
  apply CatalanWindow.Lucas.prime_of_cert 20082674063 5 [2, 11, 912848821] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_912848821

private theorem prime_20857098721 : Nat.Prime 20857098721 := by
  apply CatalanWindow.Lucas.prime_of_cert 20857098721 11 [2, 2, 2, 2, 2, 3, 5, 17, 1571, 1627] (by decide +kernel)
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
  · exact prime_1571
  · exact prime_1627

private theorem prime_23692386071 : Nat.Prime 23692386071 := by
  apply CatalanWindow.Lucas.prime_of_cert 23692386071 7 [2, 5, 29, 81697883] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_81697883

private theorem prime_24968969183 : Nat.Prime 24968969183 := by
  apply CatalanWindow.Lucas.prime_of_cert 24968969183 5 [2, 83, 150415477] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_150415477

private theorem prime_29912869157 : Nat.Prime 29912869157 := by
  apply CatalanWindow.Lucas.prime_of_cert 29912869157 2 [2, 2, 1361, 5494649] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1361
  · exact prime_5494649

private theorem prime_32942590381 : Nat.Prime 32942590381 := by
  apply CatalanWindow.Lucas.prime_of_cert 32942590381 6 [2, 2, 3, 3, 3, 5, 7, 251, 34721] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_34721

private theorem prime_38295395291 : Nat.Prime 38295395291 := by
  apply CatalanWindow.Lucas.prime_of_cert 38295395291 2 [2, 5, 223, 17172823] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_17172823

private theorem prime_46605331133 : Nat.Prime 46605331133 := by
  apply CatalanWindow.Lucas.prime_of_cert 46605331133 2 [2, 2, 77731, 149893] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_77731
  · exact prime_149893

private theorem prime_50409537539 : Nat.Prime 50409537539 := by
  apply CatalanWindow.Lucas.prime_of_cert 50409537539 2 [2, 17, 97, 15284881] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_15284881

private theorem prime_58112680289 : Nat.Prime 58112680289 := by
  apply CatalanWindow.Lucas.prime_of_cert 58112680289 3 [2, 2, 2, 2, 2, 13, 139693943] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_139693943

private theorem prime_62011267459 : Nat.Prime 62011267459 := by
  apply CatalanWindow.Lucas.prime_of_cert 62011267459 2 [2, 3, 7, 41, 36011189] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_36011189

private theorem prime_73145387683 : Nat.Prime 73145387683 := by
  apply CatalanWindow.Lucas.prime_of_cert 73145387683 3 [2, 3, 3, 359, 11319311] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11319311

private theorem prime_74755266917 : Nat.Prime 74755266917 := by
  apply CatalanWindow.Lucas.prime_of_cert 74755266917 2 [2, 2, 11, 719, 2362981] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2362981

private theorem prime_76357349723 : Nat.Prime 76357349723 := by
  apply CatalanWindow.Lucas.prime_of_cert 76357349723 2 [2, 157, 313, 776921] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_776921

private theorem prime_81504088031 : Nat.Prime 81504088031 := by
  apply CatalanWindow.Lucas.prime_of_cert 81504088031 7 [2, 5, 31, 37, 89, 79841] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_79841

private theorem prime_83759826361 : Nat.Prime 83759826361 := by
  apply CatalanWindow.Lucas.prime_of_cert 83759826361 11 [2, 2, 2, 3, 5, 7, 99714079] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_99714079

private theorem prime_85210324931 : Nat.Prime 85210324931 := by
  apply CatalanWindow.Lucas.prime_of_cert 85210324931 2 [2, 5, 10903, 781531] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_10903
  · exact prime_781531

private theorem prime_87717880843 : Nat.Prime 87717880843 := by
  apply CatalanWindow.Lucas.prime_of_cert 87717880843 2 [2, 3, 14619646807] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_14619646807

private theorem prime_91439186897 : Nat.Prime 91439186897 := by
  apply CatalanWindow.Lucas.prime_of_cert 91439186897 3 [2, 2, 2, 2, 19, 727, 413737] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_413737

private theorem prime_91950218741 : Nat.Prime 91950218741 := by
  apply CatalanWindow.Lucas.prime_of_cert 91950218741 2 [2, 2, 5, 43, 106918859] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_106918859

private theorem prime_98618273953 : Nat.Prime 98618273953 := by
  apply CatalanWindow.Lucas.prime_of_cert 98618273953 5 [2, 2, 2, 2, 2, 3, 11, 151, 317, 1951] (by decide +kernel)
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
  · exact prime_1951

private theorem prime_111406528711 : Nat.Prime 111406528711 := by
  apply CatalanWindow.Lucas.prime_of_cert 111406528711 3 [2, 3, 3, 3, 5, 412616773] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_412616773

private theorem prime_120426084547 : Nat.Prime 120426084547 := by
  apply CatalanWindow.Lucas.prime_of_cert 120426084547 2 [2, 3, 47, 427042853] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_427042853

private theorem prime_120991748587 : Nat.Prime 120991748587 := by
  apply CatalanWindow.Lucas.prime_of_cert 120991748587 2 [2, 3, 9257, 2178383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_9257
  · exact prime_2178383

private theorem prime_142796149921 : Nat.Prime 142796149921 := by
  apply CatalanWindow.Lucas.prime_of_cert 142796149921 19 [2, 2, 2, 2, 2, 3, 3, 5, 1733, 57221] (by decide +kernel)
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
  · exact prime_1733
  · exact prime_57221

private theorem prime_148467038101 : Nat.Prime 148467038101 := by
  apply CatalanWindow.Lucas.prime_of_cert 148467038101 2 [2, 2, 3, 5, 5, 494890127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_494890127

private theorem prime_242854299719 : Nat.Prime 242854299719 := by
  apply CatalanWindow.Lucas.prime_of_cert 242854299719 11 [2, 577, 4441, 47387] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_4441
  · exact prime_47387

private theorem prime_254430601151 : Nat.Prime 254430601151 := by
  apply CatalanWindow.Lucas.prime_of_cert 254430601151 11 [2, 5, 5, 11, 17, 23, 1183123] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1183123

private theorem prime_276177126613 : Nat.Prime 276177126613 := by
  apply CatalanWindow.Lucas.prime_of_cert 276177126613 2 [2, 2, 3, 92951, 247601] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_92951
  · exact prime_247601

private theorem prime_285396578101 : Nat.Prime 285396578101 := by
  apply CatalanWindow.Lucas.prime_of_cert 285396578101 6 [2, 2, 3, 3, 5, 5, 317107309] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_317107309

private theorem prime_290816676419 : Nat.Prime 290816676419 := by
  apply CatalanWindow.Lucas.prime_of_cert 290816676419 2 [2, 2801, 51913009] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime_2801
  · exact prime_51913009

private theorem prime_330524769713 : Nat.Prime 330524769713 := by
  apply CatalanWindow.Lucas.prime_of_cert 330524769713 3 [2, 2, 2, 2, 499, 1481, 27953] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1481
  · exact prime_27953

private theorem prime_428552549207 : Nat.Prime 428552549207 := by
  apply CatalanWindow.Lucas.prime_of_cert 428552549207 5 [2, 1013, 9787, 21613] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_1013
  · exact prime_9787
  · exact prime_21613

private theorem prime_486816427849 : Nat.Prime 486816427849 := by
  apply CatalanWindow.Lucas.prime_of_cert 486816427849 7 [2, 2, 2, 3, 18793, 1079339] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_18793
  · exact prime_1079339

private theorem prime_566934508429 : Nat.Prime 566934508429 := by
  apply CatalanWindow.Lucas.prime_of_cert 566934508429 2 [2, 2, 3, 25939, 1821371] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_25939
  · exact prime_1821371

private theorem prime_598042135337 : Nat.Prime 598042135337 := by
  apply CatalanWindow.Lucas.prime_of_cert 598042135337 3 [2, 2, 2, 74755266917] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_74755266917

private theorem prime_605747691977 : Nat.Prime 605747691977 := by
  apply CatalanWindow.Lucas.prime_of_cert 605747691977 3 [2, 2, 2, 7, 67, 161446613] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_161446613

private theorem prime_661734217063 : Nat.Prime 661734217063 := by
  apply CatalanWindow.Lucas.prime_of_cert 661734217063 5 [2, 3, 3, 3, 29, 422563357] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_422563357

private theorem prime_731453876831 : Nat.Prime 731453876831 := by
  apply CatalanWindow.Lucas.prime_of_cert 731453876831 13 [2, 5, 73145387683] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_73145387683

private theorem prime_792711567467 : Nat.Prime 792711567467 := by
  apply CatalanWindow.Lucas.prime_of_cert 792711567467 2 [2, 7, 13, 31, 397, 547, 647] (by decide +kernel)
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

private theorem prime_864107167421 : Nat.Prime 864107167421 := by
  apply CatalanWindow.Lucas.prime_of_cert 864107167421 2 [2, 2, 5, 7, 277, 22282289] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_22282289

private theorem prime_940418704063 : Nat.Prime 940418704063 := by
  apply CatalanWindow.Lucas.prime_of_cert 940418704063 3 [2, 3, 3, 22709, 2300651] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_22709
  · exact prime_2300651

private theorem prime_966306618479 : Nat.Prime 966306618479 := by
  apply CatalanWindow.Lucas.prime_of_cert 966306618479 11 [2, 37, 1091, 11969017] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1091
  · exact prime_11969017

private theorem prime_989981362213 : Nat.Prime 989981362213 := by
  apply CatalanWindow.Lucas.prime_of_cert 989981362213 2 [2, 2, 3, 31, 2661240221] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2661240221

private theorem prime_1098634644053 : Nat.Prime 1098634644053 := by
  apply CatalanWindow.Lucas.prime_of_cert 1098634644053 2 [2, 2, 11, 24968969183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_24968969183

private theorem prime_1210729566341 : Nat.Prime 1210729566341 := by
  apply CatalanWindow.Lucas.prime_of_cert 1210729566341 2 [2, 2, 5, 7, 7, 1235438333] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1235438333

private theorem prime_1219572494713 : Nat.Prime 1219572494713 := by
  apply CatalanWindow.Lucas.prime_of_cert 1219572494713 7 [2, 2, 2, 3, 3, 3, 3, 11, 13, 37, 227, 1567] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_1567

private theorem prime_1246292490749 : Nat.Prime 1246292490749 := by
  apply CatalanWindow.Lucas.prime_of_cert 1246292490749 2 [2, 2, 239, 1303653233] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1303653233

private theorem prime_1560360346141 : Nat.Prime 1560360346141 := by
  apply CatalanWindow.Lucas.prime_of_cert 1560360346141 2 [2, 2, 3, 5, 23, 11597, 97499] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11597
  · exact prime_97499

private theorem prime_1787752721221 : Nat.Prime 1787752721221 := by
  apply CatalanWindow.Lucas.prime_of_cert 1787752721221 2 [2, 2, 3, 5, 31, 59, 3917, 4159] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3917
  · exact prime_4159

private theorem prime_2505504958961 : Nat.Prime 2505504958961 := by
  apply CatalanWindow.Lucas.prime_of_cert 2505504958961 3 [2, 2, 2, 2, 5, 41179, 760553] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_41179
  · exact prime_760553

private theorem prime_3499284676333 : Nat.Prime 3499284676333 := by
  apply CatalanWindow.Lucas.prime_of_cert 3499284676333 2 [2, 2, 3, 97, 6983, 430511] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6983
  · exact prime_430511

private theorem prime_3948471483487 : Nat.Prime 3948471483487 := by
  apply CatalanWindow.Lucas.prime_of_cert 3948471483487 3 [2, 3, 149, 8963, 492763] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8963
  · exact prime_492763

private theorem prime_5145203886299 : Nat.Prime 5145203886299 := by
  apply CatalanWindow.Lucas.prime_of_cert 5145203886299 2 [2, 7, 19, 97, 199411049] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_199411049

private theorem prime_5313007749163 : Nat.Prime 5313007749163 := by
  apply CatalanWindow.Lucas.prime_of_cert 5313007749163 3 [2, 3, 19, 46605331133] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_46605331133

private theorem prime_6901776598207 : Nat.Prime 6901776598207 := by
  apply CatalanWindow.Lucas.prime_of_cert 6901776598207 5 [2, 3, 7, 17, 67, 6599, 21863] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6599
  · exact prime_21863

private theorem prime_7156492500613 : Nat.Prime 7156492500613 := by
  apply CatalanWindow.Lucas.prime_of_cert 7156492500613 15 [2, 2, 3, 7, 13, 73, 89774857] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_89774857

private theorem prime_8112467497373 : Nat.Prime 8112467497373 := by
  apply CatalanWindow.Lucas.prime_of_cert 8112467497373 5 [2, 2, 7, 59, 4910694611] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4910694611

private theorem prime_8645558499881 : Nat.Prime 8645558499881 := by
  apply CatalanWindow.Lucas.prime_of_cert 8645558499881 6 [2, 2, 2, 5, 37, 5841593581] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5841593581

private theorem prime_9434925831917 : Nat.Prime 9434925831917 := by
  apply CatalanWindow.Lucas.prime_of_cert 9434925831917 2 [2, 2, 13, 43, 24407, 172883] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_24407
  · exact prime_172883

private theorem prime_12033396566083 : Nat.Prime 12033396566083 := by
  apply CatalanWindow.Lucas.prime_of_cert 12033396566083 2 [2, 3, 3, 229, 2919310181] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2919310181

private theorem prime_14013004682909 : Nat.Prime 14013004682909 := by
  apply CatalanWindow.Lucas.prime_of_cert 14013004682909 2 [2, 2, 7, 11, 2819, 16139329] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2819
  · exact prime_16139329

private theorem prime_15767966633077 : Nat.Prime 15767966633077 := by
  apply CatalanWindow.Lucas.prime_of_cert 15767966633077 2 [2, 2, 3, 3, 3, 7, 20857098721] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_20857098721

private theorem prime_19283276369983 : Nat.Prime 19283276369983 := by
  apply CatalanWindow.Lucas.prime_of_cert 19283276369983 3 [2, 3, 23, 41, 43, 79259153] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_79259153

private theorem prime_19709337735691 : Nat.Prime 19709337735691 := by
  apply CatalanWindow.Lucas.prime_of_cert 19709337735691 2 [2, 3, 5, 83, 36919, 214399] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_36919
  · exact prime_214399

private theorem prime_27607681913953 : Nat.Prime 27607681913953 := by
  apply CatalanWindow.Lucas.prime_of_cert 27607681913953 5 [2, 2, 2, 2, 2, 3, 7, 17, 19, 127191517] (by decide +kernel)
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
  · exact prime_127191517

private theorem prime_28506717228637 : Nat.Prime 28506717228637 := by
  apply CatalanWindow.Lucas.prime_of_cert 28506717228637 2 [2, 2, 3, 3, 101, 7840131251] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7840131251

private theorem prime_28693980456787 : Nat.Prime 28693980456787 := by
  apply CatalanWindow.Lucas.prime_of_cert 28693980456787 5 [2, 3, 3, 3, 3, 3, 757, 827, 94309] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_94309

private theorem prime_45412312520041 : Nat.Prime 45412312520041 := by
  apply CatalanWindow.Lucas.prime_of_cert 45412312520041 14 [2, 2, 2, 3, 5, 47, 8051828461] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8051828461

private theorem prime_67379848956163 : Nat.Prime 67379848956163 := by
  apply CatalanWindow.Lucas.prime_of_cert 67379848956163 5 [2, 3, 3, 19, 19, 10369321169] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_10369321169

private theorem prime_72612932236721 : Nat.Prime 72612932236721 := by
  apply CatalanWindow.Lucas.prime_of_cert 72612932236721 3 [2, 2, 2, 2, 5, 1327, 683995217] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1327
  · exact prime_683995217

private theorem prime_78342640815799 : Nat.Prime 78342640815799 := by
  apply CatalanWindow.Lucas.prime_of_cert 78342640815799 3 [2, 3, 3, 3, 19, 76357349723] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_76357349723

private theorem prime_96150521040641 : Nat.Prime 96150521040641 := by
  apply CatalanWindow.Lucas.prime_of_cert 96150521040641 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 14423, 473471] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_14423
  · exact prime_473471

private theorem prime_101210447283553 : Nat.Prime 101210447283553 := by
  apply CatalanWindow.Lucas.prime_of_cert 101210447283553 7 [2, 2, 2, 2, 2, 3, 3, 3, 127, 922375759] (by decide +kernel)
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
  · exact prime_922375759

private theorem prime_115196502184837 : Nat.Prime 115196502184837 := by
  apply CatalanWindow.Lucas.prime_of_cert 115196502184837 2 [2, 2, 3, 41, 47, 6079, 819491] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6079
  · exact prime_819491

private theorem prime_123132618413317 : Nat.Prime 123132618413317 := by
  apply CatalanWindow.Lucas.prime_of_cert 123132618413317 2 [2, 2, 3, 3, 83, 117797, 349831] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_117797
  · exact prime_349831

private theorem prime_133726374963901 : Nat.Prime 133726374963901 := by
  apply CatalanWindow.Lucas.prime_of_cert 133726374963901 2 [2, 2, 3, 3, 5, 5, 29, 5123615899] (by decide +kernel)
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
  · exact prime_5123615899

private theorem prime_150330297537661 : Nat.Prime 150330297537661 := by
  apply CatalanWindow.Lucas.prime_of_cert 150330297537661 7 [2, 2, 3, 5, 2505504958961] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2505504958961

private theorem prime_175171794460433 : Nat.Prime 175171794460433 := by
  apply CatalanWindow.Lucas.prime_of_cert 175171794460433 3 [2, 2, 2, 2, 7, 11, 7109, 20000689] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7109
  · exact prime_20000689

private theorem prime_192301042081283 : Nat.Prime 192301042081283 := by
  apply CatalanWindow.Lucas.prime_of_cert 192301042081283 2 [2, 96150521040641] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_96150521040641

private theorem prime_206456621896423 : Nat.Prime 206456621896423 := by
  apply CatalanWindow.Lucas.prime_of_cert 206456621896423 3 [2, 3, 3, 173, 10477, 6328099] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_10477
  · exact prime_6328099

private theorem prime_266736095800247 : Nat.Prime 266736095800247 := by
  apply CatalanWindow.Lucas.prime_of_cert 266736095800247 5 [2, 461, 1609, 3761, 47807] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1609
  · exact prime_3761
  · exact prime_47807

private theorem prime_290585792846149 : Nat.Prime 290585792846149 := by
  apply CatalanWindow.Lucas.prime_of_cert 290585792846149 2 [2, 2, 3, 61, 599, 662729761] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_662729761

private theorem prime_308358746882281 : Nat.Prime 308358746882281 := by
  apply CatalanWindow.Lucas.prime_of_cert 308358746882281 22 [2, 2, 2, 3, 3, 5, 23, 29, 20707, 62017] (by decide +kernel)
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
  · exact prime_20707
  · exact prime_62017

private theorem prime_323102266151789 : Nat.Prime 323102266151789 := by
  apply CatalanWindow.Lucas.prime_of_cert 323102266151789 2 [2, 2, 778409, 103770083] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_778409
  · exact prime_103770083

private theorem prime_355030293813607 : Nat.Prime 355030293813607 := by
  apply CatalanWindow.Lucas.prime_of_cert 355030293813607 5 [2, 3, 3, 233, 4001, 21157699] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4001
  · exact prime_21157699

private theorem prime_355354013180483 : Nat.Prime 355354013180483 := by
  apply CatalanWindow.Lucas.prime_of_cert 355354013180483 2 [2, 241, 293, 829, 1301, 2333] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1301
  · exact prime_2333

private theorem prime_382536557939737 : Nat.Prime 382536557939737 := by
  apply CatalanWindow.Lucas.prime_of_cert 382536557939737 7 [2, 2, 2, 3, 3, 5313007749163] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5313007749163

private theorem prime_433210619404111 : Nat.Prime 433210619404111 := by
  apply CatalanWindow.Lucas.prime_of_cert 433210619404111 3 [2, 3, 5, 31, 37, 311, 40481261] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_40481261

private theorem prime_521306562706373 : Nat.Prime 521306562706373 := by
  apply CatalanWindow.Lucas.prime_of_cert 521306562706373 5 [2, 2, 23, 8069, 702240139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8069
  · exact prime_702240139

private theorem prime_623980942269749 : Nat.Prime 623980942269749 := by
  apply CatalanWindow.Lucas.prime_of_cert 623980942269749 2 [2, 2, 7, 4073, 5471405267] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4073
  · exact prime_5471405267

private theorem prime_693538570471303 : Nat.Prime 693538570471303 := by
  apply CatalanWindow.Lucas.prime_of_cert 693538570471303 5 [2, 3, 3, 709, 1303, 41706857] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1303
  · exact prime_41706857

private theorem prime_761425318111291 : Nat.Prime 761425318111291 := by
  apply CatalanWindow.Lucas.prime_of_cert 761425318111291 3 [2, 3, 5, 7, 613, 5914901873] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5914901873

private theorem prime_794012935638199 : Nat.Prime 794012935638199 := by
  apply CatalanWindow.Lucas.prime_of_cert 794012935638199 3 [2, 3, 31, 571, 7476158933] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7476158933

private theorem prime_847264732988339 : Nat.Prime 847264732988339 := by
  apply CatalanWindow.Lucas.prime_of_cert 847264732988339 2 [2, 7, 7, 8645558499881] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8645558499881

private theorem prime_938537970345191 : Nat.Prime 938537970345191 := by
  apply CatalanWindow.Lucas.prime_of_cert 938537970345191 13 [2, 5, 109, 179, 19333, 248813] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_19333
  · exact prime_248813

private theorem prime_1604995161354071 : Nat.Prime 1604995161354071 := by
  apply CatalanWindow.Lucas.prime_of_cert 1604995161354071 7 [2, 5, 107, 1031, 1454893771] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1031
  · exact prime_1454893771

private theorem prime_2248112272965397 : Nat.Prime 2248112272965397 := by
  apply CatalanWindow.Lucas.prime_of_cert 2248112272965397 2 [2, 2, 3, 1663, 4253, 26487997] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1663
  · exact prime_4253
  · exact prime_26487997

private theorem prime_3334690739904763 : Nat.Prime 3334690739904763 := by
  apply CatalanWindow.Lucas.prime_of_cert 3334690739904763 3 [2, 3, 7, 41, 907, 2135084803] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2135084803

private theorem prime_3542160376563199 : Nat.Prime 3542160376563199 := by
  apply CatalanWindow.Lucas.prime_of_cert 3542160376563199 3 [2, 3, 13, 45412312520041] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_45412312520041

private theorem prime_3875058765678041 : Nat.Prime 3875058765678041 := by
  apply CatalanWindow.Lucas.prime_of_cert 3875058765678041 3 [2, 2, 2, 5, 199, 486816427849] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_486816427849

private theorem prime_4186509026052779 : Nat.Prime 4186509026052779 := by
  apply CatalanWindow.Lucas.prime_of_cert 4186509026052779 2 [2, 17, 123132618413317] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_123132618413317

private theorem prime_12256394562627539 : Nat.Prime 12256394562627539 := by
  apply CatalanWindow.Lucas.prime_of_cert 12256394562627539 2 [2, 17, 53, 26357, 258054817] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_26357
  · exact prime_258054817

private theorem prime_17473133508259417 : Nat.Prime 17473133508259417 := by
  apply CatalanWindow.Lucas.prime_of_cert 17473133508259417 23 [2, 2, 2, 3, 13, 19, 7079, 416380793] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7079
  · exact prime_416380793

private theorem prime_21385098051245603 : Nat.Prime 21385098051245603 := by
  apply CatalanWindow.Lucas.prime_of_cert 21385098051245603 2 [2, 5981, 1787752721221] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime_5981
  · exact prime_1787752721221

private theorem prime_23464170438270223 : Nat.Prime 23464170438270223 := by
  apply CatalanWindow.Lucas.prime_of_cert 23464170438270223 5 [2, 3, 43, 929, 1759, 55654969] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1759
  · exact prime_55654969

private theorem prime_27455161459868957 : Nat.Prime 27455161459868957 := by
  apply CatalanWindow.Lucas.prime_of_cert 27455161459868957 2 [2, 2, 11, 623980942269749] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_623980942269749

private theorem prime_30750695913396757 : Nat.Prime 30750695913396757 := by
  apply CatalanWindow.Lucas.prime_of_cert 30750695913396757 6 [2, 2, 3, 11, 59, 3948471483487] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3948471483487

private theorem prime_31170975664823699 : Nat.Prime 31170975664823699 := by
  apply CatalanWindow.Lucas.prime_of_cert 31170975664823699 2 [2, 11, 101, 109, 317, 405994903] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_405994903

private theorem prime_39418476470518259 : Nat.Prime 39418476470518259 := by
  apply CatalanWindow.Lucas.prime_of_cert 39418476470518259 2 [2, 61, 323102266151789] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_323102266151789

private theorem prime_61974721224143687 : Nat.Prime 61974721224143687 := by
  apply CatalanWindow.Lucas.prime_of_cert 61974721224143687 5 [2, 7, 1481, 3067, 21067, 46261] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1481
  · exact prime_3067
  · exact prime_21067
  · exact prime_46261

private theorem prime_66614333630534051 : Nat.Prime 66614333630534051 := by
  apply CatalanWindow.Lucas.prime_of_cert 66614333630534051 2 [2, 5, 5, 1069, 1246292490749] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1069
  · exact prime_1246292490749

private theorem prime_69452597462399383 : Nat.Prime 69452597462399383 := by
  apply CatalanWindow.Lucas.prime_of_cert 69452597462399383 3 [2, 3, 7, 11, 150330297537661] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_150330297537661

private theorem prime_88924310714098333 : Nat.Prime 88924310714098333 := by
  apply CatalanWindow.Lucas.prime_of_cert 88924310714098333 2 [2, 2, 3, 3, 11, 307, 731453876831] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_731453876831

private theorem prime_95424834769038191 : Nat.Prime 95424834769038191 := by
  apply CatalanWindow.Lucas.prime_of_cert 95424834769038191 7 [2, 5, 13, 61, 12033396566083] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12033396566083

private theorem prime_121822282903247527 : Nat.Prime 121822282903247527 := by
  apply CatalanWindow.Lucas.prime_of_cert 121822282903247527 3 [2, 3, 73517, 276177126613] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_73517
  · exact prime_276177126613

private theorem prime_135971326406529337 : Nat.Prime 135971326406529337 := by
  apply CatalanWindow.Lucas.prime_of_cert 135971326406529337 5 [2, 2, 2, 3, 2251, 38447, 65463337] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2251
  · exact prime_38447
  · exact prime_65463337

private theorem prime_143470642573423357 : Nat.Prime 143470642573423357 := by
  apply CatalanWindow.Lucas.prime_of_cert 143470642573423357 2 [2, 2, 3, 157, 443869, 171564461] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_443869
  · exact prime_171564461

private theorem prime_327795982498077853 : Nat.Prime 327795982498077853 := by
  apply CatalanWindow.Lucas.prime_of_cert 327795982498077853 2 [2, 2, 3, 11, 347, 7156492500613] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7156492500613

private theorem prime_340581227246639747 : Nat.Prime 340581227246639747 := by
  apply CatalanWindow.Lucas.prime_of_cert 340581227246639747 2 [2, 8831, 19283276369983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime_8831
  · exact prime_19283276369983

private theorem prime_360256290770859407 : Nat.Prime 360256290770859407 := by
  apply CatalanWindow.Lucas.prime_of_cert 360256290770859407 5 [2, 7, 7, 11, 260483, 1282960919] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_260483
  · exact prime_1282960919

private theorem prime_609666048656894137 : Nat.Prime 609666048656894137 := by
  apply CatalanWindow.Lucas.prime_of_cert 609666048656894137 7 [2, 2, 2, 3, 83591, 144709, 2100031] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_83591
  · exact prime_144709
  · exact prime_2100031

private theorem prime_671262286045569973 : Nat.Prime 671262286045569973 := by
  apply CatalanWindow.Lucas.prime_of_cert 671262286045569973 5 [2, 2, 3, 13, 61, 73, 966306618479] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_966306618479

private theorem prime_678898992437425013 : Nat.Prime 678898992437425013 := by
  apply CatalanWindow.Lucas.prime_of_cert 678898992437425013 2 [2, 2, 11, 31, 5413, 91950218741] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5413
  · exact prime_91950218741

private theorem prime_1218222829032475271 : Nat.Prime 1218222829032475271 := by
  apply CatalanWindow.Lucas.prime_of_cert 1218222829032475271 11 [2, 5, 121822282903247527] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_121822282903247527

private theorem prime_1339851160775427493 : Nat.Prime 1339851160775427493 := by
  apply CatalanWindow.Lucas.prime_of_cert 1339851160775427493 5 [2, 2, 3, 23, 127, 401, 194911, 489061] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_194911
  · exact prime_489061

private theorem prime_1479192949848953371 : Nat.Prime 1479192949848953371 := by
  apply CatalanWindow.Lucas.prime_of_cert 1479192949848953371 3 [2, 3, 5, 53, 59, 15767966633077] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_15767966633077

private theorem prime_1517128824457138063 : Nat.Prime 1517128824457138063 := by
  apply CatalanWindow.Lucas.prime_of_cert 1517128824457138063 3 [2, 3, 885977, 285396578101] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_885977
  · exact prime_285396578101

private theorem prime_1664808339858347389 : Nat.Prime 1664808339858347389 := by
  apply CatalanWindow.Lucas.prime_of_cert 1664808339858347389 2 [2, 2, 3, 7039, 19709337735691] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7039
  · exact prime_19709337735691

private theorem prime_1965027863636852423 : Nat.Prime 1965027863636852423 := by
  apply CatalanWindow.Lucas.prime_of_cert 1965027863636852423 5 [2, 181, 66601, 81504088031] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_66601
  · exact prime_81504088031

private theorem prime_2114193929099619743 : Nat.Prime 2114193929099619743 := by
  apply CatalanWindow.Lucas.prime_of_cert 2114193929099619743 5 [2, 317, 3334690739904763] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3334690739904763

private theorem prime_2303420562415809299 : Nat.Prime 2303420562415809299 := by
  apply CatalanWindow.Lucas.prime_of_cert 2303420562415809299 2 [2, 7, 11, 29, 29, 86579, 205420583] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_86579
  · exact prime_205420583

private theorem prime_3408522406866597563 : Nat.Prime 3408522406866597563 := by
  apply CatalanWindow.Lucas.prime_of_cert 3408522406866597563 2 [2, 263, 751, 1597, 5403007321] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1597
  · exact prime_5403007321

private theorem prime_5738825702936934281 : Nat.Prime 5738825702936934281 := by
  apply CatalanWindow.Lucas.prime_of_cert 5738825702936934281 3 [2, 2, 2, 5, 143470642573423357] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_143470642573423357

private theorem prime_7399753060317755491 : Nat.Prime 7399753060317755491 := by
  apply CatalanWindow.Lucas.prime_of_cert 7399753060317755491 7 [2, 3, 3, 3, 5, 53, 11909, 42139, 1030429] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11909
  · exact prime_42139
  · exact prime_1030429

private theorem prime_9754656778510306193 : Nat.Prime 9754656778510306193 := by
  apply CatalanWindow.Lucas.prime_of_cert 9754656778510306193 3 [2, 2, 2, 2, 609666048656894137] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_609666048656894137

private theorem prime_9859214163174612589 : Nat.Prime 9859214163174612589 := by
  apply CatalanWindow.Lucas.prime_of_cert 9859214163174612589 2 [2, 2, 3, 3, 3, 11, 271, 1069, 38959, 735311] (by decide +kernel)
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
  · exact prime_1069
  · exact prime_38959
  · exact prime_735311

private theorem prime_11513970441581336761 : Nat.Prime 11513970441581336761 := by
  apply CatalanWindow.Lucas.prime_of_cert 11513970441581336761 22 [2, 2, 2, 3, 5, 41, 467, 8117, 21521, 28687] (by decide +kernel)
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
  · exact prime_8117
  · exact prime_21521
  · exact prime_28687

private theorem prime_18595208925812646433 : Nat.Prime 18595208925812646433 := by
  apply CatalanWindow.Lucas.prime_of_cert 18595208925812646433 10 [2, 2, 2, 2, 2, 3, 3, 1531, 3011, 14006274329] (by decide +kernel)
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
  · exact prime_1531
  · exact prime_3011
  · exact prime_14006274329

private theorem prime_20608236829189748047 : Nat.Prime 20608236829189748047 := by
  apply CatalanWindow.Lucas.prime_of_cert 20608236829189748047 6 [2, 3, 7, 11, 67590701, 659951333] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_67590701
  · exact prime_659951333

private theorem prime_25370327149195436917 : Nat.Prime 25370327149195436917 := by
  apply CatalanWindow.Lucas.prime_of_cert 25370327149195436917 2 [2, 2, 3, 2114193929099619743] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2114193929099619743

private theorem prime_26897029011278360159 : Nat.Prime 26897029011278360159 := by
  apply CatalanWindow.Lucas.prime_of_cert 26897029011278360159 7 [2, 7, 31, 61974721224143687] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_61974721224143687

private theorem prime_31095316319171021011 : Nat.Prime 31095316319171021011 := by
  apply CatalanWindow.Lucas.prime_of_cert 31095316319171021011 2 [2, 3, 3, 5, 61, 503, 12409, 907439887] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12409
  · exact prime_907439887

private theorem prime_33401182656546939431 : Nat.Prime 33401182656546939431 := by
  apply CatalanWindow.Lucas.prime_of_cert 33401182656546939431 13 [2, 5, 7, 113, 1823, 273551, 8467601] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1823
  · exact prime_273551
  · exact prime_8467601

private theorem prime_37508625648501619559 : Nat.Prime 37508625648501619559 := by
  apply CatalanWindow.Lucas.prime_of_cert 37508625648501619559 23 [2, 79, 523, 523, 124793, 6954733] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_124793
  · exact prime_6954733

private theorem prime_40257453955548270919 : Nat.Prime 40257453955548270919 := by
  apply CatalanWindow.Lucas.prime_of_cert 40257453955548270919 6 [2, 3, 23, 37, 41, 192301042081283] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_192301042081283

private theorem prime_42490879470242702839 : Nat.Prime 42490879470242702839 := by
  apply CatalanWindow.Lucas.prime_of_cert 42490879470242702839 3 [2, 3, 3, 37, 1091, 5417, 10795379269] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1091
  · exact prime_5417
  · exact prime_10795379269

private theorem prime_45910605623495474249 : Nat.Prime 45910605623495474249 := by
  apply CatalanWindow.Lucas.prime_of_cert 45910605623495474249 3 [2, 2, 2, 5738825702936934281] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5738825702936934281

private theorem prime_46215684711534756031 : Nat.Prime 46215684711534756031 := by
  apply CatalanWindow.Lucas.prime_of_cert 46215684711534756031 3 [2, 3, 5, 43, 311, 115196502184837] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_115196502184837

private theorem prime_53437325858813242457 : Nat.Prime 53437325858813242457 := by
  apply CatalanWindow.Lucas.prime_of_cert 53437325858813242457 3 [2, 2, 2, 11, 59, 73, 89, 8291, 191069009] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8291
  · exact prime_191069009

private theorem prime_71170077712147320941 : Nat.Prime 71170077712147320941 := by
  apply CatalanWindow.Lucas.prime_of_cert 71170077712147320941 2 [2, 2, 5, 11, 27941, 69677, 166166461] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_27941
  · exact prime_69677
  · exact prime_166166461

private theorem prime_103563558482437311893 : Nat.Prime 103563558482437311893 := by
  apply CatalanWindow.Lucas.prime_of_cert 103563558482437311893 2 [2, 2, 295160911, 87717880843] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_295160911
  · exact prime_87717880843

private theorem prime_142340155424294641883 : Nat.Prime 142340155424294641883 := by
  apply CatalanWindow.Lucas.prime_of_cert 142340155424294641883 2 [2, 71170077712147320941] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_71170077712147320941

private theorem prime_162559330746413368457 : Nat.Prime 162559330746413368457 := by
  apply CatalanWindow.Lucas.prime_of_cert 162559330746413368457 3 [2, 2, 2, 13, 37, 137, 308358746882281] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_308358746882281

private theorem prime_190258864830110704007 : Nat.Prime 190258864830110704007 := by
  apply CatalanWindow.Lucas.prime_of_cert 190258864830110704007 5 [2, 71, 1339851160775427493] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1339851160775427493

private theorem prime_215292404277124705079 : Nat.Prime 215292404277124705079 := by
  apply CatalanWindow.Lucas.prime_of_cert 215292404277124705079 17 [2, 269, 577, 693538570471303] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_693538570471303

private theorem prime_346972669139315754233 : Nat.Prime 346972669139315754233 := by
  apply CatalanWindow.Lucas.prime_of_cert 346972669139315754233 3 [2, 2, 2, 1409, 207331, 148467038101] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1409
  · exact prime_207331
  · exact prime_148467038101

private theorem prime_353051164955442218861 : Nat.Prime 353051164955442218861 := by
  apply CatalanWindow.Lucas.prime_of_cert 353051164955442218861 2 [2, 2, 5, 7, 7, 360256290770859407] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_360256290770859407

private theorem prime_713032971668702776823 : Nat.Prime 713032971668702776823 := by
  apply CatalanWindow.Lucas.prime_of_cert 713032971668702776823 5 [2, 324508687, 1098634644053] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime_324508687
  · exact prime_1098634644053

private theorem prime_739510455011310066107 : Nat.Prime 739510455011310066107 := by
  apply CatalanWindow.Lucas.prime_of_cert 739510455011310066107 5 [2, 11, 31, 2503, 433210619404111] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2503
  · exact prime_433210619404111

private theorem prime_1112596089882937419889 : Nat.Prime 1112596089882937419889 := by
  apply CatalanWindow.Lucas.prime_of_cert 1112596089882937419889 11 [2, 2, 2, 2, 3, 3, 11675929, 661734217063] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11675929
  · exact prime_661734217063

private theorem prime_1490353066026383487323 : Nat.Prime 1490353066026383487323 := by
  apply CatalanWindow.Lucas.prime_of_cert 1490353066026383487323 2 [2, 163, 373, 12256394562627539] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12256394562627539

private theorem prime_1823062981274203013053 : Nat.Prime 1823062981274203013053 := by
  apply CatalanWindow.Lucas.prime_of_cert 1823062981274203013053 2 [2, 2, 3, 23, 103, 191, 457, 1361, 539818387] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1361
  · exact prime_539818387

private theorem prime_1912844619887054712917 : Nat.Prime 1912844619887054712917 := by
  apply CatalanWindow.Lucas.prime_of_cert 1912844619887054712917 2 [2, 2, 3517, 135971326406529337] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3517
  · exact prime_135971326406529337

private theorem prime_2005011971377880786999 : Nat.Prime 2005011971377880786999 := by
  apply CatalanWindow.Lucas.prime_of_cert 2005011971377880786999 13 [2, 29, 191, 1979353, 91439186897] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1979353
  · exact prime_91439186897

private theorem prime_2192138020189097846843 : Nat.Prime 2192138020189097846843 := by
  apply CatalanWindow.Lucas.prime_of_cert 2192138020189097846843 2 [2, 31, 113, 193, 1039, 1560360346141] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1039
  · exact prime_1560360346141

private theorem prime_4012046856965416219661 : Nat.Prime 4012046856965416219661 := by
  apply CatalanWindow.Lucas.prime_of_cert 4012046856965416219661 3 [2, 2, 5, 19, 31, 340581227246639747] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_340581227246639747

private theorem prime_4100994458864649966227 : Nat.Prime 4100994458864649966227 := by
  apply CatalanWindow.Lucas.prime_of_cert 4100994458864649966227 2 [2, 14293, 1287731, 111406528711] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_14293
  · exact prime_1287731
  · exact prime_111406528711

private theorem prime_4657461523396883058623 : Nat.Prime 4657461523396883058623 := by
  apply CatalanWindow.Lucas.prime_of_cert 4657461523396883058623 5 [2, 113, 20608236829189748047] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_20608236829189748047

private theorem prime_5863552324458682514663 : Nat.Prime 5863552324458682514663 := by
  apply CatalanWindow.Lucas.prime_of_cert 5863552324458682514663 5 [2, 109, 26897029011278360159] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_26897029011278360159

private theorem prime_8736143623105446386051 : Nat.Prime 8736143623105446386051 := by
  apply CatalanWindow.Lucas.prime_of_cert 8736143623105446386051 2 [2, 5, 5, 1831, 95424834769038191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1831
  · exact prime_95424834769038191

private theorem prime_8782268298759793287841 : Nat.Prime 8782268298759793287841 := by
  apply CatalanWindow.Lucas.prime_of_cert 8782268298759793287841 11 [2, 2, 2, 2, 2, 3, 5, 13, 17, 401, 206456621896423] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_206456621896423

private theorem prime_13772727887183647246433 : Nat.Prime 13772727887183647246433 := by
  apply CatalanWindow.Lucas.prime_of_cert 13772727887183647246433 3 [2, 2, 2, 2, 2, 6197, 69452597462399383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6197
  · exact prime_69452597462399383

private theorem prime_22618954691966741428069 : Nat.Prime 22618954691966741428069 := by
  apply CatalanWindow.Lucas.prime_of_cert 22618954691966741428069 6 [2, 2, 3, 7, 79, 3408522406866597563] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3408522406866597563

private theorem prime_48537650482964810652817 : Nat.Prime 48537650482964810652817 := by
  apply CatalanWindow.Lucas.prime_of_cert 48537650482964810652817 5 [2, 2, 2, 2, 3, 3, 12277, 27455161459868957] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12277
  · exact prime_27455161459868957

private theorem prime_61439128812245652837643 : Nat.Prime 61439128812245652837643 := by
  apply CatalanWindow.Lucas.prime_of_cert 61439128812245652837643 17 [2, 3, 3, 7, 13, 37508625648501619559] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_37508625648501619559

private theorem prime_107919068708734731418183 : Nat.Prime 107919068708734731418183 := by
  apply CatalanWindow.Lucas.prime_of_cert 107919068708734731418183 3 [2, 3, 107, 191, 571, 1319, 1493, 782688733] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1319
  · exact prime_1493
  · exact prime_782688733

private theorem prime_152633303785765518692609 : Nat.Prime 152633303785765518692609 := by
  apply CatalanWindow.Lucas.prime_of_cert 152633303785765518692609 3 [2, 2, 2, 2, 2, 2, 2, 2, 408431, 4527469, 322429787] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_408431
  · exact prime_4527469
  · exact prime_322429787

private theorem prime_156039909423595611245861 : Nat.Prime 156039909423595611245861 := by
  apply CatalanWindow.Lucas.prime_of_cert 156039909423595611245861 2 [2, 2, 5, 7, 137, 227, 5531, 594403, 10901257] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5531
  · exact prime_594403
  · exact prime_10901257

private theorem prime_167476821919564583626639 : Nat.Prime 167476821919564583626639 := by
  apply CatalanWindow.Lucas.prime_of_cert 167476821919564583626639 6 [2, 3, 41, 787, 1021, 847264732988339] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1021
  · exact prime_847264732988339

private theorem prime_226081856135557717128991 : Nat.Prime 226081856135557717128991 := by
  apply CatalanWindow.Lucas.prime_of_cert 226081856135557717128991 3 [2, 3, 3, 5, 13, 29, 239, 84349, 330524769713] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_84349
  · exact prime_330524769713

private theorem prime_443633486306796999390547 : Nat.Prime 443633486306796999390547 := by
  apply CatalanWindow.Lucas.prime_of_cert 443633486306796999390547 2 [2, 3, 3, 19, 79, 479, 751, 301907, 151189799] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_301907
  · exact prime_151189799

private theorem prime_500835850954182049257163 : Nat.Prime 500835850954182049257163 := by
  apply CatalanWindow.Lucas.prime_of_cert 500835850954182049257163 2 [2, 3, 3, 10151, 2914693, 940418704063] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_10151
  · exact prime_2914693
  · exact prime_940418704063

private theorem prime_893300860824359476395971 : Nat.Prime 893300860824359476395971 := by
  apply CatalanWindow.Lucas.prime_of_cert 893300860824359476395971 2 [2, 5, 7, 7, 1823062981274203013053] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1823062981274203013053

private theorem prime_1786601721648718952791943 : Nat.Prime 1786601721648718952791943 := by
  apply CatalanWindow.Lucas.prime_of_cert 1786601721648718952791943 5 [2, 893300860824359476395971] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_893300860824359476395971

private theorem prime_2232029057429999772325729 : Nat.Prime 2232029057429999772325729 := by
  apply CatalanWindow.Lucas.prime_of_cert 2232029057429999772325729 11 [2, 2, 2, 2, 2, 3, 3, 2629943, 10339261, 285017497] (by decide +kernel)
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
  · exact prime_2629943
  · exact prime_10339261
  · exact prime_285017497

private theorem prime_2323814203746048738689567 : Nat.Prime 2323814203746048738689567 := by
  apply CatalanWindow.Lucas.prime_of_cert 2323814203746048738689567 7 [2, 7, 19, 8736143623105446386051] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8736143623105446386051

private theorem prime_2923834123159134974711863 : Nat.Prime 2923834123159134974711863 := by
  apply CatalanWindow.Lucas.prime_of_cert 2923834123159134974711863 3 [2, 3, 17, 71, 2617, 5157419, 29912869157] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2617
  · exact prime_5157419
  · exact prime_29912869157

private theorem prime_3010129932806653075210619 : Nat.Prime 3010129932806653075210619 := by
  apply CatalanWindow.Lucas.prime_of_cert 3010129932806653075210619 2 [2, 367, 4100994458864649966227] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_4100994458864649966227

private theorem prime_3116870126568426462058597 : Nat.Prime 3116870126568426462058597 := by
  apply CatalanWindow.Lucas.prime_of_cert 3116870126568426462058597 2 [2, 2, 3, 8353, 31095316319171021011] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_8353
  · exact prime_31095316319171021011

private theorem prime_4978517860904347202977033 : Nat.Prime 4978517860904347202977033 := by
  apply CatalanWindow.Lucas.prime_of_cert 4978517860904347202977033 5 [2, 2, 2, 3, 49549217, 4186509026052779] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_49549217
  · exact prime_4186509026052779

private theorem prime_7172895177104937152863597 : Nat.Prime 7172895177104937152863597 := by
  apply CatalanWindow.Lucas.prime_of_cert 7172895177104937152863597 5 [2, 2, 3, 2027, 7481, 39418476470518259] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2027
  · exact prime_7481
  · exact prime_39418476470518259

private theorem prime_10783909039190448384076829 : Nat.Prime 10783909039190448384076829 := by
  apply CatalanWindow.Lucas.prime_of_cert 10783909039190448384076829 2 [2, 2, 13, 57787, 553517, 891829, 7269929] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_57787
  · exact prime_553517
  · exact prime_891829
  · exact prime_7269929

private theorem prime_11618247235516665900685591 : Nat.Prime 11618247235516665900685591 := by
  apply CatalanWindow.Lucas.prime_of_cert 11618247235516665900685591 3 [2, 3, 5, 17, 197, 20731, 169327, 32942590381] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_20731
  · exact prime_169327
  · exact prime_32942590381

private theorem prime_11755425070093899749793013 : Nat.Prime 11755425070093899749793013 := by
  apply CatalanWindow.Lucas.prime_of_cert 11755425070093899749793013 5 [2, 2, 3, 3, 3, 167, 167, 10993, 355030293813607] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_10993
  · exact prime_355030293813607

private theorem prime_16200732698997082190090359 : Nat.Prime 16200732698997082190090359 := by
  apply CatalanWindow.Lucas.prime_of_cert 16200732698997082190090359 11 [2, 3, 73, 583909, 7289741, 8689669889] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_583909
  · exact prime_7289741
  · exact prime_8689669889

private theorem prime_28169668365514824313533817 : Nat.Prime 28169668365514824313533817 := by
  apply CatalanWindow.Lucas.prime_of_cert 28169668365514824313533817 5 [2, 2, 2, 3, 3, 7, 7, 23, 251, 3911, 124909, 2831196761] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3911
  · exact prime_124909
  · exact prime_2831196761

private theorem prime_55707666628406193993749711 : Nat.Prime 55707666628406193993749711 := by
  apply CatalanWindow.Lucas.prime_of_cert 55707666628406193993749711 11 [2, 5, 7, 5591, 142340155424294641883] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_5591
  · exact prime_142340155424294641883

private theorem prime_60172083706190452569785129 : Nat.Prime 60172083706190452569785129 := by
  apply CatalanWindow.Lucas.prime_of_cert 60172083706190452569785129 3 [2, 2, 2, 7, 37, 4207696457, 6901776598207] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4207696457
  · exact prime_6901776598207

private theorem prime_146742523486840382183999989 : Nat.Prime 146742523486840382183999989 := by
  apply CatalanWindow.Lucas.prime_of_cert 146742523486840382183999989 10 [2, 2, 3, 29, 379, 1112596089882937419889] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1112596089882937419889

private theorem prime_154182748848481281366766739 : Nat.Prime 154182748848481281366766739 := by
  apply CatalanWindow.Lucas.prime_of_cert 154182748848481281366766739 2 [2, 7903033, 9754656778510306193] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime_7903033
  · exact prime_9754656778510306193

private theorem prime_540016799384894853006631493 : Nat.Prime 540016799384894853006631493 := by
  apply CatalanWindow.Lucas.prime_of_cert 540016799384894853006631493 2 [2, 2, 7, 11, 11, 389, 2339107, 175171794460433] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2339107
  · exact prime_175171794460433

private theorem prime_814511080859279290881044293 : Nat.Prime 814511080859279290881044293 := by
  apply CatalanWindow.Lucas.prime_of_cert 814511080859279290881044293 7 [2, 2, 3, 3, 3, 17, 443633486306796999390547] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_443633486306796999390547

private theorem prime_1517527133405708790833343749 : Nat.Prime 1517527133405708790833343749 := by
  apply CatalanWindow.Lucas.prime_of_cert 1517527133405708790833343749 2 [2, 2, 5333, 75797179, 938537970345191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_5333
  · exact prime_75797179
  · exact prime_938537970345191

private theorem prime_1537588316101023685570215163 : Nat.Prime 1537588316101023685570215163 := by
  apply CatalanWindow.Lucas.prime_of_cert 1537588316101023685570215163 13 [2, 3, 107, 1607, 1490353066026383487323] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1607
  · exact prime_1490353066026383487323

private theorem prime_6778812369864316648282663657 : Nat.Prime 6778812369864316648282663657 := by
  apply CatalanWindow.Lucas.prime_of_cert 6778812369864316648282663657 5 [2, 2, 2, 3, 19, 89, 3931, 42490879470242702839] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3931
  · exact prime_42490879470242702839

private theorem prime_7044659778073417486516760011 : Nat.Prime 7044659778073417486516760011 := by
  apply CatalanWindow.Lucas.prime_of_cert 7044659778073417486516760011 2 [2, 3, 5, 11, 131321, 162559330746413368457] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_131321
  · exact prime_162559330746413368457

private theorem prime_31139110330197053098440197801 : Nat.Prime 31139110330197053098440197801 := by
  apply CatalanWindow.Lucas.prime_of_cert 31139110330197053098440197801 7 [2, 2, 2, 5, 5, 67, 2323814203746048738689567] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2323814203746048738689567

private theorem prime_55611835363244816598049055327 : Nat.Prime 55611835363244816598049055327 := by
  apply CatalanWindow.Lucas.prime_of_cert 55611835363244816598049055327 10 [2, 7, 7, 353, 965611, 1664808339858347389] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_965611
  · exact prime_1664808339858347389

private theorem prime_89995345026697224657610733041 : Nat.Prime 89995345026697224657610733041 := by
  apply CatalanWindow.Lucas.prime_of_cert 89995345026697224657610733041 22 [2, 2, 2, 2, 3, 5, 2239, 167476821919564583626639] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2239
  · exact prime_167476821919564583626639

private theorem prime_134847777948134722468388645927 : Nat.Prime 134847777948134722468388645927 := by
  apply CatalanWindow.Lucas.prime_of_cert 134847777948134722468388645927 7 [2, 7, 17, 218681, 8916233, 290585792846149] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_218681
  · exact prime_8916233
  · exact prime_290585792846149

private theorem prime_241151458592012756911739080057 : Nat.Prime 241151458592012756911739080057 := by
  apply CatalanWindow.Lucas.prime_of_cert 241151458592012756911739080057 10 [2, 2, 2, 3, 3, 3, 3, 3, 37, 167, 8930123, 2248112272965397] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_8930123
  · exact prime_2248112272965397

private theorem prime_408671387943108191027688932927 : Nat.Prime 408671387943108191027688932927 := by
  apply CatalanWindow.Lucas.prime_of_cert 408671387943108191027688932927 5 [2, 41, 102679, 48537650482964810652817] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_102679
  · exact prime_48537650482964810652817

private theorem prime_862832811434976584878954030673 : Nat.Prime 862832811434976584878954030673 := by
  apply CatalanWindow.Lucas.prime_of_cert 862832811434976584878954030673 3 [2, 2, 2, 2, 29, 17231, 107919068708734731418183] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_17231
  · exact prime_107919068708734731418183

private theorem prime_1253519564262711786313005246967 : Nat.Prime 1253519564262711786313005246967 := by
  apply CatalanWindow.Lucas.prime_of_cert 1253519564262711786313005246967 3 [2, 3, 3, 71, 127, 11376047, 678898992437425013] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11376047
  · exact prime_678898992437425013

private theorem prime_4852089454632376114362058674979 : Nat.Prime 4852089454632376114362058674979 := by
  apply CatalanWindow.Lucas.prime_of_cert 4852089454632376114362058674979 10 [2, 3, 67, 116545573, 103563558482437311893] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_116545573
  · exact prime_103563558482437311893

private theorem prime_4892484882635243932925079390383 : Nat.Prime 4892484882635243932925079390383 := by
  apply CatalanWindow.Lucas.prime_of_cert 4892484882635243932925079390383 5 [2, 17, 139, 117877, 8782268298759793287841] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_117877
  · exact prime_8782268298759793287841

private theorem prime_7139785906685814014591500368199 : Nat.Prime 7139785906685814014591500368199 := by
  apply CatalanWindow.Lucas.prime_of_cert 7139785906685814014591500368199 3 [2, 3, 66383, 179057, 10610779, 9434925831917] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_66383
  · exact prime_179057
  · exact prime_10610779
  · exact prime_9434925831917

private theorem prime_11491619699745029354566969590373 : Nat.Prime 11491619699745029354566969590373 := by
  apply CatalanWindow.Lucas.prime_of_cert 11491619699745029354566969590373 2 [2, 2, 3, 3, 7187, 566934508429, 78342640815799] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7187
  · exact prime_566934508429
  · exact prime_78342640815799

private theorem prime_57295124781312212262932081394967 : Nat.Prime 57295124781312212262932081394967 := by
  apply CatalanWindow.Lucas.prime_of_cert 57295124781312212262932081394967 6 [2, 3, 7, 406817, 1455781, 2303420562415809299] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_406817
  · exact prime_1455781
  · exact prime_2303420562415809299

private theorem prime_57388179851359537793254870883267 : Nat.Prime 57388179851359537793254870883267 := by
  apply CatalanWindow.Lucas.prime_of_cert 57388179851359537793254870883267 2 [2, 66629, 8059061, 53437325858813242457] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_66629
  · exact prime_8059061
  · exact prime_53437325858813242457

private theorem prime_121232280422653438937887156841789 : Nat.Prime 121232280422653438937887156841789 := by
  apply CatalanWindow.Lucas.prime_of_cert 121232280422653438937887156841789 2 [2, 2, 17, 263, 6778812369864316648282663657] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6778812369864316648282663657

private theorem prime_217793031101982009086391053943433 : Nat.Prime 217793031101982009086391053943433 := by
  apply CatalanWindow.Lucas.prime_of_cert 217793031101982009086391053943433 5 [2, 2, 2, 3, 6820367, 1747421519, 761425318111291] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6820367
  · exact prime_1747421519
  · exact prime_761425318111291

private theorem prime_345044321768300563992623434140827 : Nat.Prime 345044321768300563992623434140827 := by
  apply CatalanWindow.Lucas.prime_of_cert 345044321768300563992623434140827 2 [2, 283, 28506717228637, 21385098051245603] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_28506717228637
  · exact prime_21385098051245603

private theorem prime_467076998869382610055641790646483 : Nat.Prime 467076998869382610055641790646483 := by
  apply CatalanWindow.Lucas.prime_of_cert 467076998869382610055641790646483 2 [2, 233, 5563, 946997, 190258864830110704007] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_5563
  · exact prime_946997
  · exact prime_190258864830110704007

private theorem prime_595163745465443318214995380770223 : Nat.Prime 595163745465443318214995380770223 := by
  apply CatalanWindow.Lucas.prime_of_cert 595163745465443318214995380770223 3 [2, 3, 3, 7, 1231, 28693980456787, 133726374963901] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1231
  · exact prime_28693980456787
  · exact prime_133726374963901

private theorem prime_896079212450702594377861633687829 : Nat.Prime 896079212450702594377861633687829 := by
  apply CatalanWindow.Lucas.prime_of_cert 896079212450702594377861633687829 2 [2, 2, 67, 761, 95700439, 45910605623495474249] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_95700439
  · exact prime_45910605623495474249

private theorem prime_1396420794588660929952687845121239 : Nat.Prime 1396420794588660929952687845121239 := by
  apply CatalanWindow.Lucas.prime_of_cert 1396420794588660929952687845121239 29 [2, 557, 1253519564262711786313005246967] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1253519564262711786313005246967

private theorem prime_1594209183822231729907291317057439 : Nat.Prime 1594209183822231729907291317057439 := by
  apply CatalanWindow.Lucas.prime_of_cert 1594209183822231729907291317057439 3 [2, 3, 3, 3, 11, 11, 111300799, 2192138020189097846843] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_111300799
  · exact prime_2192138020189097846843

private theorem prime_1722555295763375455935380712901061 : Nat.Prime 1722555295763375455935380712901061 := by
  apply CatalanWindow.Lucas.prime_of_cert 1722555295763375455935380712901061 7 [2, 2, 5, 11, 89, 30089, 2923834123159134974711863] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_30089
  · exact prime_2923834123159134974711863

private theorem prime_431784697646836867209494218733860517 : Nat.Prime 431784697646836867209494218733860517 := by
  apply CatalanWindow.Lucas.prime_of_cert 431784697646836867209494218733860517 2 [2, 2, 71, 201791, 163026319, 46215684711534756031] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_201791
  · exact prime_163026319
  · exact prime_46215684711534756031

private theorem prime_441652876615771083314601029776053743 : Nat.Prime 441652876615771083314601029776053743 := by
  apply CatalanWindow.Lucas.prime_of_cert 441652876615771083314601029776053743 5 [2, 157, 197, 7139785906685814014591500368199] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_7139785906685814014591500368199

private theorem prime_523778941132515122487440583064833577 : Nat.Prime 523778941132515122487440583064833577 := by
  apply CatalanWindow.Lucas.prime_of_cert 523778941132515122487440583064833577 5 [2, 2, 2, 3, 3, 3, 37, 167, 285033811, 23692386071, 58112680289] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_285033811
  · exact prime_23692386071
  · exact prime_58112680289

private theorem prime_6477520231494591685479380116440244249 : Nat.Prime 6477520231494591685479380116440244249 := by
  apply CatalanWindow.Lucas.prime_of_cert 6477520231494591685479380116440244249 7 [2, 2, 2, 3, 233, 2388983, 722331091, 671262286045569973] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2388983
  · exact prime_722331091
  · exact prime_671262286045569973

private theorem prime_17116737481900972882235285131985018819 : Nat.Prime 17116737481900972882235285131985018819 := by
  apply CatalanWindow.Lucas.prime_of_cert 17116737481900972882235285131985018819 2 [2, 43, 4969, 674017, 2856001, 21018287, 989981362213] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_4969
  · exact prime_674017
  · exact prime_2856001
  · exact prime_21018287
  · exact prime_989981362213

private theorem prime_19039078250208305708922210981007861513 : Nat.Prime 19039078250208305708922210981007861513 := by
  apply CatalanWindow.Lucas.prime_of_cert 19039078250208305708922210981007861513 5 [2, 2, 2, 3, 43, 233, 410617, 242854299719, 794012935638199] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_410617
  · exact prime_242854299719
  · exact prime_794012935638199

private theorem prime_28912313783457825489466114212790681061 : Nat.Prime 28912313783457825489466114212790681061 := by
  apply CatalanWindow.Lucas.prime_of_cert 28912313783457825489466114212790681061 10 [2, 2, 5, 11, 43, 21839, 845863, 103082563, 1604995161354071] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_21839
  · exact prime_845863
  · exact prime_103082563
  · exact prime_1604995161354071

private theorem prime_39807199526071149309045484312927351853 : Nat.Prime 39807199526071149309045484312927351853 := by
  apply CatalanWindow.Lucas.prime_of_cert 39807199526071149309045484312927351853 2 [2, 2, 19, 523778941132515122487440583064833577] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_523778941132515122487440583064833577

private theorem prime_71780231584568007924329281673352462589 : Nat.Prime 71780231584568007924329281673352462589 := by
  apply CatalanWindow.Lucas.prime_of_cert 71780231584568007924329281673352462589 2 [2, 2, 3, 3, 2310871, 862832811434976584878954030673] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2310871
  · exact prime_862832811434976584878954030673

private theorem prime_148937346647745328610029734056225224859 : Nat.Prime 148937346647745328610029734056225224859 := by
  apply CatalanWindow.Lucas.prime_of_cert 148937346647745328610029734056225224859 2 [2, 211, 593, 595163745465443318214995380770223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_595163745465443318214995380770223

private theorem prime_150261074781099229788903988119383459917 : Nat.Prime 150261074781099229788903988119383459917 := by
  apply CatalanWindow.Lucas.prime_of_cert 150261074781099229788903988119383459917 2 [2, 2, 3, 29, 431784697646836867209494218733860517] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_431784697646836867209494218733860517

private theorem prime_440968478450652634021858697672188297321 : Nat.Prime 440968478450652634021858697672188297321 := by
  apply CatalanWindow.Lucas.prime_of_cert 440968478450652634021858697672188297321 7 [2, 2, 2, 3, 5, 64033, 57388179851359537793254870883267] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_64033
  · exact prime_57388179851359537793254870883267

private theorem prime_643397297164665023191804973702489648893 : Nat.Prime 643397297164665023191804973702489648893 := by
  apply CatalanWindow.Lucas.prime_of_cert 643397297164665023191804973702489648893 5 [2, 2, 3, 23, 120661, 10813729, 1786601721648718952791943] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_120661
  · exact prime_10813729
  · exact prime_1786601721648718952791943

private theorem prime_90754516729378655041596518735170095841301 : Nat.Prime 90754516729378655041596518735170095841301 := by
  apply CatalanWindow.Lucas.prime_of_cert 90754516729378655041596518735170095841301 2 [2, 2, 5, 5, 598042135337, 1517527133405708790833343749] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_598042135337
  · exact prime_1517527133405708790833343749

private theorem prime_104636674380326681655835463496135288746687 : Nat.Prime 104636674380326681655835463496135288746687 := by
  apply CatalanWindow.Lucas.prime_of_cert 104636674380326681655835463496135288746687 5 [2, 653, 3542160376563199, 22618954691966741428069] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3542160376563199
  · exact prime_22618954691966741428069

private theorem prime_1423601144820324316193818667921523381154907 : Nat.Prime 1423601144820324316193818667921523381154907 := by
  apply CatalanWindow.Lucas.prime_of_cert 1423601144820324316193818667921523381154907 2 [2, 29, 47, 1479192949848953371, 353051164955442218861] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1479192949848953371
  · exact prime_353051164955442218861

private theorem prime_2964198468950769738271309862465234337782099 : Nat.Prime 2964198468950769738271309862465234337782099 := by
  apply CatalanWindow.Lucas.prime_of_cert 2964198468950769738271309862465234337782099 2 [2, 7, 101, 218843, 27607681913953, 346972669139315754233] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_218843
  · exact prime_27607681913953
  · exact prime_346972669139315754233

private theorem prime_20722983817579921014626795553680724250970027 : Nat.Prime 20722983817579921014626795553680724250970027 := by
  apply CatalanWindow.Lucas.prime_of_cert 20722983817579921014626795553680724250970027 2 [2, 5051, 353793527, 420993193, 13772727887183647246433] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_5051
  · exact prime_353793527
  · exact prime_420993193
  · exact prime_13772727887183647246433

private theorem prime_38728249198379579619969861281792578616158969 : Nat.Prime 38728249198379579619969861281792578616158969 := by
  apply CatalanWindow.Lucas.prime_of_cert 38728249198379579619969861281792578616158969 7 [2, 2, 2, 3, 229, 2459, 3875058765678041, 739510455011310066107] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2459
  · exact prime_3875058765678041
  · exact prime_739510455011310066107

private theorem prime_77804509489041896947836175600989667850099393 : Nat.Prime 77804509489041896947836175600989667850099393 := by
  apply CatalanWindow.Lucas.prime_of_cert 77804509489041896947836175600989667850099393 3 [2, 2, 2, 2, 2, 2, 31, 290816676419, 134847777948134722468388645927] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_290816676419
  · exact prime_134847777948134722468388645927

private theorem prime_354030674639678024659229143552709469591249059 : Nat.Prime 354030674639678024659229143552709469591249059 := by
  apply CatalanWindow.Lucas.prime_of_cert 354030674639678024659229143552709469591249059 2 [2, 327795982498077853, 540016799384894853006631493] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime_327795982498077853
  · exact prime_540016799384894853006631493

private theorem prime_472730496784237941410822264147481185833429777 : Nat.Prime 472730496784237941410822264147481185833429777 := by
  apply CatalanWindow.Lucas.prime_of_cert 472730496784237941410822264147481185833429777 5 [2, 2, 2, 2, 3, 29, 137, 11513970441581336761, 215292404277124705079] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11513970441581336761
  · exact prime_215292404277124705079

private theorem prime_606973184866631384018169356921397500231981881 : Nat.Prime 606973184866631384018169356921397500231981881 := by
  apply CatalanWindow.Lucas.prime_of_cert 606973184866631384018169356921397500231981881 11 [2, 2, 2, 3, 5, 7, 11831, 1517128824457138063, 40257453955548270919] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11831
  · exact prime_1517128824457138063
  · exact prime_40257453955548270919

private theorem prime_32806464872101543022213342293327341294601117139 : Nat.Prime 32806464872101543022213342293327341294601117139 := by
  apply CatalanWindow.Lucas.prime_of_cert 32806464872101543022213342293327341294601117139 2 [2, 17, 19, 23, 479, 80453677, 57295124781312212262932081394967] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_80453677
  · exact prime_57295124781312212262932081394967

private theorem prime_312806413638366750800158403702068227763702463651 : Nat.Prime 312806413638366750800158403702068227763702463651 := by
  apply CatalanWindow.Lucas.prime_of_cert 312806413638366750800158403702068227763702463651 2 [2, 5, 5, 11, 17, 31, 66614333630534051, 16200732698997082190090359] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_66614333630534051
  · exact prime_16200732698997082190090359

private theorem prime_716701741544081678389507588025314355434995263443 : Nat.Prime 716701741544081678389507588025314355434995263443 := by
  apply CatalanWindow.Lucas.prime_of_cert 716701741544081678389507588025314355434995263443 2 [2, 3, 7, 17, 19, 23, 433, 23464170438270223, 226081856135557717128991] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_23464170438270223
  · exact prime_226081856135557717128991

private theorem prime_730938524739027568386881942504675752821628088557 : Nat.Prime 730938524739027568386881942504675752821628088557 := by
  apply CatalanWindow.Lucas.prime_of_cert 730938524739027568386881942504675752821628088557 2 [2, 2, 3, 1201, 2963027, 17116737481900972882235285131985018819] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1201
  · exact prime_2963027
  · exact prime_17116737481900972882235285131985018819

private theorem prime_1229660787239005299040877103299536551304853109877 : Nat.Prime 1229660787239005299040877103299536551304853109877 := by
  apply CatalanWindow.Lucas.prime_of_cert 1229660787239005299040877103299536551304853109877 2 [2, 2, 3, 3, 47, 4657461523396883058623, 156039909423595611245861] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4657461523396883058623
  · exact prime_156039909423595611245861

private theorem prime_1405800330333851420636803652319338188633867614121 : Nat.Prime 1405800330333851420636803652319338188633867614121 := by
  apply CatalanWindow.Lucas.prime_of_cert 1405800330333851420636803652319338188633867614121 23 [2, 2, 2, 3, 5, 26566531, 440968478450652634021858697672188297321] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_26566531
  · exact prime_440968478450652634021858697672188297321

private theorem prime_1935613581665529152852099789237771846395236454771 : Nat.Prime 1935613581665529152852099789237771846395236454771 := by
  apply CatalanWindow.Lucas.prime_of_cert 1935613581665529152852099789237771846395236454771 2 [2, 3, 5, 7, 84589, 3499284676333, 31139110330197053098440197801] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_84589
  · exact prime_3499284676333
  · exact prime_31139110330197053098440197801

private theorem prime_10373393764443747905132813025510846036397220660683 : Nat.Prime 10373393764443747905132813025510846036397220660683 := by
  apply CatalanWindow.Lucas.prime_of_cert 10373393764443747905132813025510846036397220660683 2 [2, 3, 3, 17, 1949, 50409537539, 345044321768300563992623434140827] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1949
  · exact prime_50409537539
  · exact prime_345044321768300563992623434140827

private theorem prime_66271235829443260395670627946952565426007759578039 : Nat.Prime 66271235829443260395670627946952565426007759578039 := by
  apply CatalanWindow.Lucas.prime_of_cert 66271235829443260395670627946952565426007759578039 3 [2, 3, 141961, 77804509489041896947836175600989667850099393] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_141961
  · exact prime_77804509489041896947836175600989667850099393

private theorem prime_96776456612561959261734337196437827806590502047607 : Nat.Prime 96776456612561959261734337196437827806590502047607 := by
  apply CatalanWindow.Lucas.prime_of_cert 96776456612561959261734337196437827806590502047607 7 [2, 7, 17, 139, 6623642681, 441652876615771083314601029776053743] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6623642681
  · exact prime_441652876615771083314601029776053743

private theorem prime_1979942641681172434729890908011199071218722060894219 : Nat.Prime 1979942641681172434729890908011199071218722060894219 := by
  apply CatalanWindow.Lucas.prime_of_cert 1979942641681172434729890908011199071218722060894219 2 [2, 23, 2647, 408487913, 39807199526071149309045484312927351853] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2647
  · exact prime_408487913
  · exact prime_39807199526071149309045484312927351853

private theorem prime_2027547263987798802670961107384263330522826934453717 : Nat.Prime 2027547263987798802670961107384263330522826934453717 := by
  apply CatalanWindow.Lucas.prime_of_cert 2027547263987798802670961107384263330522826934453717 2 [2, 2, 17, 1438831, 20722983817579921014626795553680724250970027] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1438831
  · exact prime_20722983817579921014626795553680724250970027

private theorem prime_87300429968482236927080274944018936213720753975848579 : Nat.Prime 87300429968482236927080274944018936213720753975848579 := by
  apply CatalanWindow.Lucas.prime_of_cert 87300429968482236927080274944018936213720753975848579 2 [2, 3, 37, 59, 79, 139, 606973184866631384018169356921397500231981881] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_606973184866631384018169356921397500231981881

private theorem prime_110767796355785631383830991120598272942711083539320423 : Nat.Prime 110767796355785631383830991120598272942711083539320423 := by
  apply CatalanWindow.Lucas.prime_of_cert 110767796355785631383830991120598272942711083539320423 5 [2, 499, 1013, 1871, 5119, 12766393, 896079212450702594377861633687829] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1013
  · exact prime_1871
  · exact prime_5119
  · exact prime_12766393
  · exact prime_896079212450702594377861633687829

private theorem prime_127698012314263182012041323095412007799755470655218919 : Nat.Prime 127698012314263182012041323095412007799755470655218919 := by
  apply CatalanWindow.Lucas.prime_of_cert 127698012314263182012041323095412007799755470655218919 7 [2, 7, 41, 59, 3877, 27539, 22152919, 1594209183822231729907291317057439] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3877
  · exact prime_27539
  · exact prime_22152919
  · exact prime_1594209183822231729907291317057439

private theorem prime_723698651411584132197040916589655863237485322444530597 : Nat.Prime 723698651411584132197040916589655863237485322444530597 := by
  apply CatalanWindow.Lucas.prime_of_cert 723698651411584132197040916589655863237485322444530597 2 [2, 2, 101, 11618247235516665900685591, 154182748848481281366766739] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11618247235516665900685591
  · exact prime_154182748848481281366766739

private theorem prime_9507242001958655196257311424151807474529847874971157187 : Nat.Prime 9507242001958655196257311424151807474529847874971157187 := by
  apply CatalanWindow.Lucas.prime_of_cert 9507242001958655196257311424151807474529847874971157187 2 [2, 3, 23, 67, 1063, 896299, 139137743, 1558007197, 4978517860904347202977033] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1063
  · exact prime_896299
  · exact prime_139137743
  · exact prime_1558007197
  · exact prime_4978517860904347202977033

private theorem prime_70040100907073763465819622447106126132666975267742748177 : Nat.Prime 70040100907073763465819622447106126132666975267742748177 := by
  apply CatalanWindow.Lucas.prime_of_cert 70040100907073763465819622447106126132666975267742748177 5 [2, 2, 2, 2, 3, 3, 4012046856965416219661, 121232280422653438937887156841789] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_4012046856965416219661
  · exact prime_121232280422653438937887156841789

private theorem prime_94316831527328041880860409935058866254956493454221581203 : Nat.Prime 94316831527328041880860409935058866254956493454221581203 := by
  apply CatalanWindow.Lucas.prime_of_cert 94316831527328041880860409935058866254956493454221581203 2 [2, 3, 3, 313, 421, 47917, 150423491, 2893073213, 62011267459, 30750695913396757] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_47917
  · exact prime_150423491
  · exact prime_2893073213
  · exact prime_62011267459
  · exact prime_30750695913396757

private theorem prime_10084017008769013298033568131760264798351120482942089338599 : Nat.Prime 10084017008769013298033568131760264798351120482942089338599 := by
  apply CatalanWindow.Lucas.prime_of_cert 10084017008769013298033568131760264798351120482942089338599 13 [2, 6967, 723698651411584132197040916589655863237485322444530597] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime_6967
  · exact prime_723698651411584132197040916589655863237485322444530597

private theorem prime_55507167885652880219515977015964424251639412243196627223211 : Nat.Prime 55507167885652880219515977015964424251639412243196627223211 := by
  apply CatalanWindow.Lucas.prime_of_cert 55507167885652880219515977015964424251639412243196627223211 2 [2, 5, 2879, 2637707, 730938524739027568386881942504675752821628088557] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2879
  · exact prime_2637707
  · exact prime_730938524739027568386881942504675752821628088557

private theorem prime_153903431375830662842932524358501465860121457955988249070227 : Nat.Prime 153903431375830662842932524358501465860121457955988249070227 := by
  apply CatalanWindow.Lucas.prime_of_cert 153903431375830662842932524358501465860121457955988249070227 2 [2, 3, 367, 83759826361, 72612932236721, 11491619699745029354566969590373] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_83759826361
  · exact prime_72612932236721
  · exact prime_11491619699745029354566969590373

private theorem prime_385999554067876201612652033617375005440233495347879403746539 : Nat.Prime 385999554067876201612652033617375005440233495347879403746539 := by
  apply CatalanWindow.Lucas.prime_of_cert 385999554067876201612652033617375005440233495347879403746539 2 [2, 157, 20030383, 1210729566341, 101210447283553, 500835850954182049257163] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_20030383
  · exact prime_1210729566341
  · exact prime_101210447283553
  · exact prime_500835850954182049257163

private theorem prime_2305494707523298414105816148302960953360431182568616322107539 : Nat.Prime 2305494707523298414105816148302960953360431182568616322107539 := by
  apply CatalanWindow.Lucas.prime_of_cert 2305494707523298414105816148302960953360431182568616322107539 2 [2, 7, 839, 1063, 1722013, 713605111, 150261074781099229788903988119383459917] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1063
  · exact prime_1722013
  · exact prime_713605111
  · exact prime_150261074781099229788903988119383459917

private theorem prime_2545465080419779814632924783249030341257521723114932169347029 : Nat.Prime 2545465080419779814632924783249030341257521723114932169347029 := by
  apply CatalanWindow.Lucas.prime_of_cert 2545465080419779814632924783249030341257521723114932169347029 2 [2, 2, 167, 43649, 87300429968482236927080274944018936213720753975848579] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_43649
  · exact prime_87300429968482236927080274944018936213720753975848579

private theorem prime_138135270436498372746158705838787881313338912770955647593794001 : Nat.Prime 138135270436498372746158705838787881313338912770955647593794001 := by
  apply CatalanWindow.Lucas.prime_of_cert 138135270436498372746158705838787881313338912770955647593794001 7 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 607, 186879037, 31170975664823699, 241151458592012756911739080057] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_186879037
  · exact prime_31170975664823699
  · exact prime_241151458592012756911739080057

private theorem prime_212948942236454371408789458613467206407994814266391303158876323 : Nat.Prime 212948942236454371408789458613467206407994814266391303158876323 := by
  apply CatalanWindow.Lucas.prime_of_cert 212948942236454371408789458613467206407994814266391303158876323 5 [2, 3, 506731, 70040100907073763465819622447106126132666975267742748177] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_506731
  · exact prime_70040100907073763465819622447106126132666975267742748177

private theorem prime_31162916648190266542768863525278127850139287727050930798472953109 : Nat.Prime 31162916648190266542768863525278127850139287727050930798472953109 := by
  apply CatalanWindow.Lucas.prime_of_cert 31162916648190266542768863525278127850139287727050930798472953109 2 [2, 2, 864107167421, 14013004682909, 643397297164665023191804973702489648893] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_864107167421
  · exact prime_14013004682909
  · exact prime_643397297164665023191804973702489648893

private theorem prime_13063573580994622336617688791295795209829878696941903871934854424800859 : Nat.Prime 13063573580994622336617688791295795209829878696941903871934854424800859 := by
  apply CatalanWindow.Lucas.prime_of_cert 13063573580994622336617688791295795209829878696941903871934854424800859 2 [2, 3, 11, 23, 88924310714098333, 96776456612561959261734337196437827806590502047607] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_88924310714098333
  · exact prime_96776456612561959261734337196437827806590502047607

private theorem prime_290121231491593196150214491586896275523430490502675842021217894495896891 : Nat.Prime 290121231491593196150214491586896275523430490502675842021217894495896891 := by
  apply CatalanWindow.Lucas.prime_of_cert 290121231491593196150214491586896275523430490502675842021217894495896891 10 [2, 3, 5, 11, 11, 281, 3384973, 60172083706190452569785129, 1396420794588660929952687845121239] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3384973
  · exact prime_60172083706190452569785129
  · exact prime_1396420794588660929952687845121239

private theorem prime_916061906361661852548641489260307155486717723958841174925394912402519747 : Nat.Prime 916061906361661852548641489260307155486717723958841174925394912402519747 := by
  apply CatalanWindow.Lucas.prime_of_cert 916061906361661852548641489260307155486717723958841174925394912402519747 2 [2, 73, 173, 617, 9859214163174612589, 1912844619887054712917, 3116870126568426462058597] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_9859214163174612589
  · exact prime_1912844619887054712917
  · exact prime_3116870126568426462058597

private theorem prime_1305173076805500415496094018551120336483957679944249762885927900124562907 : Nat.Prime 1305173076805500415496094018551120336483957679944249762885927900124562907 := by
  apply CatalanWindow.Lucas.prime_of_cert 1305173076805500415496094018551120336483957679944249762885927900124562907 2 [2, 7, 605747691977, 153903431375830662842932524358501465860121457955988249070227] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_605747691977
  · exact prime_153903431375830662842932524358501465860121457955988249070227

private theorem prime_2721994769287685706664997091709686018567148046471142197198339766349581047 : Nat.Prime 2721994769287685706664997091709686018567148046471142197198339766349581047 := by
  apply CatalanWindow.Lucas.prime_of_cert 2721994769287685706664997091709686018567148046471142197198339766349581047 5 [2, 131, 4081491077, 2545465080419779814632924783249030341257521723114932169347029] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_4081491077
  · exact prime_2545465080419779814632924783249030341257521723114932169347029

private theorem prime_3023212440947695985496624038993517544132603620835282221991478664502180469299 : Nat.Prime 3023212440947695985496624038993517544132603620835282221991478664502180469299 := by
  apply CatalanWindow.Lucas.prime_of_cert 3023212440947695985496624038993517544132603620835282221991478664502180469299 2 [2, 3, 30108613, 11755425070093899749793013, 1423601144820324316193818667921523381154907] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_30108613
  · exact prime_11755425070093899749793013
  · exact prime_1423601144820324316193818667921523381154907

private theorem prime_8881143554798671860496227306685847757684738546970533513004522290027876073379 : Nat.Prime 8881143554798671860496227306685847757684738546970533513004522290027876073379 := by
  apply CatalanWindow.Lucas.prime_of_cert 8881143554798671860496227306685847757684738546970533513004522290027876073379 2 [2, 439, 152633303785765518692609, 66271235829443260395670627946952565426007759578039] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_152633303785765518692609
  · exact prime_66271235829443260395670627946952565426007759578039

private theorem prime_267612376712808498343559609737780428793112750693753460578346842013033867511253 : Nat.Prime 267612376712808498343559609737780428793112750693753460578346842013033867511253 := by
  apply CatalanWindow.Lucas.prime_of_cert 267612376712808498343559609737780428793112750693753460578346842013033867511253 2 [2, 2, 43, 317, 641, 62459, 5695853, 120426084547, 25370327149195436917, 7044659778073417486516760011] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_62459
  · exact prime_5695853
  · exact prime_120426084547
  · exact prime_25370327149195436917
  · exact prime_7044659778073417486516760011

private theorem prime_607252399036491936997050793793847655617141608732652364706999592227221214758751 : Nat.Prime 607252399036491936997050793793847655617141608732652364706999592227221214758751 := by
  apply CatalanWindow.Lucas.prime_of_cert 607252399036491936997050793793847655617141608732652364706999592227221214758751 7 [2, 5, 5, 5, 5, 19, 23, 122173, 7399753060317755491, 1229660787239005299040877103299536551304853109877] (by decide +kernel)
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
  · exact prime_122173
  · exact prime_7399753060317755491
  · exact prime_1229660787239005299040877103299536551304853109877

private theorem prime_118571099379011784113736688648896417641748464297615937576404566024103044751294461 : Nat.Prime 118571099379011784113736688648896417641748464297615937576404566024103044751294461 := by
  apply CatalanWindow.Lucas.prime_of_cert 118571099379011784113736688648896417641748464297615937576404566024103044751294461 2 [2, 2, 3, 3, 5, 7, 13, 17, 23, 67, 89, 241, 353, 397, 683, 2113, 7393, 20857, 312709, 599479, 4327489, 1761345169, 2931542417, 98618273953] (by decide +kernel)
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
  · exact prime_2113
  · exact prime_7393
  · exact prime_20857
  · exact prime_312709
  · exact prime_599479
  · exact prime_4327489
  · exact prime_1761345169
  · exact prime_2931542417
  · exact prime_98618273953

private def factors264 : CatalanWindow.Verifier.Factors := [(19,1), (28169668365514824313533817,1), (110767796355785631383830991120598272942711083539320423,1)]

private theorem primes264 : ∀ z ∈ factors264, Nat.Prime z.1 := by
  intro z hz
  simp only [factors264, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · norm_num
  · exact prime_28169668365514824313533817
  · exact prime_110767796355785631383830991120598272942711083539320423

theorem exact264 : 1 * a (2^264-2) = 64 * a (2^264-1) :=
  CatalanWindow.Verifier.reduced_ratio 264 64 1 132 factors264 primes264
    (by decide +kernel) (by decide +kernel)

theorem comparison264 : a (2^264-1) < a (2^264-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 264 64 1 (by decide) exact264

private def factors265 : CatalanWindow.Verifier.Factors := [(118571099379011784113736688648896417641748464297615937576404566024103044751294461,1)]

private theorem primes265 : ∀ z ∈ factors265, Nat.Prime z.1 := by
  intro z hz
  simp only [factors265, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl
  · exact prime_118571099379011784113736688648896417641748464297615937576404566024103044751294461

theorem exact265 : 2 * a (2^265-2) = 265 * a (2^265-1) :=
  CatalanWindow.Verifier.reduced_ratio 265 265 2 1 factors265 primes265
    (by decide +kernel) (by decide +kernel)

theorem comparison265 : a (2^265-1) < a (2^265-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 265 265 2 (by decide) exact265

private def factors266 : CatalanWindow.Verifier.Factors := [(5,2), (76147,1), (61439128812245652837643,1), (2027547263987798802670961107384263330522826934453717,1)]

private theorem primes266 : ∀ z ∈ factors266, Nat.Prime z.1 := by
  intro z hz
  simp only [factors266, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_76147
  · exact prime_61439128812245652837643
  · exact prime_2027547263987798802670961107384263330522826934453717

theorem exact266 : 405 * a (2^266-2) = 30856 * a (2^266-1) :=
  CatalanWindow.Verifier.reduced_ratio 266 30856 405 8 factors266 primes266
    (by decide +kernel) (by decide +kernel)

theorem comparison266 : a (2^266-1) < a (2^266-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 266 30856 405 (by decide) exact266

private def factors267 : CatalanWindow.Verifier.Factors := [(11,1), (13,1), (1012463,1), (4614937,1), (2005011971377880786999,1), (354030674639678024659229143552709469591249059,1)]

private theorem primes267 : ∀ z ∈ factors267, Nat.Prime z.1 := by
  intro z hz
  simp only [factors267, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_1012463
  · exact prime_4614937
  · exact prime_2005011971377880786999
  · exact prime_354030674639678024659229143552709469591249059

theorem exact267 : 258 * a (2^267-2) = 15575 * a (2^267-1) :=
  CatalanWindow.Verifier.reduced_ratio 267 15575 258 1512 factors267 primes267
    (by decide +kernel) (by decide +kernel)

theorem comparison267 : a (2^267-1) < a (2^267-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 267 15575 258 (by decide) exact267

private def factors268 : CatalanWindow.Verifier.Factors := [(101,1), (4852089454632376114362058674979,1), (1935613581665529152852099789237771846395236454771,1)]

private theorem primes268 : ∀ z ∈ factors268, Nat.Prime z.1 := by
  intro z hz
  simp only [factors268, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · norm_num
  · exact prime_4852089454632376114362058674979
  · exact prime_1935613581665529152852099789237771846395236454771

theorem exact268 : 15 * a (2^268-2) = 1273 * a (2^268-1) :=
  CatalanWindow.Verifier.reduced_ratio 268 1273 15 8 factors268 primes268
    (by decide +kernel) (by decide +kernel)

theorem comparison268 : a (2^268-1) < a (2^268-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 268 1273 15 (by decide) exact268

private def factors269 : CatalanWindow.Verifier.Factors := [(2070970943,1), (916061906361661852548641489260307155486717723958841174925394912402519747,1)]

private theorem primes269 : ∀ z ∈ factors269, Nat.Prime z.1 := by
  intro z hz
  simp only [factors269, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime_2070970943
  · exact prime_916061906361661852548641489260307155486717723958841174925394912402519747

theorem exact269 : 8 * a (2^269-2) = 807 * a (2^269-1) :=
  CatalanWindow.Verifier.reduced_ratio 269 807 8 1 factors269 primes269
    (by decide +kernel) (by decide +kernel)

theorem comparison269 : a (2^269-1) < a (2^269-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 269 807 8 (by decide) exact269

private def factors270 : CatalanWindow.Verifier.Factors := [(5,1), (389,1), (431,1), (15601,1), (290121231491593196150214491586896275523430490502675842021217894495896891,1)]

private theorem primes270 : ∀ z ∈ factors270, Nat.Prime z.1 := by
  intro z hz
  simp only [factors270, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_15601
  · exact prime_290121231491593196150214491586896275523430490502675842021217894495896891

theorem exact270 : 119 * a (2^270-2) = 12636 * a (2^270-1) :=
  CatalanWindow.Verifier.reduced_ratio 270 12636 119 2640 factors270 primes270
    (by decide +kernel) (by decide +kernel)

theorem comparison270 : a (2^270-1) < a (2^270-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 270 12636 119 (by decide) exact270

private def factors271 : CatalanWindow.Verifier.Factors := [(23,1), (47,1), (227,2), (193627741,1), (355354013180483,1), (1979942641681172434729890908011199071218722060894219,1)]

private theorem primes271 : ∀ z ∈ factors271, Nat.Prime z.1 := by
  intro z hz
  simp only [factors271, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_193627741
  · exact prime_355354013180483
  · exact prime_1979942641681172434729890908011199071218722060894219

theorem exact271 : 24840 * a (2^271-2) = 1595377 * a (2^271-1) :=
  CatalanWindow.Verifier.reduced_ratio 271 1595377 24840 30 factors271 primes271
    (by decide +kernel) (by decide +kernel)

theorem comparison271 : a (2^271-1) < a (2^271-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 271 1595377 24840 (by decide) exact271

private def factors272 : CatalanWindow.Verifier.Factors := [(56713,1), (267612376712808498343559609737780428793112750693753460578346842013033867511253,1)]

private theorem primes272 : ∀ z ∈ factors272, Nat.Prime z.1 := by
  intro z hz
  simp only [factors272, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime_56713
  · exact prime_267612376712808498343559609737780428793112750693753460578346842013033867511253

theorem exact272 : 3 * a (2^272-2) = 374 * a (2^272-1) :=
  CatalanWindow.Verifier.reduced_ratio 272 374 3 8 factors272 primes272
    (by decide +kernel) (by decide +kernel)

theorem comparison272 : a (2^272-1) < a (2^272-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 272 374 3 (by decide) exact272

private def factors273 : CatalanWindow.Verifier.Factors := [(3010129932806653075210619,1), (10084017008769013298033568131760264798351120482942089338599,1)]

private theorem primes273 : ∀ z ∈ factors273, Nat.Prime z.1 := by
  intro z hz
  simp only [factors273, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime_3010129932806653075210619
  · exact prime_10084017008769013298033568131760264798351120482942089338599

theorem exact273 : 4 * a (2^273-2) = 273 * a (2^273-1) :=
  CatalanWindow.Verifier.reduced_ratio 273 273 4 1 factors273 primes273
    (by decide +kernel) (by decide +kernel)

theorem comparison273 : a (2^273-1) < a (2^273-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 273 273 4 (by decide) exact273

private def factors274 : CatalanWindow.Verifier.Factors := [(5,1), (8112467497373,1), (17473133508259417,1), (55707666628406193993749711,1), (1537588316101023685570215163,1)]

private theorem primes274 : ∀ z ∈ factors274, Nat.Prime z.1 := by
  intro z hz
  simp only [factors274, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_8112467497373
  · exact prime_17473133508259417
  · exact prime_55707666628406193993749711
  · exact prime_1537588316101023685570215163

theorem exact274 : 49 * a (2^274-2) = 2466 * a (2^274-1) :=
  CatalanWindow.Verifier.reduced_ratio 274 2466 49 96 factors274 primes274
    (by decide +kernel) (by decide +kernel)

theorem comparison274 : a (2^274-1) < a (2^274-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 274 2466 49 (by decide) exact274

private def factors275 : CatalanWindow.Verifier.Factors := [(2267,1), (15794983571,1), (7172895177104937152863597,1), (472730496784237941410822264147481185833429777,1)]

private theorem primes275 : ∀ z ∈ factors275, Nat.Prime z.1 := by
  intro z hz
  simp only [factors275, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact prime_2267
  · exact prime_15794983571
  · exact prime_7172895177104937152863597
  · exact prime_472730496784237941410822264147481185833429777

theorem exact275 : 448 * a (2^275-2) = 37125 * a (2^275-1) :=
  CatalanWindow.Verifier.reduced_ratio 275 37125 448 2 factors275 primes275
    (by decide +kernel) (by decide +kernel)

theorem comparison275 : a (2^275-1) < a (2^275-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 275 37125 448 (by decide) exact275

private def factors276 : CatalanWindow.Verifier.Factors := [(53,1), (4243,1), (762121,1), (1003679,1), (3987439901,1), (18595208925812646433,1), (19039078250208305708922210981007861513,1)]

private theorem primes276 : ∀ z ∈ factors276, Nat.Prime z.1 := by
  intro z hz
  simp only [factors276, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_4243
  · exact prime_762121
  · exact prime_1003679
  · exact prime_3987439901
  · exact prime_18595208925812646433
  · exact prime_19039078250208305708922210981007861513

theorem exact276 : 49 * a (2^276-2) = 1716 * a (2^276-1) :=
  CatalanWindow.Verifier.reduced_ratio 276 1716 49 5520 factors276 primes276
    (by decide +kernel) (by decide +kernel)

theorem comparison276 : a (2^276-1) < a (2^276-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 276 1716 49 (by decide) exact276

private def factors277 : CatalanWindow.Verifier.Factors := [(11,1), (37,1), (914273809,1), (1305173076805500415496094018551120336483957679944249762885927900124562907,1)]

private theorem primes277 : ∀ z ∈ factors277, Nat.Prime z.1 := by
  intro z hz
  simp only [factors277, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_914273809
  · exact prime_1305173076805500415496094018551120336483957679944249762885927900124562907

theorem exact277 : 4784 * a (2^277-2) = 519375 * a (2^277-1) :=
  CatalanWindow.Verifier.reduced_ratio 277 519375 4784 3 factors277 primes277
    (by decide +kernel) (by decide +kernel)

theorem comparison277 : a (2^277-1) < a (2^277-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 277 519375 4784 (by decide) exact277

private def factors278 : CatalanWindow.Verifier.Factors := [(5,1), (191,1), (10783909039190448384076829,1), (94316831527328041880860409935058866254956493454221581203,1)]

private theorem primes278 : ∀ z ∈ factors278, Nat.Prime z.1 := by
  intro z hz
  simp only [factors278, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_10783909039190448384076829
  · exact prime_94316831527328041880860409935058866254956493454221581203

theorem exact278 : 639 * a (2^278-2) = 55600 * a (2^278-1) :=
  CatalanWindow.Verifier.reduced_ratio 278 55600 639 14 factors278 primes278
    (by decide +kernel) (by decide +kernel)

theorem comparison278 : a (2^278-1) < a (2^278-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 278 55600 639 (by decide) exact278

private def factors279 : CatalanWindow.Verifier.Factors := [(13,2), (635471,1), (467076998869382610055641790646483,1), (38728249198379579619969861281792578616158969,1)]

private theorem primes279 : ∀ z ∈ factors279, Nat.Prime z.1 := by
  intro z hz
  simp only [factors279, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_635471
  · exact prime_467076998869382610055641790646483
  · exact prime_38728249198379579619969861281792578616158969

theorem exact279 : 602 * a (2^279-2) = 34317 * a (2^279-1) :=
  CatalanWindow.Verifier.reduced_ratio 279 34317 602 2 factors279 primes279
    (by decide +kernel) (by decide +kernel)

theorem comparison279 : a (2^279-1) < a (2^279-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 279 34317 602 (by decide) exact279

private def factors280 : CatalanWindow.Verifier.Factors := [(408671387943108191027688932927,1), (9507242001958655196257311424151807474529847874971157187,1)]

private theorem primes280 : ∀ z ∈ factors280, Nat.Prime z.1 := by
  intro z hz
  simp only [factors280, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime_408671387943108191027688932927
  · exact prime_9507242001958655196257311424151807474529847874971157187

theorem exact280 : 3 * a (2^280-2) = 280 * a (2^280-1) :=
  CatalanWindow.Verifier.reduced_ratio 280 280 3 2 factors280 primes280
    (by decide +kernel) (by decide +kernel)

theorem comparison280 : a (2^280-1) < a (2^280-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 280 280 3 (by decide) exact280

private def factors281 : CatalanWindow.Verifier.Factors := [(59,1), (107,1), (2027,1), (607252399036491936997050793793847655617141608732652364706999592227221214758751,1)]

private theorem primes281 : ∀ z ∈ factors281, Nat.Prime z.1 := by
  intro z hz
  simp only [factors281, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2027
  · exact prime_607252399036491936997050793793847655617141608732652364706999592227221214758751

theorem exact281 : 2431 * a (2^281-2) = 281000 * a (2^281-1) :=
  CatalanWindow.Verifier.reduced_ratio 281 281000 2431 4 factors281 primes281
    (by decide +kernel) (by decide +kernel)

theorem comparison281 : a (2^281-1) < a (2^281-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 281 281000 2431 (by decide) exact281

private def factors282 : CatalanWindow.Verifier.Factors := [(5,1), (19,1), (23,1), (33401182656546939431,1), (212948942236454371408789458613467206407994814266391303158876323,1)]

private theorem primes282 : ∀ z ∈ factors282, Nat.Prime z.1 := by
  intro z hz
  simp only [factors282, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_33401182656546939431
  · exact prime_212948942236454371408789458613467206407994814266391303158876323

theorem exact282 : 1272 * a (2^282-2) = 124033 * a (2^282-1) :=
  CatalanWindow.Verifier.reduced_ratio 282 124033 1272 360 factors282 primes282
    (by decide +kernel) (by decide +kernel)

theorem comparison282 : a (2^282-1) < a (2^282-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 282 124033 1272 (by decide) exact282

private def factors283 : CatalanWindow.Verifier.Factors := [(1151,1), (20593,1), (159088717,1), (5863552324458682514663,1), (1405800330333851420636803652319338188633867614121,1)]

private theorem primes283 : ∀ z ∈ factors283, Nat.Prime z.1 := by
  intro z hz
  simp only [factors283, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact prime_1151
  · exact prime_20593
  · exact prime_159088717
  · exact prime_5863552324458682514663
  · exact prime_1405800330333851420636803652319338188633867614121

theorem exact283 : 63 * a (2^283-2) = 4811 * a (2^283-1) :=
  CatalanWindow.Verifier.reduced_ratio 283 4811 63 144 factors283 primes283
    (by decide +kernel) (by decide +kernel)

theorem comparison283 : a (2^283-1) < a (2^283-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 283 4811 63 (by decide) exact283

private def factors284 : CatalanWindow.Verifier.Factors := [(29,1), (4799,1), (6581,1), (8693,1), (120991748587,1), (2232029057429999772325729,1), (28912313783457825489466114212790681061,1)]

private theorem primes284 : ∀ z ∈ factors284, Nat.Prime z.1 := by
  intro z hz
  simp only [factors284, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_4799
  · exact prime_6581
  · exact prime_8693
  · exact prime_120991748587
  · exact prime_2232029057429999772325729
  · exact prime_28912313783457825489466114212790681061

theorem exact284 : 3861 * a (2^284-2) = 181760 * a (2^284-1) :=
  CatalanWindow.Verifier.reduced_ratio 284 181760 3861 264 factors284 primes284
    (by decide +kernel) (by decide +kernel)

theorem comparison284 : a (2^284-1) < a (2^284-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 284 181760 3861 (by decide) exact284

private def factors285 : CatalanWindow.Verifier.Factors := [(179,1), (239,1), (55487,1), (85210324931,1), (1965027863636852423,1), (312806413638366750800158403702068227763702463651,1)]

private theorem primes285 : ∀ z ∈ factors285, Nat.Prime z.1 := by
  intro z hz
  simp only [factors285, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_55487
  · exact prime_85210324931
  · exact prime_1965027863636852423
  · exact prime_312806413638366750800158403702068227763702463651

theorem exact285 : 352 * a (2^285-2) = 26163 * a (2^285-1) :=
  CatalanWindow.Verifier.reduced_ratio 285 26163 352 630 factors285 primes285
    (by decide +kernel) (by decide +kernel)

theorem comparison285 : a (2^285-1) < a (2^285-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 285 26163 352 (by decide) exact285

private def factors286 : CatalanWindow.Verifier.Factors := [(5,2), (327409,1), (864379,1), (254430601151,1), (138135270436498372746158705838787881313338912770955647593794001,1)]

private theorem primes286 : ∀ z ∈ factors286, Nat.Prime z.1 := by
  intro z hz
  simp only [factors286, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_327409
  · exact prime_864379
  · exact prime_254430601151
  · exact prime_138135270436498372746158705838787881313338912770955647593794001

theorem exact286 : 875 * a (2^286-2) = 69498 * a (2^286-1) :=
  CatalanWindow.Verifier.reduced_ratio 286 69498 875 32 factors286 primes286
    (by decide +kernel) (by decide +kernel)

theorem comparison286 : a (2^286-1) < a (2^286-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 286 69498 875 (by decide) exact286

private def factors287 : CatalanWindow.Verifier.Factors := [(11,1), (814511080859279290881044293,1), (55507167885652880219515977015964424251639412243196627223211,1)]

private theorem primes287 : ∀ z ∈ factors287, Nat.Prime z.1 := by
  intro z hz
  simp only [factors287, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · norm_num
  · exact prime_814511080859279290881044293
  · exact prime_55507167885652880219515977015964424251639412243196627223211

theorem exact287 : 117 * a (2^287-2) = 10906 * a (2^287-1) :=
  CatalanWindow.Verifier.reduced_ratio 287 10906 117 2 factors287 primes287
    (by decide +kernel) (by decide +kernel)

theorem comparison287 : a (2^287-1) < a (2^287-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 287 10906 117 (by decide) exact287

private def factors288 : CatalanWindow.Verifier.Factors := [(283661761,1), (4892484882635243932925079390383,1), (716701741544081678389507588025314355434995263443,1)]

private theorem primes288 : ∀ z ∈ factors288, Nat.Prime z.1 := by
  intro z hz
  simp only [factors288, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact prime_283661761
  · exact prime_4892484882635243932925079390383
  · exact prime_716701741544081678389507588025314355434995263443

theorem exact288 : 5 * a (2^288-2) = 384 * a (2^288-1) :=
  CatalanWindow.Verifier.reduced_ratio 288 384 5 6 factors288 primes288
    (by decide +kernel) (by decide +kernel)

theorem comparison288 : a (2^288-1) < a (2^288-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 288 384 5 (by decide) exact288

private def factors289 : CatalanWindow.Verifier.Factors := [(173099,1), (89995345026697224657610733041,1), (127698012314263182012041323095412007799755470655218919,1)]

private theorem primes289 : ∀ z ∈ factors289, Nat.Prime z.1 := by
  intro z hz
  simp only [factors289, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact prime_173099
  · exact prime_89995345026697224657610733041
  · exact prime_127698012314263182012041323095412007799755470655218919

theorem exact289 : 36 * a (2^289-2) = 3179 * a (2^289-1) :=
  CatalanWindow.Verifier.reduced_ratio 289 3179 36 2 factors289 primes289
    (by decide +kernel) (by decide +kernel)

theorem comparison289 : a (2^289-1) < a (2^289-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 289 3179 36 (by decide) exact289

private def factors290 : CatalanWindow.Verifier.Factors := [(5,1), (1367,1), (35831,1), (521306562706373,1), (31162916648190266542768863525278127850139287727050930798472953109,1)]

private theorem primes290 : ∀ z ∈ factors290, Nat.Prime z.1 := by
  intro z hz
  simp only [factors290, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_1367
  · exact prime_35831
  · exact prime_521306562706373
  · exact prime_31162916648190266542768863525278127850139287727050930798472953109

theorem exact290 : 207 * a (2^290-2) = 19720 * a (2^290-1) :=
  CatalanWindow.Verifier.reduced_ratio 290 19720 207 440 factors290 primes290
    (by decide +kernel) (by decide +kernel)

theorem comparison290 : a (2^290-1) < a (2^290-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 290 19720 207 (by decide) exact290

private def factors291 : CatalanWindow.Verifier.Factors := [(13,1), (1381,1), (16487,1), (82981,1), (205201,1), (460403,1), (751823,1), (5951987,1), (5145203886299,1), (148937346647745328610029734056225224859,1)]

private theorem primes291 : ∀ z ∈ factors291, Nat.Prime z.1 := by
  intro z hz
  simp only [factors291, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_1381
  · exact prime_16487
  · exact prime_82981
  · exact prime_205201
  · exact prime_460403
  · exact prime_751823
  · exact prime_5951987
  · exact prime_5145203886299
  · exact prime_148937346647745328610029734056225224859

theorem exact291 : 7 * a (2^291-2) = 388 * a (2^291-1) :=
  CatalanWindow.Verifier.reduced_ratio 291 388 7 239500800 factors291 primes291
    (by decide +kernel) (by decide +kernel)

theorem comparison291 : a (2^291-1) < a (2^291-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 291 388 7 (by decide) exact291

private def factors292 : CatalanWindow.Verifier.Factors := [(1218222829032475271,1), (13063573580994622336617688791295795209829878696941903871934854424800859,1)]

private theorem primes292 : ∀ z ∈ factors292, Nat.Prime z.1 := by
  intro z hz
  simp only [factors292, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime_1218222829032475271
  · exact prime_13063573580994622336617688791295795209829878696941903871934854424800859

theorem exact292 : 3 * a (2^292-2) = 292 * a (2^292-1) :=
  CatalanWindow.Verifier.reduced_ratio 292 292 3 2 factors292 primes292
    (by decide +kernel) (by decide +kernel)

theorem comparison292 : a (2^292-1) < a (2^292-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 292 292 3 (by decide) exact292

private def factors293 : CatalanWindow.Verifier.Factors := [(23,1), (7177,1), (20082674063,1), (792711567467,1), (55611835363244816598049055327,1), (217793031101982009086391053943433,1)]

private theorem primes293 : ∀ z ∈ factors293, Nat.Prime z.1 := by
  intro z hz
  simp only [factors293, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_7177
  · exact prime_20082674063
  · exact prime_792711567467
  · exact prime_55611835363244816598049055327
  · exact prime_217793031101982009086391053943433

theorem exact293 : 481 * a (2^293-2) = 31644 * a (2^293-1) :=
  CatalanWindow.Verifier.reduced_ratio 293 31644 481 240 factors293 primes293
    (by decide +kernel) (by decide +kernel)

theorem comparison293 : a (2^293-1) < a (2^293-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 293 31644 481 (by decide) exact293

private def factors294 : CatalanWindow.Verifier.Factors := [(5,1), (47,1), (907,1), (2107247,1), (12702119,1), (1722555295763375455935380712901061,1), (6477520231494591685479380116440244249,1)]

private theorem primes294 : ∀ z ∈ factors294, Nat.Prime z.1 := by
  intro z hz
  simp only [factors294, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2107247
  · exact prime_12702119
  · exact prime_1722555295763375455935380712901061
  · exact prime_6477520231494591685479380116440244249

theorem exact294 : 56000 * a (2^294-2) = 2867157 * a (2^294-1) :=
  CatalanWindow.Verifier.reduced_ratio 294 2867157 56000 196 factors294 primes294
    (by decide +kernel) (by decide +kernel)

theorem comparison294 : a (2^294-1) < a (2^294-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 294 2867157 56000 (by decide) exact294

private def factors295 : CatalanWindow.Verifier.Factors := [(71,1), (1307,1), (154481291,1), (8881143554798671860496227306685847757684738546970533513004522290027876073379,1)]

private theorem primes295 : ∀ z ∈ factors295, Nat.Prime z.1 := by
  intro z hz
  simp only [factors295, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_1307
  · exact prime_154481291
  · exact prime_8881143554798671860496227306685847757684738546970533513004522290027876073379

theorem exact295 : 377 * a (2^295-2) = 43365 * a (2^295-1) :=
  CatalanWindow.Verifier.reduced_ratio 295 43365 377 16 factors295 primes295
    (by decide +kernel) (by decide +kernel)

theorem comparison295 : a (2^295-1) < a (2^295-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 295 43365 377 (by decide) exact295

private def factors296 : CatalanWindow.Verifier.Factors := [(167,1), (307,1), (523,1), (90754516729378655041596518735170095841301,1), (104636674380326681655835463496135288746687,1)]

private theorem primes296 : ∀ z ∈ factors296, Nat.Prime z.1 := by
  intro z hz
  simp only [factors296, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_90754516729378655041596518735170095841301
  · exact prime_104636674380326681655835463496135288746687

theorem exact296 : 135 * a (2^296-2) = 11248 * a (2^296-1) :=
  CatalanWindow.Verifier.reduced_ratio 296 11248 135 272 factors296 primes296
    (by decide +kernel) (by decide +kernel)

theorem comparison296 : a (2^296-1) < a (2^296-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 296 11248 135 (by decide) exact296

private def factors297 : CatalanWindow.Verifier.Factors := [(11,1), (2293,1), (37019,1), (193974899,1), (1219572494713,1), (2305494707523298414105816148302960953360431182568616322107539,1)]

private theorem primes297 : ∀ z ∈ factors297, Nat.Prime z.1 := by
  intro z hz
  simp only [factors297, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_2293
  · exact prime_37019
  · exact prime_193974899
  · exact prime_1219572494713
  · exact prime_2305494707523298414105816148302960953360431182568616322107539

theorem exact297 : 328 * a (2^297-2) = 27225 * a (2^297-1) :=
  CatalanWindow.Verifier.reduced_ratio 297 27225 328 1728 factors297 primes297
    (by decide +kernel) (by decide +kernel)

theorem comparison297 : a (2^297-1) < a (2^297-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 297 27225 328 (by decide) exact297

private def factors298 : CatalanWindow.Verifier.Factors := [(5,1), (67379848956163,1), (3023212440947695985496624038993517544132603620835282221991478664502180469299,1)]

private theorem primes298 : ∀ z ∈ factors298, Nat.Prime z.1 := by
  intro z hz
  simp only [factors298, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · norm_num
  · exact prime_67379848956163
  · exact prime_3023212440947695985496624038993517544132603620835282221991478664502180469299

theorem exact298 : 335 * a (2^298-2) = 39336 * a (2^298-1) :=
  CatalanWindow.Verifier.reduced_ratio 298 39336 335 2 factors298 primes298
    (by decide +kernel) (by decide +kernel)

theorem comparison298 : a (2^298-1) < a (2^298-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 298 39336 335 (by decide) exact298

private def factors299 : CatalanWindow.Verifier.Factors := [(35963,1), (146742523486840382183999989,1), (385999554067876201612652033617375005440233495347879403746539,1)]

private theorem primes299 : ∀ z ∈ factors299, Nat.Prime z.1 := by
  intro z hz
  simp only [factors299, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact prime_35963
  · exact prime_146742523486840382183999989
  · exact prime_385999554067876201612652033617375005440233495347879403746539

theorem exact299 : 80 * a (2^299-2) = 8073 * a (2^299-1) :=
  CatalanWindow.Verifier.reduced_ratio 299 8073 80 1 factors299 primes299
    (by decide +kernel) (by decide +kernel)

theorem comparison299 : a (2^299-1) < a (2^299-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 299 8073 80 (by decide) exact299

private def factors300 : CatalanWindow.Verifier.Factors := [(19,1), (883,1), (142796149921,1), (428552549207,1), (382536557939737,1), (10373393764443747905132813025510846036397220660683,1)]

private theorem primes300 : ∀ z ∈ factors300, Nat.Prime z.1 := by
  intro z hz
  simp only [factors300, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_142796149921
  · exact prime_428552549207
  · exact prime_382536557939737
  · exact prime_10373393764443747905132813025510846036397220660683

theorem exact300 : 165 * a (2^300-2) = 9632 * a (2^300-1) :=
  CatalanWindow.Verifier.reduced_ratio 300 9632 165 600 factors300 primes300
    (by decide +kernel) (by decide +kernel)

theorem comparison300 : a (2^300-1) < a (2^300-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 300 9632 165 (by decide) exact300

private def factors301 : CatalanWindow.Verifier.Factors := [(38295395291,1), (71780231584568007924329281673352462589,1), (2964198468950769738271309862465234337782099,1)]

private theorem primes301 : ∀ z ∈ factors301, Nat.Prime z.1 := by
  intro z hz
  simp only [factors301, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact prime_38295395291
  · exact prime_71780231584568007924329281673352462589
  · exact prime_2964198468950769738271309862465234337782099

theorem exact301 : 6 * a (2^301-2) = 301 * a (2^301-1) :=
  CatalanWindow.Verifier.reduced_ratio 301 301 6 2 factors301 primes301
    (by decide +kernel) (by decide +kernel)

theorem comparison301 : a (2^301-1) < a (2^301-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 301 301 6 (by decide) exact301

private def factors302 : CatalanWindow.Verifier.Factors := [(5,1), (67,2), (266736095800247,1), (2721994769287685706664997091709686018567148046471142197198339766349581047,1)]

private theorem primes302 : ∀ z ∈ factors302, Nat.Prime z.1 := by
  intro z hz
  simp only [factors302, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_266736095800247
  · exact prime_2721994769287685706664997091709686018567148046471142197198339766349581047

theorem exact302 : 3472 * a (2^302-2) = 363457 * a (2^302-1) :=
  CatalanWindow.Verifier.reduced_ratio 302 363457 3472 6 factors302 primes302
    (by decide +kernel) (by decide +kernel)

theorem comparison302 : a (2^302-1) < a (2^302-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 302 363457 3472 (by decide) exact302

private def factors303 : CatalanWindow.Verifier.Factors := [(13,1), (4079,1), (22619,1), (71699,1), (16201904867,1), (713032971668702776823,1), (32806464872101543022213342293327341294601117139,1)]

private theorem primes303 : ∀ z ∈ factors303, Nat.Prime z.1 := by
  intro z hz
  simp only [factors303, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime_4079
  · exact prime_22619
  · exact prime_71699
  · exact prime_16201904867
  · exact prime_713032971668702776823
  · exact prime_32806464872101543022213342293327341294601117139

theorem exact303 : 8100 * a (2^303-2) = 501061 * a (2^303-1) :=
  CatalanWindow.Verifier.reduced_ratio 303 501061 8100 336 factors303 primes303
    (by decide +kernel) (by decide +kernel)

theorem comparison303 : a (2^303-1) < a (2^303-2) :=
  CatalanWindow.Verifier.comparison_of_ratio 303 501061 8100 (by decide) exact303

end CatalanWindow.Certificates

namespace CatalanWindow

/-- The Catalan divisor inequality at every exponent in the interval [264, 303]. -/
theorem range_264_303 (k : ℕ) (lo : 264 ≤ k) (hi : k ≤ 303) :
    a (2^k-1) < a (2^k-2) := by
  interval_cases k
  · exact Certificates.comparison264
  · exact Certificates.comparison265
  · exact Certificates.comparison266
  · exact Certificates.comparison267
  · exact Certificates.comparison268
  · exact Certificates.comparison269
  · exact Certificates.comparison270
  · exact Certificates.comparison271
  · exact Certificates.comparison272
  · exact Certificates.comparison273
  · exact Certificates.comparison274
  · exact Certificates.comparison275
  · exact Certificates.comparison276
  · exact Certificates.comparison277
  · exact Certificates.comparison278
  · exact Certificates.comparison279
  · exact Certificates.comparison280
  · exact Certificates.comparison281
  · exact Certificates.comparison282
  · exact Certificates.comparison283
  · exact Certificates.comparison284
  · exact Certificates.comparison285
  · exact Certificates.comparison286
  · exact Certificates.comparison287
  · exact Certificates.comparison288
  · exact Certificates.comparison289
  · exact Certificates.comparison290
  · exact Certificates.comparison291
  · exact Certificates.comparison292
  · exact Certificates.comparison293
  · exact Certificates.comparison294
  · exact Certificates.comparison295
  · exact Certificates.comparison296
  · exact Certificates.comparison297
  · exact Certificates.comparison298
  · exact Certificates.comparison299
  · exact Certificates.comparison300
  · exact Certificates.comparison301
  · exact Certificates.comparison302
  · exact Certificates.comparison303

#print axioms range_264_303

end CatalanWindow
