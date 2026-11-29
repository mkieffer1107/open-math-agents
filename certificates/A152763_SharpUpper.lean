import Mathlib

/-! Sharp upper bound on the quotient of successive Catalan divisor counts in
Jianing Song’s conjecture (OEIS A152763). For every k ≥ 3 the quotient is at
most k/2. Equality holds precisely when 2^(k+1)−3 is prime. The recurrence and
Catalan valuation induction adapt the project’s checked proof of A120069. -/

namespace CatalanSharp.Sequence

def a (n : ℕ) := (catalan n).divisors.card

end CatalanSharp.Sequence

namespace CatalanSharp.Structure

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

end CatalanSharp.Structure

namespace CatalanCarries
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
  have hn := CatalanSharp.Structure.catalan_ne_zero n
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
  rw [CatalanSharp.Structure.cardinal_on (m*d) (mul_ne_zero hm hd) S (by simp [S, Nat.primeFactors_mul hm hd]),
    CatalanSharp.Structure.cardinal_on d hd S hs', Nat.factorization_mul hm hd]
  simp only [Finsupp.add_apply]
  rw [← Finset.prod_sdiff hs, ← Finset.prod_sdiff hs]
  have e : (∏ p ∈ S \ m.primeFactors, (m.factorization p + d.factorization p + 1)) =
      ∏ p ∈ S \ m.primeFactors, (d.factorization p + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have z : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hp).2
    simp [z]
  rw [e]; ring

end CatalanCarries

namespace CatalanGrowth
open Finset

/-- Gain in the divisor count upon multiplication by a fixed integer. -/
noncomputable def gain (a d : ℕ) : ℝ :=
  ∏ p ∈ a.primeFactors, (1 + (a.factorization p : ℝ) / (d.factorization p + 1 : ℝ))

lemma product_linear {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1+f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self _ _)
    have tail (i) (hi : i ∈ s) : 0 ≤ f i := hf i (Finset.mem_insert_of_mem hi)
    have prod := ih tail
    have sum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg tail
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_nonneg hfa (show 0 ≤ (∏ i ∈ s, (1+f i)) - 1 by linarith)]

/-- A prime-by-prime bound on the old exponents gives a lower bound for the entire gain. -/
theorem gain_lower (a d y : ℕ) (ha : a≠0) (hy : 1<y)
    (bound : ∀ p ∈ a.primeFactors, p^(d.factorization p+1)≤y) :
    1 + Real.log a / Real.log y ≤ gain a d := by
  have ly : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast hy)
  have weight (p : ℕ) (hp : p ∈ a.primeFactors) :
      ((a.factorization p : ℝ)*Real.log p) / Real.log y ≤
        (a.factorization p : ℝ)/(d.factorization p + 1 : ℝ) := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have cast_bound : (p:ℝ)^(d.factorization p+1)≤(y:ℝ) := by exact_mod_cast bound p hp
    have h := Real.log_le_log (pow_pos (Nat.cast_pos.mpr pp.pos) _) cast_bound
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    apply (div_le_div_iff₀ ly (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤(a.factorization p : ℝ) by positivity)]
  have factor : ∏ p ∈ a.primeFactors, (p:ℝ)^(a.factorization p) = (a:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization ha).symm
  have log_factor : Real.log (a:ℝ) = ∑ p ∈ a.primeFactors, (a.factorization p : ℝ)*Real.log p := by
    rw [←factor,Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))]
    simp only [Real.log_pow]
  rw [log_factor,Finset.sum_div]
  exact (add_le_add (le_refl (1:ℝ)) (Finset.sum_le_sum weight)).trans
    (product_linear _ _ fun _ _ => by positivity)

end CatalanGrowth

namespace CatalanDigitBound
open Finset

/-- The units column produces no carry when an odd prime divides 2n+1. -/
lemma first_quotient_even (n p : ℕ) (hp : p.Prime) (hd : p ∣ 2*n+1) :
    Even ((2*n)/p) := by
  obtain ⟨m,hm⟩ := hd
  have mpos : 0 < m := by by_contra! h; simp [show m=0 by omega] at hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero mpos.ne'
  have odd : Odd (p*(b+1)) := hm ▸ (show Odd (2*n+1) from ⟨n,rfl⟩)
  have ob := (Nat.odd_mul.mp odd).2
  rw [Nat.odd_iff] at ob
  rw [Nat.mul_succ] at hm
  have pp := hp.pos
  have identity : 2*n=p-1 + b*p := by rw [mul_comm b p]; omega
  rw [identity,Nat.add_mul_div_right _ _ pp,Nat.div_eq_of_lt (by omega),zero_add,Nat.even_iff]
  omega

theorem prime_power_le_double (n p : ℕ) (hp : p.Prime) (hd : p ∣ 2*n+1) (small : p≤2*n) :
    p^(n.centralBinom.factorization p+1) ≤ 2*n := by
  have valuation := CatalanCarries.central_exponent p n _ hp (Nat.lt_succ_self _)
  let L := Nat.log p (2*n)
  have lp : 0<L := Nat.log_pos hp.one_lt small
  have base := first_quotient_even n p hp hd
  have subset : ((Ico 1 (L+1)).filter fun j => Odd ((2*n)/p^j)) ⊆ Icc 2 L := by
    intro j hj
    obtain ⟨bounds,odd⟩ := Finset.mem_filter.mp hj
    obtain ⟨one,top⟩ := Finset.mem_Ico.mp bounds
    have ne : j≠1 := by rintro rfl; simp only [pow_one] at odd; exact Nat.not_even_iff_odd.mpr odd base
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have bound := Finset.card_le_card subset
  rw [Nat.card_Icc] at bound
  change n.centralBinom.factorization p = ((Ico 1 (L+1)).filter fun j => Odd ((2*n)/p^j)).card at valuation
  calc
    _ ≤ p^L := Nat.pow_le_pow_right hp.pos (by omega)
    _ ≤ 2*n := Nat.pow_log_le_self _ (by have := hp.pos; omega)

theorem prime_power_le (n p : ℕ) (hp : p.Prime) (hd : p ∣ 2*n+1) :
    p^(n.centralBinom.factorization p+1) ≤ 2*n+1 := by
  have maxp := Nat.le_of_dvd (by omega : 0<2*n+1) hd
  have valuation := CatalanCarries.central_exponent p n _ hp (Nat.lt_succ_self _)
  by_cases small : p≤2*n
  · exact (prime_power_le_double n p hp hd small).trans (by omega)
  · have hz : Nat.log p (2*n)=0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
    rw [hz] at valuation
    simp at valuation
    simpa [valuation] using maxp

end CatalanDigitBound

namespace CatalanSharp
open Finset
open CatalanGrowth
open CatalanSharp.Structure
open CatalanSharp.Sequence

/-- A real expression for the ratio keeps the old Catalan factor out of all computations. -/
theorem card_gain (m d : ℕ) (hm : m≠0) (hd : d≠0) :
    ((m*d).divisors.card : ℝ) = d.divisors.card * gain m d := by
  have cross := CatalanCarries.count_product m d hm hd
  have eq : ((m*d).divisors.card : ℝ) * (∏ p ∈ m.primeFactors, ((d.factorization p : ℝ)+1)) =
      (d.divisors.card : ℝ) * ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + (d.factorization p : ℝ) +1) := by
    exact_mod_cast cross
  have conn (p : ℕ) : 1 + (m.factorization p : ℝ)/(d.factorization p+1 : ℝ) =
      ((m.factorization p : ℝ) + (d.factorization p : ℝ)+1)/(d.factorization p+1 : ℝ) := by
    field_simp
    ring
  unfold gain
  simp_rw [conn]
  rw [Finset.prod_div_distrib,←mul_div_assoc]
  exact (eq_div_iff (by positivity)).mpr eq

theorem double_le_count (n m d : ℕ) (he : m=2*n+1) (hn : 1<n) (hd : d≠0)
    (val : ∀ p ∈ m.primeFactors, d.factorization p=n.centralBinom.factorization p) :
    2*d.divisors.card ≤ (m*d).divisors.card ∧
      (2*d.divisors.card = (m*d).divisors.card ↔ m.Prime) := by
  have hm : m≠0 := by omega
  have dw : (0 : ℝ)<d.divisors.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hd⟩)
  have cg := card_gain m d hm hd
  by_cases prime : m.Prime
  · have vd : d.factorization m=0 := by
      have ip := Nat.mem_primeFactors.mpr ⟨prime,dvd_refl m,hm⟩
      rw [val m ip]
      have vv := CatalanCarries.central_exponent m n 1 prime (by
        rw [Nat.log_of_lt (by omega : 2*n < m)]
        decide)
      simpa using vv
    have gain_two : gain m d=2 := by
      norm_num [gain,prime.primeFactors,prime.factorization,vd]
    rw [gain_two] at cg
    have e : 2*d.divisors.card=(m*d).divisors.card := by
      exact_mod_cast (show (2:ℝ)*d.divisors.card=(m*d).divisors.card by linarith)
    exact ⟨e.le,iff_of_true e prime⟩
  · have h : 1+Real.log m/Real.log (2*n : ℕ) ≤ gain m d := by
      apply gain_lower m d (2*n) hm (by omega)
      intro p hp
      obtain ⟨pp,dvd,_⟩ := Nat.mem_primeFactors.mp hp
      have le := Nat.le_of_dvd (by omega : 0 < m) dvd
      have neq : p≠m := by rintro rfl; exact prime pp
      rw [val p hp]
      exact CatalanDigitBound.prime_power_le_double n p pp (he ▸ dvd) (by omega)
    have lnpos : 0<Real.log (2*n : ℕ) := Real.log_pos (by exact_mod_cast (show 1<2*n by omega))
    have lt : Real.log (2*n : ℕ)<Real.log (m:ℝ) := Real.log_lt_log
      (by exact_mod_cast (show 0<2*n by omega)) (by exact_mod_cast (show 2*n < m by omega))
    have rat : 1<Real.log m/Real.log (2*n : ℕ) := (one_lt_div lnpos).mpr lt
    have gt : 2 < gain m d := by linarith
    have strict : 2*d.divisors.card < (m*d).divisors.card := by
      exact_mod_cast (show (2:ℝ)*d.divisors.card < (m*d).divisors.card by nlinarith)
    exact ⟨strict.le,iff_of_false strict.ne prime⟩

/-- The conjectured ratio never exceeds k/2. Equality characterizes prime multipliers. -/
theorem sharp_upper (k : ℕ) (hk : 3≤k) :
    2*a (2^k-2) ≤ k*a (2^k-1) ∧
      (2*a (2^k-2) = k*a (2^k-1) ↔ (2^(k+1)-3).Prime) := by
  let n := 2^k-2
  let m := 2^(k+1)-3
  have pk : 2^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have he : m=2*n+1 := by dsimp [m,n]; rw [pow_succ]; omega
  obtain ⟨d,od,before,after⟩ := normalized k hk
  change catalan n = _ at before
  have dn : d≠0 := by rintro rfl; simp at od
  have base := double_le_count n m d he (by dsimp [n]; omega) dn (by
    intro p hp
    exact CatalanCarries.odd_part_exponent k p d hk (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) before)
  have prev : a (2^k-2) = k*d.divisors.card := by
    change (catalan n).divisors.card = _
    rw [before,((Nat.coprime_two_left.mpr od).pow_left (k-1)).card_divisors_mul,
      ←ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two,
      Nat.sub_add_cancel (by omega)]
  have next : a (2^k-1)=(m*d).divisors.card := by unfold a; rw [after]
  rw [prev,next,show 2*(k*d.divisors.card)=k*(2*d.divisors.card) by ring]
  exact ⟨Nat.mul_le_mul_left k base.1, fun e =>
    base.2.mp (Nat.eq_of_mul_eq_mul_left (by omega : 0<k) e),
    fun prime => congrArg (k*·) (base.2.mpr prime)⟩

end CatalanSharp

#print axioms CatalanSharp.double_le_count

#print axioms CatalanSharp.sharp_upper
