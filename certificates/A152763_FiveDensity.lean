import Mathlib

/-! In Song’s Catalan divisor conjecture, set k=4t+2 and let D be the odd
part of C_(2^k−2). The number of t<N with k≥3 and 5 not dividing D is at
most (N/5^h+1)·3^h for each h. Such exceptions have relative natural
density zero. The proof uses Kummer carries, lifting the exponent, and
a finite injection from the allowed base-five digits into base three.
The Catalan valuation proof adapts Left to Solve A120069. Source of the
conjecture: Jianing Song, OEIS A152763 (June 2022). -/

namespace CatalanFiveDensity.Structure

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

end CatalanFiveDensity.Structure

namespace CatalanFiveDensity.Carry

open Finset

/-- Kummer's carries under doubling are exactly the odd quotients. -/
lemma carry_iff_odd_quotient (n q : ℕ) (hq : 0 < q) :
    q ≤ n % q + n % q ↔ Odd ((2 * n) / q) := by
  rw [two_mul, Nat.add_div hq, Nat.odd_iff]
  split_ifs <;> omega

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
  have hn := CatalanFiveDensity.Structure.catalan_ne_zero n
  have hdn : d ≠ 0 := by rintro rfl; simp at hd; exact hn hd
  have h2 : ¬ p ∣ 2^(k-1) := fun e => pne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow e))
  have hcb := succ_mul_catalan_eq_centralBinom n
  change catalan n = _ at hd
  change _ = n.centralBinom.factorization p
  rw [← hcb, Nat.factorization_mul (by omega) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpn, zero_add, hd, Nat.factorization_mul (by positivity) hdn,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2, zero_add]

/-- One certified carry in the cofactor already forces common divisibility. -/
lemma common_prime_of_carry (k p d j : ℕ) (hk : 3 ≤ k) (hp : p ∈ (2^(k+1)-3).primeFactors)
    (hd : catalan (2^k-2) = 2^(k-1)*d) (hj : 0 < j)
    (hc : p^j ≤ (2^k-2) % p^j + (2^k-2) % p^j) : p ∣ d := by
  apply Nat.dvd_of_factorization_pos
  have pp := Nat.prime_of_mem_primeFactors hp
  have dvd := Nat.dvd_of_mem_primeFactors hp
  rw [odd_part_exponent _ _ _ hk pp dvd hd, Nat.centralBinom, two_mul,
    Nat.factorization_choose' pp (Nat.lt_succ_of_le (le_max_right j _))]
  exact (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, Nat.lt_succ_of_le (le_max_left j _)⟩, hc⟩⟩).ne'

end CatalanFiveDensity.Carry

namespace CatalanFiveDensity
open Finset

/-- No odd digit among the lowest h base-five digits. -/
def evenDigits : ℕ → ℕ → Prop
  | 0, _ => True
  | h+1, n => Even (n%5) ∧ evenDigits h (n/5)

instance (h n : ℕ) : Decidable (evenDigits h n) := by
  induction h generalizing n with
  | zero => exact isTrue trivial
  | succ h ih => unfold evenDigits; have := ih (n/5); infer_instance

/-- Inject the three allowable base-five digits into a base-three word. -/
def code : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, n => (n%5)/2 + 3 * code h (n/5)

lemma code_lt (h n : ℕ) : code h n < 3^h := by
  induction h generalizing n with
  | zero => simp [code]
  | succ h ih => rw [code, pow_succ]; have := ih (n/5); omega

lemma code_inj {h x y : ℕ} (hx : x < 5^h) (hy : y < 5^h)
    (ox : evenDigits h x) (oy : evenDigits h y) (he : code h x=code h y) : x=y := by
  induction h generalizing x y with
  | zero => simp at hx hy; omega
  | succ h ih =>
    rw [pow_succ] at hx hy
    obtain ⟨ex, dx⟩ := ox
    obtain ⟨ey, dy⟩ := oy
    rw [code, code] at he
    obtain ⟨u, hu⟩ := ex
    obtain ⟨v, hv⟩ := ey
    have ec : code h (x/5)=code h (y/5) := by omega
    have := ih (x := x/5) (y := y/5) (by omega) (by omega) dx dy ec
    omega

lemma even_residues_le (h : ℕ) :
    ((range (5^h)).filter (evenDigits h)).card ≤ 3^h := by
  rw [← Finset.card_range (3^h)]
  apply Finset.card_le_card_of_injOn (code h)
  · intro x hx; exact Finset.mem_range.mpr (code_lt h x)
  · intro x hx y hy he
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
    exact code_inj hx.1 hy.1 hx.2 hy.2 he

lemma order_divisibility (h t : ℕ) (hd : 5^(h+1) ∣ 16^t-1) : 5^h ∣ t := by
  have le := (pow_dvd_iff_le_emultiplicity).mp hd
  have lift := Nat.emultiplicity_pow_sub_pow (p := 5) (by decide) (by decide)
    (x := 16) (y := 1) (by decide) (by decide) t
  have one : emultiplicity (5:ℕ) (16-1:ℕ) = (1 : ℕ∞) :=
    (emultiplicity_eq_coe (n := 1)).mpr ⟨by decide, by decide⟩
  rw [one_pow, one, add_comm] at lift
  rw [lift, Nat.cast_add, Nat.cast_one] at le
  exact pow_dvd_iff_le_emultiplicity.mpr ((ENat.add_le_add_iff_right ENat.one_ne_top).mp le)

lemma residue_block_injective {h i j : ℕ} (hb : i / 5^h = j / 5^h)
    (e : (8*16^i-4) % 5^(h+1) = (8*16^j-4) % 5^(h+1)) : i=j := by
  wlog ij : i ≤ j
  · exact (this hb.symm e.symm (by omega)).symm
  have si : 0 < 16^i := pow_pos (by decide) _
  have sj : 0 < 16^j := pow_pos (by decide) _
  have he := (show (8*16^i-4) ≡ (8*16^j-4) [MOD 5^(h+1)] from e).add_right 4
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at he
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ij
  have dvd := he.dvd'
  rw [pow_add 16 i t, ← Nat.mul_sub, mul_comm (16^i) (16^t),
    ← Nat.sub_one_mul (16^t) (16^i)] at dvd
  have co8 : (5^(h+1)).Coprime 8 := (show Nat.Coprime 5 8 by decide).pow_left _
  have co16 : (5^(h+1)).Coprime (16^i) :=
    ((show Nat.Coprime 5 16 by decide).pow_left _).pow_right _
  have div := order_divisibility h t (co16.dvd_of_dvd_mul_right (co8.dvd_of_dvd_mul_left dvd))
  by_contra hn
  have le := Nat.le_of_dvd (by omega : 0 < t) div
  have hi := Nat.div_add_mod i (5^h)
  have hj := Nat.div_add_mod (i+t) (5^h)
  rw [← hb] at hj
  have ri := Nat.mod_lt i (show 0 < 5^h by positivity)
  have rj := Nat.mod_lt (i+t) (show 0 < 5^h by positivity)
  omega

/-- The low-digit condition only depends on the corresponding residue class. -/
lemma evenDigits_mod (h x : ℕ) : evenDigits h (x % 5^h) ↔ evenDigits h x := by
  induction h generalizing x with
  | zero => trivial
  | succ h ih =>
    simp only [evenDigits, pow_succ']
    have q : x % (5 * 5^h) = x%5 + 5*(x/5%5^h) := Nat.mod_mul
    rw [q]
    have unit : (x%5 + 5*(x/5%5^h))%5 = x%5 := by omega
    have rest : (x%5 + 5*(x/5%5^h))/5 = x/5%5^h := by omega
    rw [unit, rest, ih]

/-- Even successive quotients imply even successive digits because five is odd. -/
lemma evenDigits_of_quotients (h x : ℕ) (he : ∀ j, Even (x / 5^j)) : evenDigits h x := by
  induction h generalizing x with
  | zero => trivial
  | succ h ih =>
    constructor
    · obtain ⟨a,ha⟩ := he 0
      obtain ⟨b,hb⟩ := he 1
      simp at ha hb
      rw [Nat.even_iff]
      omega
    · apply ih
      intro j
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using he (j+1)

def X (t : ℕ) : ℕ := 8*16^t-4

lemma X_mod_five (t : ℕ) : X t % 5 = 4 := by
  have mod := (show 16 ≡ 1 [MOD 5] by decide).pow t
  change 16^t % 5 = 1^t % 5 at mod
  simp at mod
  have pos : 0 < 16^t := pow_pos (by decide) _
  unfold X
  omega

lemma X_pow (t : ℕ) : 2^(4*t+2) = 4*16^t := by
  rw [pow_add, pow_mul]
  ring

/-- The exceptional exponents in the progression k = 4t+2. -/
def Bad (t : ℕ) : Prop :=
  3 ≤ 4*t+2 ∧ ¬5 ∣ catalan (2^(4*t+2)-2)/2^(4*t+2-1)

instance (t : ℕ) : Decidable (Bad t) := by unfold Bad; infer_instance

theorem evenDigits_of_bad (t h : ℕ) (ht : Bad t) : evenDigits h (X t / 5 % 5^h) := by
  obtain ⟨hk,hd⟩ := ht
  let k := 4*t+2
  obtain ⟨D, _, hD, _⟩ := CatalanFiveDensity.Structure.normalized k hk
  have hnd : ¬ 5 ∣ D := by
    change ¬5 ∣ catalan (2^k-2)/2^(k-1) at hd
    simpa [hD, Nat.mul_div_cancel_left _ (pow_pos (by decide : 0<2) _)] using hd
  have pos : 0 < 16^t := pow_pos (by decide) _
  have hm : 2^(k+1)-3=X t+1 := by dsimp [k, X]; rw [pow_succ, X_pow]; omega
  have hx : 2*(2^k-2)=X t := by dsimp [k, X]; rw [X_pow]; omega
  have rem := X_mod_five t
  have hp : 5 ∈ (2^(k+1)-3).primeFactors := by
    rw [hm]
    exact Nat.mem_primeFactors.mpr ⟨by decide, by omega, by omega⟩
  have he (j : ℕ) : Even (X t / 5^j) := by
    cases j with
    | zero => simp [← hx, two_mul]
    | succ j =>
      by_contra nh
      have odd : Odd (X t / 5^(j+1)) := by rw [Nat.even_iff] at nh; rw [Nat.odd_iff]; omega
      rw [← hx, ← CatalanFiveDensity.Carry.carry_iff_odd_quotient _ _ (by positivity)] at odd
      exact hnd (CatalanFiveDensity.Carry.common_prime_of_carry k 5 D (j+1) hk hp hD (by omega) odd)
  exact (evenDigits_mod h _).mpr (evenDigits_of_quotients (h+1) _ he).2

theorem exceptional_count_le (N h : ℕ) :
    ((range N).filter Bad).card ≤ (N/5^h+1)*3^h := by
  let f := fun t : ℕ => (t/5^h, code h (X t / 5 % 5^h))
  have inj : Set.InjOn f ((range N).filter Bad) := by
    intro i hi j hj eq
    have first := congrArg Prod.fst eq
    have second := congrArg Prod.snd eq
    change i/5^h=j/5^h at first
    change code h (X i/5%5^h) = code h (X j/5%5^h) at second
    have pos : 0<5^h := by positivity
    have e := code_inj (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
      (evenDigits_of_bad i h (Finset.mem_filter.mp hi).2)
      (evenDigits_of_bad j h (Finset.mem_filter.mp hj).2) second
    apply residue_block_injective first
    change X i % 5^(h+1) = X j % 5^(h+1)
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul, e, X_mod_five, X_mod_five]
  have bound := Finset.card_le_card_of_injOn (t := (range (N/5^h+1)) ×ˢ (range (3^h))) f (by
    intro t ht
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)))), Finset.mem_range.mpr (code_lt _ _)⟩) inj
  simpa using bound

open Filter Topology

/-- On k = 4t+2, the exponents at which five fails to divide the odd Catalan
cofactor have relative natural density zero. -/
theorem exceptional_density :
    Tendsto (fun n : ℕ => (((range n).filter Bad).card : ℝ) / n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have decay : Tendsto (fun h : ℕ => (3/5 : ℝ)^h) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨h, hh⟩ := ((tendsto_order.mp decay).2 (ε/2) (by linarith)).exists
  obtain ⟨N, hN⟩ := exists_nat_gt (2*(3:ℝ)^h/ε)
  have hN' := (div_lt_iff₀ hε).mp hN
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have le : (N:ℝ) ≤ n := by exact_mod_cast (show N≤n by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn']
  have hc : (((range n).filter Bad).card : ℝ) ≤ (((n / 5^h : ℕ) : ℝ)+1)*3^h := by
    exact_mod_cast exceptional_count_le n h
  have hd : ((n / 5^h : ℕ):ℝ) ≤ (n:ℝ) / 5^h := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self n (5^h)
  calc
    (((range n).filter Bad).card : ℝ) ≤ _ := hc
    _ ≤ ((n:ℝ)/5^h+1)*3^h := by gcongr
    _ = (n:ℝ)*(3/5)^h + 3^h := by rw [div_pow]; ring
    _ < ε*(n:ℝ) := by nlinarith [mul_lt_mul_of_pos_left hh hn', mul_le_mul_of_nonneg_right le hε.le]

end CatalanFiveDensity

#print axioms CatalanFiveDensity.exceptional_count_le

#print axioms CatalanFiveDensity.exceptional_density
