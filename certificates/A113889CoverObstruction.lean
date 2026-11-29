import OMAStatements.S_oeis_a113889

/-!
For a prime suffix, a large prime divisor of its decimal multiplicative
order forces many different primes in any eventual covering of its prefix
sequence. The progression argument is inspired by @Chihiro-g's analogous
calculation for a particular suffix in OEIS A114783 (open-math-agents #30519).
-/
namespace OMA.PrefixCover

open OMA.S_oeis_a113889

private def ones : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + 10 * ones k

private theorem ones_spec (k : ℕ) : 9 * ones k + 1 = 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, ← ih]; simp only [ones]; ring

private theorem sub_one (k : ℕ) : 10 ^ k - 1 = 9 * ones k := by
  have := ones_spec k
  omega

private theorem ones_add (j k : ℕ) : ones (j+k) = ones j + 10^j * ones k := by
  induction j with
  | zero => simp [ones]
  | succ j ih => simp only [Nat.succ_add, ones, ih, pow_succ]; ring

private def coeff (p : ℕ) := 7 * 10 ^ (Nat.digits 10 p).length

private theorem fp (j p : ℕ) : prefixed j p = p + coeff p * ones j := by
  simp only [prefixed, coeff, sub_one, Nat.mul_div_cancel_left _ (by decide : 0 < 9)]
  ring

/-- The exact decimal repunit period modulo a prime coprime to ten. -/
noncomputable def period (q : ℕ) := orderOf (10 : ZMod (9*q))

private theorem period_iff (q k : ℕ) : period q ∣ k ↔ q ∣ ones k := by
  unfold period
  rw [orderOf_dvd_iff_pow_eq_one]
  have hx : (10 : ZMod (9*q))^k = 1 ↔ 10^k ≡ 1 [MOD 9*q] := by
    simpa using ZMod.natCast_eq_natCast_iff (10^k) 1 (9*q)
  rw [hx, Nat.ModEq.comm,
    Nat.modEq_iff_dvd' (Nat.one_le_pow k 10 (by decide)), sub_one]
  exact Nat.mul_dvd_mul_iff_left (by decide)

private theorem coeff_coprime {p q j : ℕ} (hp : p.Prime) (hl : 10 < p)
    (hq : q.Prime) (hd : q ∣ prefixed j p) :
    Nat.Coprime q (coeff p) ∧ Nat.Coprime q 10 := by
  have nd : ¬ q ∣ coeff p := by
    intro h
    rw [fp] at hd
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left h _)).mp hd)
    subst q
    rcases hp.dvd_mul.mp h with h | h
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 7) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 10) hl (hp.dvd_of_dvd_pow h)
  refine ⟨hq.coprime_iff_not_dvd.mpr nd, hq.coprime_iff_not_dvd.mpr ?_⟩
  intro h
  apply nd
  have hlen : 0 < (Nat.digits 10 p).length := by
    rw [Nat.length_digits 10 p (by decide) (by omega)]; omega
  exact dvd_mul_of_dvd_right (h.trans (dvd_pow_self 10 hlen.ne')) 7

private theorem difference_period {p q i j : ℕ} (hp : p.Prime) (hl : 10 < p)
    (hq : q.Prime) (h₁ : q ∣ prefixed i p) (h₂ : q ∣ prefixed (i+j) p) :
    period q ∣ j := by
  obtain ⟨hc,ht⟩ := coeff_coprime hp hl hq h₁
  rw [period_iff]
  have he : prefixed (i+j) p = prefixed i p + (coeff p * 10^i) * ones j := by
    rw [fp, fp, ones_add]; ring
  rw [he] at h₂
  exact (hc.mul_right (ht.pow_right i)).dvd_of_dvd_mul_left ((Nat.dvd_add_right h₁).mp h₂)

private theorem congruence {q r : ℕ} (hq : q.Prime) (ht : q.Coprime 10)
    (hr : r.Prime) (hr5 : 5 ≤ r) (hd : r ∣ period q) : 2*r ∣ q-1 := by
  have hq3 : q ≠ 3 := by
    rintro rfl
    have h3 : period 3 ∣ 3 := (period_iff 3 3).2 (by decide)
    have := Nat.le_of_dvd (by decide : 0 < 3) (hd.trans h3)
    omega
  have hp9 : Nat.Coprime 9 q := by
    change Nat.Coprime (3^2) q
    exact ((Nat.coprime_primes (by decide : Nat.Prime 3) hq).2 hq3.symm).pow_left 2
  have he : period q ∣ (9*q).totient := by
    apply orderOf_dvd_of_pow_eq_one
    have hh : 10 ^ (9*q).totient ≡ 1 [MOD 9*q] :=
      Nat.ModEq.pow_totient ((Nat.coprime_mul_iff_right).2 ⟨by decide, ht.symm⟩)
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  rw [Nat.totient_mul hp9, Nat.totient_prime hq] at he
  have hrd := hd.trans he
  change r ∣ 6*(q-1) at hrd
  have h6 : ¬r ∣ 6 := by
    intro h
    rcases hr.dvd_mul.mp (show r ∣ 2*3 from h) with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at ht
  apply ((Nat.coprime_primes Nat.prime_two hr).2 (by omega)).mul_dvd_of_dvd_of_dvd
  · exact even_iff_two_dvd.mp (hq.even_sub_one hq2)
  · exact (hr.dvd_mul.mp hrd).resolve_left h6

/-- An eventual covering must include at least `r` primes congruent to one modulo `2r`. -/
theorem cover_card {p r : ℕ} (hp : p.Prime) (hl : 10 < p) (hr : r.Prime)
    (hr5 : 5 ≤ r) (hrp : r ∣ period p) (S : Finset ℕ) (hs : ∀ q ∈ S, Nat.Prime q)
    (hcover : ∃ A, ∀ k > A, ∃ q ∈ S, q ∣ prefixed k p) :
    r ≤ (S.filter (fun q => 2*r ∣ q-1)).card := by
  classical
  obtain ⟨A,hA⟩ := hcover
  let small := S.filter (fun q => ¬ r ∣ period q)
  let L := ∏ q ∈ small, period q
  have hrL : ¬ r ∣ L := by
    intro h
    obtain ⟨q,hq,hd⟩ := (hr.prime.dvd_finsetProd_iff period).mp h
    exact (Finset.mem_filter.mp hq).2 hd
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => hrL (by rw [h]; exact dvd_zero r))
  let k (i : ℕ) := (A+1+i)*L
  have hchoice (i : ℕ) : ∃ q ∈ S, q ∣ prefixed (k i) p := by
    apply hA
    exact lt_of_lt_of_le (by omega : A < A+1+i) (Nat.le_mul_of_pos_right _ hL)
  choose f hf hd using hchoice
  have long (i : ℕ) : r ∣ period (f i) := by
    by_contra h
    have hmem : f i ∈ small := Finset.mem_filter.mpr ⟨hf i,h⟩
    have hperiod : period (f i) ∣ k i :=
      (Finset.dvd_prod_of_mem period hmem).trans (dvd_mul_left _ _)
    have ho := (period_iff _ _).mp hperiod
    have hq := hd i
    rw [fp] at hq
    have hqp := (Nat.dvd_add_left (dvd_mul_of_dvd_right ho _)).mp hq
    have he := (Nat.prime_dvd_prime_iff_eq (hs _ (hf i)) hp).mp hqp
    exact h (he ▸ hrp)
  apply Finset.le_card_of_inj_on_range f
  · intro i _
    exact Finset.mem_filter.mpr ⟨hf i,
      congruence (hs _ (hf i)) (coeff_coprime hp hl (hs _ (hf i)) (hd i)).2 hr hr5 (long i)⟩
  · intro i hi j hj heq
    wlog hle : i ≤ j generalizing i j
    · exact (this _ hj _ hi heq.symm (by omega)).symm
    have hk : k j = k i + (j-i)*L := by
      have hh : A+1+j = (A+1+i)+(j-i) := by omega
      change (A+1+j)*L = (A+1+i)*L + (j-i)*L
      rw [hh, Nat.add_mul]
    have hdj := hd j
    rw [← heq, hk] at hdj
    have hdiv := (long i).trans (difference_period hp hl (hs _ (hf i)) (hd i) hdj)
    have hsub := (hr.dvd_mul.mp hdiv).resolve_right hrL
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < j-i) hsub
    omega

/-- Arbitrarily late prefixes have no prime factor at most `2r²`. -/
theorem rough_prefix {p r : ℕ} (hp : p.Prime) (hl : 10 < p) (hr : r.Prime)
    (hr5 : 5 ≤ r) (hrp : r ∣ period p) (A : ℕ) :
    ∃ k > A, ∀ q : ℕ, q.Prime → q ∣ prefixed k p → 2*r*r < q := by
  classical
  by_contra! h
  let S := (Finset.range (2*r*r+1)).filter Nat.Prime
  have hS (q) (hq : q ∈ S) : Nat.Prime q := (Finset.mem_filter.mp hq).2
  have hc := cover_card hp hl hr hr5 hrp S hS ⟨A, fun k hk => by
    obtain ⟨q,hq,hd,hb⟩ := h k hk
    exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq⟩,hd⟩⟩
  have hs : S.filter (fun q => 2*r ∣ q-1) ⊆
      (Finset.Ico 1 r).image (fun w => 2*r*w+1) := by
    intro q hq
    obtain ⟨hmem,w,hw⟩ := Finset.mem_filter.mp hq
    have hpos := (hS q hmem).one_lt
    have hbound := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    apply Finset.mem_image.mpr
    refine ⟨w,Finset.mem_Ico.mpr ⟨?_,?_⟩,by omega⟩
    · by_contra! h
      have hw0 : w=0 := by omega
      rw [hw0, Nat.mul_zero] at hw
      omega
    · by_contra! h
      have hmul := Nat.mul_le_mul_left (2*r) h
      omega
  have hupper := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Nat.card_Ico] at hupper
  omega

private theorem safe_period {p r : ℕ} (hp : p.Prime) (hl : 11 < p)
    (hr : r.Prime) (hpr : p-1 = 2*r) : r ∣ period p := by
  have hc : Nat.Coprime 10 p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  have hpow := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at hpow
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow (p-1) 10 (by decide))).mp hpow.symm
  rw [sub_one] at hd
  have hor := (period_iff p (p-1)).2 ((hp.dvd_mul.mp hd).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  rw [hpr, Nat.mul_comm] at hor
  by_contra h
  have htwo := ((hr.coprime_iff_not_dvd.mpr h).symm).dvd_of_dvd_mul_left hor
  have h11 := (period_iff p 2).mp htwo
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 11) hl h11

/-- Every prime exponent at least five occurs as the full repunit period of
some prime suffix. -/
theorem prime_suffix_of_period {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) :
    ∃ p > r, p.Prime ∧ period p = r := by
  have hones : 1 < ones r := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ r)
    rw [ht,ones_add]
    change 1 < 11 + 100 * ones t
    omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hones)
  have he : period p = r := by
    rcases hr.eq_one_or_self_of_dvd _ ((period_iff _ _).mpr hd) with h|h
    · have impossible := (period_iff p 1).mp (show period p ∣ 1 by rw [h])
      exact (hp.not_dvd_one impossible).elim
    · exact h
  have hcop : Nat.Coprime p 10 := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have hpow := h.trans (dvd_pow_self 10 (by omega : r ≠ 0))
    rw [← ones_spec] at hpow
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd 9)).mp hpow))
  have hdiv := congruence hp hcop hr hr5 (by rw [he])
  have := Nat.le_of_dvd (by have := hp.one_lt; omega : 0 < p-1) hdiv
  exact ⟨p,by omega,hp,he⟩

/-- No fixed bound on the number of covering primes works for every prime suffix. -/
theorem unbounded_cover_size (B : ℕ) :
    ∃ p > B, p.Prime ∧ ∀ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) →
      (∃ A, ∀ k > A, ∃ q ∈ S, q ∣ prefixed k p) → B < S.card := by
  obtain ⟨r,hrlo,hr⟩ := Nat.exists_infinite_primes (B+11)
  obtain ⟨p,hpr,hp,he⟩ := prime_suffix_of_period hr (by omega)
  refine ⟨p,by omega,hp,?_⟩
  intro S hs hcover
  have hc := cover_card hp (by omega) hr (by omega) (by rw [he]) S hs hcover
  have hle := Finset.card_le_card (Finset.filter_subset (fun q => 2*r ∣ q-1) S)
  omega

namespace SafePrimeCertificate
/- The Lucas checker follows @ehsanmok's A231577 proof. -/

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf 64 a (p - 1) p == 1 &&
    L.all (fun qk => pmf 64 a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2


theorem prime2 : Nat.Prime 2 := by norm_num1

theorem prime41 : Nat.Prime 41 := by norm_num1

theorem prime5 : Nat.Prime 5 := by norm_num1

theorem prime11 : Nat.Prime 11 := by norm_num1

theorem prime13 : Nat.Prime 13 := by norm_num1

theorem prime148721 : Nat.Prime 148721 := by
  apply pratt 148721 6 [(2,4),(5,1),(11,1),(13,2)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime5
  · exact prime11
  · exact prime13

theorem prime500000003 : Nat.Prime 500000003 := by
  apply pratt 500000003 2 [(2,1),(41,2),(148721,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact prime2
  · exact prime41
  · exact prime148721

theorem prime1000000007 : Nat.Prime 1000000007 := by
  apply pratt 1000000007 5 [(2,1),(500000003,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact prime2
  · exact prime500000003

end SafePrimeCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- A 10-digit suffix with an explicit 18-digit lower bound for all prime
factors of arbitrarily late seven-prefixes. -/
theorem rough_billion (A : ℕ) :
    ∃ k > A, ∀ q : ℕ, q.Prime → q ∣ prefixed k 1000000007 → 500000006000000018 < q := by
  have hp := SafePrimeCertificate.prime1000000007
  have hr := SafePrimeCertificate.prime500000003
  exact rough_prefix hp (by decide) hr (by decide) (safe_period hp (by decide) hr (by decide)) A

end OMA.PrefixCover
