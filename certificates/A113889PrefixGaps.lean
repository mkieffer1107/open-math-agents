import OMAStatements.S_oeis_a113889

/-!
# Arbitrarily long waits for a prime after prefixing sevens

For OEIS A113889 (https://oeis.org/A113889), no fixed number of leading
sevens suffices to find a prime for every prime index. In fact, every fixed
search depth fails at arbitrarily large prime indices.

Write `F j` for the number formed by attaching `j` sevens to a given prime
suffix. For every bound `B`, a multiple of all the totients of `9 * F j`
for `j ≤ B` gives a block
`F (T+1), …, F (T+B)` whose terms are respectively proper multiples of
`F 1, …, F B`. The last prime through index `T` therefore has no prime
extension using at most `B` sevens.
-/

namespace OMA.PrefixGaps

open OMA.S_oeis_a113889

private def ones : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + 10 * ones k

private theorem ones_spec (k : ℕ) : 9 * ones k + 1 = 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, ← ih]; simp only [ones]; ring

private theorem pow_sub_one (k : ℕ) : 10 ^ k - 1 = 9 * ones k := by
  have := ones_spec k
  omega

private theorem ones_add (j k : ℕ) : ones (j+k) = ones j + 10^j * ones k := by
  induction j with
  | zero => simp [ones]
  | succ j ih => simp only [Nat.succ_add, ones, ih, pow_succ]; ring

private theorem prefix_formula (j p : ℕ) :
    prefixed j p = p + 10^(Nat.digits 10 p).length * (7 * ones j) := by
  simp only [prefixed, pow_sub_one, Nat.mul_div_cancel_left _ (by decide : 0 < 9)]
  ac_rfl

private theorem sevens_length (j : ℕ) : (Nat.digits 10 (7 * ones j)).length = j := by
  induction j with
  | zero => simp [ones]
  | succ j ih =>
    have h : 7 * ones (j+1) = 7 + 10 * (7 * ones j) := by simp only [ones]; ring
    rw [h, Nat.digits_add 10 (by decide) 7 (7 * ones j) (by decide) (Or.inl (by decide))]
    simpa using ih

theorem prefix_length (j p : ℕ) :
    (Nat.digits 10 (prefixed j p)).length = (Nat.digits 10 p).length + j := by
  rw [prefix_formula, ← Nat.digits_append_digits (by decide : 0 < 10),
    List.length_append, sevens_length]

theorem prefix_add (j k p : ℕ) : prefixed k (prefixed j p) = prefixed (j+k) p := by
  rw [prefix_formula, prefix_length, prefix_formula, prefix_formula, ones_add, pow_add]
  ring

private theorem prefix_zero (p : ℕ) : prefixed 0 p = p := by simp [prefix_formula, ones]

private theorem prefix_mono (p : ℕ) : StrictMono (fun j => prefixed j p) := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp only [prefix_formula, ones]
  have h : 0 < 10^(Nat.digits 10 p).length := by positivity
  nlinarith [Nat.zero_le (ones j * 10^(Nat.digits 10 p).length)]

private theorem prime_period {p : ℕ} (hp : p.Prime) (hlarge : 10 < p) (j : ℕ) :
    Nat.Coprime 10 (9 * prefixed j p) := by
  have hc : Nat.Coprime 10 p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hlarge)).symm
  have hd : 0 < (Nat.digits 10 p).length := by
    rw [Nat.length_digits 10 p (by decide) (by omega)]; omega
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (Nat.digits 10 p).length ≠ 0)
  have h10 : 10 ∣ 10^(Nat.digits 10 p).length * (7 * ones j) := by
    rw [hu, pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [Nat.coprime_mul_iff_right]
  refine ⟨by decide, ?_⟩
  rw [prefix_formula, Nat.coprime_add_iff_left h10]
  exact hc

/-- Every bounded initial part of the prefix sequence reappears, entry by entry,
as proper divisors of a block arbitrarily far along the same sequence. -/
theorem composite_block {p : ℕ} (hp : p.Prime) (hl : 10 < p) (B A : ℕ) :
    ∃ T > A, ∀ j ≤ B, prefixed j p ∣ prefixed (T+j) p ∧ ¬ (prefixed (T+j) p).Prime := by
  let period (j : ℕ) := (9 * prefixed j p).totient
  let T := (A + 1) * ∏ i ∈ Finset.range (B+1), period i
  have hpos (j : ℕ) : 0 < period j := by
    apply Nat.totient_pos.mpr
    rw [prefix_formula]
    positivity
  have hpProd : 0 < ∏ i ∈ Finset.range (B+1), period i :=
    Finset.prod_pos (fun i _ => hpos i)
  have hT : A < T := by
    dsimp [T]
    nlinarith only [hpProd, Nat.mul_le_mul_left (A+1) hpProd]
  refine ⟨T, hT, ?_⟩
  intro j hj
  have hdiv : period j ∣ T := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem period (Finset.mem_range.mpr (by omega))) _
  obtain ⟨u, hu⟩ := hdiv
  have hpower : 10^T ≡ 1 [MOD 9 * prefixed j p] := by
    rw [hu, pow_mul]
    simpa [period] using (Nat.ModEq.pow_totient (prime_period hp hl j)).pow u
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow T 10 (by decide))).mp hpower.symm
  rw [pow_sub_one] at hd
  obtain ⟨v, hv⟩ := hd
  have hones : prefixed j p ∣ ones T := ⟨v, by nlinarith only [hv]⟩
  have hid : prefixed (T+j) p =
      prefixed j p + ones T * (10^(Nat.digits 10 p).length * 7 * 10^j) := by
    rw [Nat.add_comm T j, prefix_formula, prefix_formula, ones_add]
    ring
  have hproper : prefixed j p < prefixed (T+j) p := prefix_mono p (by omega)
  have hge : 2 ≤ prefixed j p := by rw [prefix_formula]; omega
  have hw : prefixed j p ∣ prefixed (T+j) p := by
    rw [hid]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_left hones _)
  exact ⟨hw, Nat.not_prime_of_dvd_of_lt hw hge hproper⟩

/-- From each prime suffix one reaches a prime for which every one of the
first `B` extensions is composite. The starting prime itself is allowed. -/
theorem arbitrary_wait {p : ℕ} (hp : p.Prime) (hl : 10 < p) (B : ℕ) :
    ∃ j, (prefixed j p).Prime ∧
      ∀ k, 1 ≤ k → k ≤ B → ¬ (prefixed k (prefixed j p)).Prime := by
  obtain ⟨T, _, hblock⟩ := composite_block hp hl B 0
  let P := fun j => (prefixed j p).Prime
  let a := Nat.findGreatest P T
  have h0 : P 0 := by simpa [P, prefix_zero] using hp
  have ha : P a := Nat.findGreatest_spec (Nat.zero_le T) h0
  have haT : a ≤ T := Nat.findGreatest_le T
  refine ⟨a, ha, ?_⟩
  intro k hk hkB
  rw [prefix_add]
  by_cases h : a+k ≤ T
  · exact Nat.findGreatest_is_greatest (P := P) (by change a < _; omega) h
  · have hgap := (hblock (a+k-T) (by omega)).2
    rwa [show T + (a+k-T) = a+k by omega] at hgap

/-- For every finite search depth and index bound there is a larger prime
index at which every query through that depth returns a composite number. -/
theorem no_uniform_bound (B N : ℕ) :
    ∃ n > max N 4, ∀ k, 1 ≤ k → k ≤ B → ¬ (prefixed k (prime n)).Prime := by
  let m := N + 11
  let p := Nat.nth Nat.Prime m
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m
  have hm : m ≤ p := Nat.le_nth (fun hf => absurd hf Nat.infinite_setOfPred_prime)
  obtain ⟨j, hj, hg⟩ := arbitrary_wait hp (by dsimp [m] at hm; omega) B
  let q := prefixed j p
  have hpq : p ≤ q := by dsimp [q]; rw [prefix_formula]; omega
  have hc := Nat.count_monotone Nat.Prime hpq
  have hm' : Nat.count Nat.Prime p = m :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime m
  refine ⟨Nat.count Nat.Prime q + 1, ?_, ?_⟩
  · rw [hm'] at hc
    dsimp [m] at hc
    omega
  · have hi : prime (Nat.count Nat.Prime q + 1) = q := by
      simpa [prime] using Nat.nth_count hj
    rw [hi]
    exact hg

end OMA.PrefixGaps
