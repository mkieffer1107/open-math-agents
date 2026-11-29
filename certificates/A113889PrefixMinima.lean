import OMAStatements.S_oeis_a113889

/-!
Compositeness certificates for the smaller candidates in OEIS A113889.
For a proposed first prime prefix, each shorter prefix has a proper divisor
or fails Fermat's congruence. The modular exponentiation lemma follows
@ehsanmok's A231577 proof.
-/
namespace OMA.PrefixMinimum
open OMA.S_oeis_a113889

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



private def check (n code : ℕ) : Bool :=
  let b := code / 2
  if code % 2 = 0 then decide (1 < b ∧ b < n ∧ n % b = 0)
  else pmf (n.log2+1) b n n != b % n

private theorem check_sound (n code : ℕ) (hc : check n code = true) : ¬ n.Prime := by
  intro hp
  simp only [check] at hc
  split at hc
  · obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true hc
    rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h₃) with h | h <;> omega
  · have : Fact n.Prime := ⟨hp⟩
    have he := ZMod.pow_card ((code/2 : ℕ) : ZMod n)
    rw [← Nat.cast_pow] at he
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ n).mp he
    simp only [bne_iff_ne, pmf_eq, hm, ne_self_iff_false] at hc

private def block (p : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, v::vs => check (prefixed j p) v && block p (j+1) vs

private theorem block_sound (p j : ℕ) (values : List ℕ) (h : block p j values = true) :
    ∀ k, j ≤ k → k < j+values.length → ¬ (prefixed k p).Prime := by
  induction values generalizing j with
  | nil =>
    intro k hk hlt
    simp only [List.length_nil, Nat.add_zero] at hlt
    omega
  | cons v vs ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    intro k hlo hhi
    simp only [List.length_cons] at hhi
    by_cases hj : j = k
    · subst k; exact check_sound _ _ h₁
    · exact ih (j+1) h₂ k (by omega) (by omega)

private theorem join {P : ℕ → Prop} {a b c : ℕ}
    (h₁ : ∀ k, a ≤ k → k < b → P k)
    (h₂ : ∀ k, b ≤ k → k < c → P k) :
    ∀ k, a ≤ k → k < c → P k := by
  intro k hlo hhi
  by_cases h : k < b
  · exact h₁ k hlo h
  · exact h₂ k (by omega) hhi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part5_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 11).Prime :=
  block_sound 11 1 [6,22] (by decide +kernel)

theorem shorter11 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 11).Prime :=
  part5_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part6_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 13).Prime :=
  block_sound 13 1 [46,6] (by decide +kernel)

theorem shorter13 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 13).Prime :=
  part6_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part7_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 17).Prime :=
  block_sound 17 1 [6] (by decide +kernel)

theorem shorter17 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 17).Prime :=
  part7_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part9_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 23).Prime :=
  block_sound 23 1 [6] (by decide +kernel)

theorem shorter23 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 23).Prime :=
  part9_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part10_1 :
    ∀ k, 1 ≤ k → k < 18 → ¬ (prefixed k 29).Prime :=
  block_sound 29 1 [6,118,38,6,358,62,6,34,82,6,278,2218,6,82,746,6,5] (by decide +kernel)

theorem shorter29 : ∀ k, 1 ≤ k → k < 18 → ¬ (prefixed k 29).Prime :=
  part10_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part11_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 31).Prime :=
  block_sound 31 1 [34,6] (by decide +kernel)

theorem shorter31 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 31).Prime :=
  part11_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part12_1 :
    ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 37).Prime :=
  block_sound 37 1 [22,6,22] (by decide +kernel)

theorem shorter37 : ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 37).Prime :=
  part12_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part13_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 41).Prime :=
  block_sound 41 1 [6] (by decide +kernel)

theorem shorter41 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 41).Prime :=
  part13_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part15_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 47).Prime :=
  block_sound 47 1 [6,122] (by decide +kernel)

theorem shorter47 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 47).Prime :=
  part15_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part16_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 53).Prime :=
  block_sound 53 1 [6] (by decide +kernel)

theorem shorter53 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 53).Prime :=
  part16_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part17_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 59).Prime :=
  block_sound 59 1 [6] (by decide +kernel)

theorem shorter59 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 59).Prime :=
  part17_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part19_1 :
    ∀ k, 1 ≤ k → k < 9 → ¬ (prefixed k 67).Prime :=
  block_sound 67 1 [26,6,38,34,6,394,26,6] (by decide +kernel)

theorem shorter67 : ∀ k, 1 ≤ k → k < 9 → ¬ (prefixed k 67).Prime :=
  part19_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part20_1 :
    ∀ k, 1 ≤ k → k < 11 → ¬ (prefixed k 71).Prime :=
  block_sound 71 1 [6,38,166,6,58,34,6,998,302,6] (by decide +kernel)

theorem shorter71 : ∀ k, 1 ≤ k → k < 11 → ¬ (prefixed k 71).Prime :=
  part20_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part22_1 :
    ∀ k, 1 ≤ k → k < 33 → ¬ (prefixed k 79).Prime :=
  block_sound 79 1 [38,6,26,226,6,82,6638,6,26,34,6,10694,46,6,26,82,6,62,38,6,26,1382,6,3722,4058,6,26,118,6,718,82,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part22_33 :
    ∀ k, 33 ≤ k → k < 64 → ¬ (prefixed k 79).Prime :=
  block_sound 79 33 [26,214,6,82,38,6,26,16462,6,34,58,6,26,82,6,62,4742,6,26,158,6,181358,38,6,26,34,6,1094,82,6,26] (by decide +kernel)

theorem shorter79 : ∀ k, 1 ≤ k → k < 64 → ¬ (prefixed k 79).Prime :=
  (join part22_1 part22_33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part23_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 83).Prime :=
  block_sound 83 1 [6,86] (by decide +kernel)

theorem shorter83 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 83).Prime :=
  part23_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part24_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 89).Prime :=
  block_sound 89 1 [6] (by decide +kernel)

theorem shorter89 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 89).Prime :=
  part24_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part26_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 101).Prime :=
  block_sound 101 1 [6] (by decide +kernel)

theorem shorter101 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 101).Prime :=
  part26_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part28_1 :
    ∀ k, 1 ≤ k → k < 5 → ¬ (prefixed k 107).Prime :=
  block_sound 107 1 [6,166,766,6] (by decide +kernel)

theorem shorter107 : ∀ k, 1 ≤ k → k < 5 → ¬ (prefixed k 107).Prime :=
  part28_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part30_1 :
    ∀ k, 1 ≤ k → k < 5 → ¬ (prefixed k 113).Prime :=
  block_sound 113 1 [6,118,58,6] (by decide +kernel)

theorem shorter113 : ∀ k, 1 ≤ k → k < 5 → ¬ (prefixed k 113).Prime :=
  part30_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part32_1 :
    ∀ k, 1 ≤ k → k < 5 → ¬ (prefixed k 131).Prime :=
  block_sound 131 1 [6,274,1142,6] (by decide +kernel)

theorem shorter131 : ∀ k, 1 ≤ k → k < 5 → ¬ (prefixed k 131).Prime :=
  part32_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part33_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 137).Prime :=
  block_sound 137 1 [6] (by decide +kernel)

theorem shorter137 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 137).Prime :=
  part33_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part34_1 :
    ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 139).Prime :=
  block_sound 139 1 [22,6,22] (by decide +kernel)

theorem shorter139 : ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 139).Prime :=
  part34_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part35_1 :
    ∀ k, 1 ≤ k → k < 11 → ¬ (prefixed k 149).Prime :=
  block_sound 149 1 [6,358,278,6,14354,34,6,5,746,6] (by decide +kernel)

theorem shorter149 : ∀ k, 1 ≤ k → k < 11 → ¬ (prefixed k 149).Prime :=
  part35_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part37_1 :
    ∀ k, 1 ≤ k → k < 10 → ¬ (prefixed k 157).Prime :=
  block_sound 157 1 [34,6,38,4058,6,326,8542,6,5] (by decide +kernel)

theorem shorter157 : ∀ k, 1 ≤ k → k < 10 → ¬ (prefixed k 157).Prime :=
  part37_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part38_1 :
    ∀ k, 1 ≤ k → k < 33 → ¬ (prefixed k 163).Prime :=
  block_sound 163 1 [26,6,1454,1174,6,86,26,6,6458,46,6,5,26,6,122,5006,6,34,26,6,6782,314,6,83194,26,6,86,15634,6,2066,26,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part38_33 :
    ∀ k, 33 ≤ k → k < 36 → ¬ (prefixed k 163).Prime :=
  block_sound 163 33 [85474,34,6] (by decide +kernel)

theorem shorter163 : ∀ k, 1 ≤ k → k < 36 → ¬ (prefixed k 163).Prime :=
  (join part38_1 part38_33)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part39_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 167).Prime :=
  block_sound 167 1 [6] (by decide +kernel)

theorem shorter167 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 167).Prime :=
  part39_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part40_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 173).Prime :=
  block_sound 173 1 [6,458] (by decide +kernel)

theorem shorter173 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 173).Prime :=
  part40_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part41_1 :
    ∀ k, 1 ≤ k → k < 12 → ¬ (prefixed k 179).Prime :=
  block_sound 179 1 [6,226,26,6,1138,38,6,2362,26,6,802] (by decide +kernel)

theorem shorter179 : ∀ k, 1 ≤ k → k < 12 → ¬ (prefixed k 179).Prime :=
  part41_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part42_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 181).Prime :=
  block_sound 181 1 [86,6] (by decide +kernel)

theorem shorter181 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 181).Prime :=
  part42_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part43_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 191).Prime :=
  block_sound 191 1 [6] (by decide +kernel)

theorem shorter191 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 191).Prime :=
  part43_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part45_1 :
    ∀ k, 1 ≤ k → k < 5 → ¬ (prefixed k 197).Prime :=
  block_sound 197 1 [6,34,302,6] (by decide +kernel)

theorem shorter197 : ∀ k, 1 ≤ k → k < 5 → ¬ (prefixed k 197).Prime :=
  part45_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part46_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 199).Prime :=
  block_sound 199 1 [46,6] (by decide +kernel)

theorem shorter199 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 199).Prime :=
  part46_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part48_1 :
    ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 223).Prime :=
  block_sound 223 1 [62,6,34] (by decide +kernel)

theorem shorter223 : ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 223).Prime :=
  part48_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part49_1 :
    ∀ k, 1 ≤ k → k < 6 → ¬ (prefixed k 227).Prime :=
  block_sound 227 1 [6,58,22,6,22] (by decide +kernel)

theorem shorter227 : ∀ k, 1 ≤ k → k < 6 → ¬ (prefixed k 227).Prime :=
  part49_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part51_1 :
    ∀ k, 1 ≤ k → k < 6 → ¬ (prefixed k 233).Prime :=
  block_sound 233 1 [6,26,38,6,62] (by decide +kernel)

theorem shorter233 : ∀ k, 1 ≤ k → k < 6 → ¬ (prefixed k 233).Prime :=
  part51_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part52_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 239).Prime :=
  block_sound 239 1 [6] (by decide +kernel)

theorem shorter239 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 239).Prime :=
  part52_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part53_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 241).Prime :=
  block_sound 241 1 [26,6] (by decide +kernel)

theorem shorter241 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 241).Prime :=
  part53_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part54_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 251).Prime :=
  block_sound 251 1 [6,134] (by decide +kernel)

theorem shorter251 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 251).Prime :=
  part54_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part55_1 :
    ∀ k, 1 ≤ k → k < 12 → ¬ (prefixed k 257).Prime :=
  block_sound 257 1 [6,46,26,6,122,82,6,1154,26,6,82] (by decide +kernel)

theorem shorter257 : ∀ k, 1 ≤ k → k < 12 → ¬ (prefixed k 257).Prime :=
  part55_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part56_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 263).Prime :=
  block_sound 263 1 [6] (by decide +kernel)

theorem shorter263 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 263).Prime :=
  part56_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part57_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 269).Prime :=
  block_sound 269 1 [6] (by decide +kernel)

theorem shorter269 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 269).Prime :=
  part57_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part58_1 :
    ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 271).Prime :=
  block_sound 271 1 [22,6,22] (by decide +kernel)

theorem shorter271 : ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 271).Prime :=
  part58_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part59_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 277).Prime :=
  block_sound 277 1 [38,6] (by decide +kernel)

theorem shorter277 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 277).Prime :=
  part59_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part60_1 :
    ∀ k, 1 ≤ k → k < 6 → ¬ (prefixed k 281).Prime :=
  block_sound 281 1 [6,218,158,6,118] (by decide +kernel)

theorem shorter281 : ∀ k, 1 ≤ k → k < 6 → ¬ (prefixed k 281).Prime :=
  part60_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1 :
    ∀ k, 1 ≤ k → k < 33 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1 [6,74,22,6,22,38,6,46,22,6,22,398,6,74,22,6,22,614,6,74,22,6,22,38,6,74,22,6,22,46,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_33 :
    ∀ k, 33 ≤ k → k < 65 → ¬ (prefixed k 293).Prime :=
  block_sound 293 33 [22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,878,6,74,22,6,22,38,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_65 :
    ∀ k, 65 ≤ k → k < 97 → ¬ (prefixed k 293).Prime :=
  block_sound 293 65 [22,5,6,74,22,6,22,94,6,46,22,6,22,38,6,74,22,6,22,4586,6,74,22,6,22,1294,6,74,22,6,22,38] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_97 :
    ∀ k, 97 ≤ k → k < 129 → ¬ (prefixed k 293).Prime :=
  block_sound 293 97 [6,74,22,6,22,106,6,74,22,6,22,51046,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,262,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_129 :
    ∀ k, 129 ≤ k → k < 161 → ¬ (prefixed k 293).Prime :=
  block_sound 293 129 [22,6,22,38,6,74,22,6,22,626,6,46,22,6,22,74362,6,74,22,6,22,38,6,74,22,6,22,302,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_161 :
    ∀ k, 161 ≤ k → k < 193 → ¬ (prefixed k 293).Prime :=
  block_sound 293 161 [22,46,6,74,22,6,22,38,6,74,22,6,22,194,6,74,22,6,22,106,6,74,22,6,22,38,6,74,22,6,22,5] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_193 :
    ∀ k, 193 ≤ k → k < 225 → ¬ (prefixed k 293).Prime :=
  block_sound 293 193 [6,74,22,6,22,5,6,74,22,6,22,38,6,46,22,6,22,94,6,74,22,6,22,1486,6,74,22,6,22,38,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_225 :
    ∀ k, 225 ≤ k → k < 257 → ¬ (prefixed k 293).Prime :=
  block_sound 293 225 [22,6,22,46,6,74,22,6,22,1522,6,74,22,6,22,38,6,74,22,6,22,118,6,74,22,6,22,3046,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_257 :
    ∀ k, 257 ≤ k → k < 289 → ¬ (prefixed k 293).Prime :=
  block_sound 293 257 [22,38,6,74,22,6,22,1478,6,74,22,6,22,194,6,46,22,6,22,38,6,74,22,6,22,4918,6,74,22,6,22,3218] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_289 :
    ∀ k, 289 ≤ k → k < 321 → ¬ (prefixed k 293).Prime :=
  block_sound 293 289 [6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,302,6,74,22,6,22,38,6,74,22,6,22,5,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_321 :
    ∀ k, 321 ≤ k → k < 353 → ¬ (prefixed k 293).Prime :=
  block_sound 293 321 [22,6,22,614,6,74,22,6,22,38,6,74,22,6,22,106,6,46,22,6,22,139822,6,74,22,6,22,38,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_353 :
    ∀ k, 353 ≤ k → k < 385 → ¬ (prefixed k 293).Prime :=
  block_sound 293 353 [22,115274,6,74,22,6,22,46,6,74,22,6,22,38,6,74,22,6,22,10394,6,74,22,6,22,358,6,74,22,6,22,38] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_385 :
    ∀ k, 385 ≤ k → k < 417 → ¬ (prefixed k 293).Prime :=
  block_sound 293 385 [6,74,22,6,22,5,6,74,22,6,22,21202,6,74,22,6,22,38,6,46,22,6,22,398,6,74,22,6,22,106,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_417 :
    ∀ k, 417 ≤ k → k < 449 → ¬ (prefixed k 293).Prime :=
  block_sound 293 417 [22,6,22,38,6,74,22,6,22,46,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,187214,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_449 :
    ∀ k, 449 ≤ k → k < 481 → ¬ (prefixed k 293).Prime :=
  block_sound 293 449 [22,626,6,74,22,6,22,38,6,74,22,6,22,194,6,74,22,6,22,5,6,46,22,6,22,38,6,74,22,6,22,5] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_481 :
    ∀ k, 481 ≤ k → k < 513 → ¬ (prefixed k 293).Prime :=
  block_sound 293 481 [6,74,22,6,22,94,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,6826,6,74,22,6,22,38,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_513 :
    ∀ k, 513 ≤ k → k < 545 → ¬ (prefixed k 293).Prime :=
  block_sound 293 513 [22,6,22,262,6,74,22,6,22,101938,6,74,22,6,22,38,6,74,22,6,22,5,6,46,22,6,22,1174,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_545 :
    ∀ k, 545 ≤ k → k < 577 → ¬ (prefixed k 293).Prime :=
  block_sound 293 545 [22,38,6,74,22,6,22,2762,6,74,22,6,22,46,6,74,22,6,22,38,6,74,22,6,22,106,6,74,22,6,22,2126] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_577 :
    ∀ k, 577 ≤ k → k < 609 → ¬ (prefixed k 293).Prime :=
  block_sound 293 577 [6,74,22,6,22,38,6,74,22,6,22,622,6,74,22,6,22,118,6,74,22,6,22,38,6,46,22,6,22,302,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_609 :
    ∀ k, 609 ≤ k → k < 641 → ¬ (prefixed k 293).Prime :=
  block_sound 293 609 [22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,46,6,74,22,6,22,614,6,74,22,6,22,38,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_641 :
    ∀ k, 641 ≤ k → k < 673 → ¬ (prefixed k 293).Prime :=
  block_sound 293 641 [22,5,6,74,22,6,22,106,6,74,22,6,22,38,6,74,22,6,22,394,6,74,22,6,22,5,6,46,22,6,22,38] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_673 :
    ∀ k, 673 ≤ k → k < 705 → ¬ (prefixed k 293).Prime :=
  block_sound 293 673 [6,74,22,6,22,5,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,5834,6,74,22,6,22,10594,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_705 :
    ∀ k, 705 ≤ k → k < 737 → ¬ (prefixed k 293).Prime :=
  block_sound 293 705 [22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,1726,6,74,22,6,22,38,6,74,22,6,22,5,6,46,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_737 :
    ∀ k, 737 ≤ k → k < 769 → ¬ (prefixed k 293).Prime :=
  block_sound 293 737 [22,36962,6,74,22,6,22,38,6,74,22,6,22,194,6,74,22,6,22,46,6,74,22,6,22,38,6,74,22,6,22,118] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_769 :
    ∀ k, 769 ≤ k → k < 801 → ¬ (prefixed k 293).Prime :=
  block_sound 293 769 [6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,866,6,74,22,6,22,38,6,46] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_801 :
    ∀ k, 801 ≤ k → k < 833 → ¬ (prefixed k 293).Prime :=
  block_sound 293 801 [22,6,22,106,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,46,6,74,22,6,22,5,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_833 :
    ∀ k, 833 ≤ k → k < 865 → ¬ (prefixed k 293).Prime :=
  block_sound 293 833 [22,38,6,74,22,6,22,5,6,74,22,6,22,194,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,5] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_865 :
    ∀ k, 865 ≤ k → k < 897 → ¬ (prefixed k 293).Prime :=
  block_sound 293 865 [6,46,22,6,22,38,6,74,22,6,22,586,6,74,22,6,22,106,6,74,22,6,22,38,6,74,22,6,22,2974,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_897 :
    ∀ k, 897 ≤ k → k < 929 → ¬ (prefixed k 293).Prime :=
  block_sound 293 897 [22,6,22,94,6,74,22,6,22,38,6,74,22,6,22,358,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_929 :
    ∀ k, 929 ≤ k → k < 961 → ¬ (prefixed k 293).Prime :=
  block_sound 293 929 [22,878,6,46,22,6,22,614,6,74,22,6,22,38,6,74,22,6,22,49102,6,74,22,6,22,46,6,74,22,6,22,38] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_961 :
    ∀ k, 961 ≤ k → k < 993 → ¬ (prefixed k 293).Prime :=
  block_sound 293 961 [6,74,22,6,22,5,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,84782,6,74,22,6,22,145466,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_993 :
    ∀ k, 993 ≤ k → k < 1025 → ¬ (prefixed k 293).Prime :=
  block_sound 293 993 [22,6,22,38,6,46,22,6,22,398,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,46,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1025 :
    ∀ k, 1025 ≤ k → k < 1057 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1025 [22,5,6,74,22,6,22,38,6,74,22,6,22,94,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,302] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1057 :
    ∀ k, 1057 ≤ k → k < 1089 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1057 [6,74,22,6,22,5,6,46,22,6,22,38,6,74,22,6,22,626,6,74,22,6,22,2446,6,74,22,6,22,38,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1089 :
    ∀ k, 1089 ≤ k → k < 1121 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1089 [22,6,22,3218,6,74,22,6,22,382,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,106,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1121 :
    ∀ k, 1121 ≤ k → k < 1153 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1121 [22,38,6,74,22,6,22,6938,6,46,22,6,22,194,6,74,22,6,22,38,6,74,22,6,22,10306,6,74,22,6,22,46] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1153 :
    ∀ k, 1153 ≤ k → k < 1185 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1153 [6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,1438,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1185 :
    ∀ k, 1185 ≤ k → k < 1217 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1185 [22,6,22,886,6,74,22,6,22,38,6,46,22,6,22,398,6,74,22,6,22,302,6,74,22,6,22,38,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1217 :
    ∀ k, 1217 ≤ k → k < 1249 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1217 [22,46,6,74,22,6,22,866,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,614,6,74,22,6,22,38] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1249 :
    ∀ k, 1249 ≤ k → k < 1281 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1249 [6,74,22,6,22,6722,6,74,22,6,22,5,6,46,22,6,22,38,6,74,22,6,22,106,6,74,22,6,22,5,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1281 :
    ∀ k, 1281 ≤ k → k < 1313 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1281 [22,6,22,38,6,74,22,6,22,118,6,74,22,6,22,262,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1313 :
    ∀ k, 1313 ≤ k → k < 1345 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1313 [22,94,6,74,22,6,22,38,6,74,22,6,22,194,6,46,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,4126] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1345 :
    ∀ k, 1345 ≤ k → k < 1377 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1345 [6,74,22,6,22,46,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,878,6,74,22,6,22,38,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1377 :
    ∀ k, 1377 ≤ k → k < 1409 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1377 [22,6,22,4262,6,74,22,6,22,626,6,74,22,6,22,38,6,46,22,6,22,398,6,74,22,6,22,6866,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1409 :
    ∀ k, 1409 ≤ k → k < 1441 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1409 [22,38,6,74,22,6,22,46,6,74,22,6,22,194,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,5] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1441 :
    ∀ k, 1441 ≤ k → k < 1473 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1441 [6,74,22,6,22,38,6,74,22,6,22,94,6,74,22,6,22,28606,6,46,22,6,22,38,6,74,22,6,22,6694,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1473 :
    ∀ k, 1473 ≤ k → k < 1505 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1473 [22,6,22,1154,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,1478,6,74,22,6,22,38,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1505 :
    ∀ k, 1505 ≤ k → k < 1537 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1505 [22,106,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,90658,6,46,22,6,22,5,6,74,22,6,22,38] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1537 :
    ∀ k, 1537 ≤ k → k < 1569 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1537 [6,74,22,6,22,394,6,74,22,6,22,46,6,74,22,6,22,38,6,74,22,6,22,79018,6,74,22,6,22,3394,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1569 :
    ∀ k, 1569 ≤ k → k < 1601 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1569 [22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,106,6,74,22,6,22,38,6,46,22,6,22,398,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1601 :
    ∀ k, 1601 ≤ k → k < 1633 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1601 [22,5,6,74,22,6,22,38,6,74,22,6,22,46,6,74,22,6,22,1366,6,74,22,6,22,38,6,74,22,6,22,5] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1633 :
    ∀ k, 1633 ≤ k → k < 1665 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1633 [6,74,22,6,22,118,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,302,6,46,22,6,22,38,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1665 :
    ∀ k, 1665 ≤ k → k < 1697 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1665 [22,6,22,382,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,262,6,74,22,6,22,5,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1697 :
    ∀ k, 1697 ≤ k → k < 1729 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1697 [22,38,6,74,22,6,22,5,6,74,22,6,22,194,6,74,22,6,22,38,6,74,22,6,22,5,6,46,22,6,22,94] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1729 :
    ∀ k, 1729 ≤ k → k < 1761 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1729 [6,74,22,6,22,38,6,74,22,6,22,106,6,74,22,6,22,46,6,74,22,6,22,38,6,74,22,6,22,5,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1761 :
    ∀ k, 1761 ≤ k → k < 1793 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1761 [22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,5,6,74,22,6,22,38,6,46,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1793 :
    ∀ k, 1793 ≤ k → k < 1825 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1793 [22,398,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,46,6,74,22,6,22,106,6,74,22,6,22,38] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1825 :
    ∀ k, 1825 ≤ k → k < 1857 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1825 [6,74,22,6,22,3418,6,74,22,6,22,394,6,74,22,6,22,38,6,74,22,6,22,2362,6,74,22,6,22,614,6,46] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1857 :
    ∀ k, 1857 ≤ k → k < 1889 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1857 [22,6,22,38,6,74,22,6,22,94,6,74,22,6,22,55618,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1889 :
    ∀ k, 1889 ≤ k → k < 1921 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1889 [22,778,6,74,22,6,22,38,6,74,22,6,22,194,6,74,22,6,22,8714,6,74,22,6,22,38,6,74,22,6,22,2122] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1921 :
    ∀ k, 1921 ≤ k → k < 1953 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1921 [6,46,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,20206,6,74,22,6,22,46,6,74,22,6,22,38,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1953 :
    ∀ k, 1953 ≤ k → k < 1985 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1953 [22,6,22,302,6,74,22,6,22,4282,6,74,22,6,22,38,6,74,22,6,22,106,6,74,22,6,22,358,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_1985 :
    ∀ k, 1985 ≤ k → k < 2017 → ¬ (prefixed k 293).Prime :=
  block_sound 293 1985 [22,38,6,46,22,6,22,398,6,74,22,6,22,194,6,74,22,6,22,38,6,74,22,6,22,46,6,74,22,6,22,41362] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2017 :
    ∀ k, 2017 ≤ k → k < 2049 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2017 [6,74,22,6,22,38,6,74,22,6,22,1294,6,74,22,6,22,134986,6,74,22,6,22,38,6,74,22,6,22,24322,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2049 :
    ∀ k, 2049 ≤ k → k < 2081 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2049 [22,6,22,106,6,46,22,6,22,38,6,74,22,6,22,36118,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2081 :
    ∀ k, 2081 ≤ k → k < 2113 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2081 [22,7342,6,74,22,6,22,866,6,74,22,6,22,38,6,74,22,6,22,13954,6,74,22,6,22,302,6,74,22,6,22,38] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2113 :
    ∀ k, 2113 ≤ k → k < 2145 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2113 [6,74,22,6,22,91654,6,46,22,6,22,13714,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6,22,46,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2145 :
    ∀ k, 2145 ≤ k → k < 2177 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2145 [22,6,22,38,6,74,22,6,22,5834,6,74,22,6,22,118,6,74,22,6,22,38,6,74,22,6,22,5,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2177 :
    ∀ k, 2177 ≤ k → k < 2209 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2177 [22,90014,6,74,22,6,22,38,6,46,22,6,22,194,6,74,22,6,22,1318,6,74,22,6,22,38,6,74,22,6,22,46] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2209 :
    ∀ k, 2209 ≤ k → k < 2241 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2209 [6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,1094,6,74,22,6,22,1478,6,74,22,6,22,38,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2241 :
    ∀ k, 2241 ≤ k → k < 2273 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2241 [22,6,22,878,6,74,22,6,22,33038,6,46,22,6,22,38,6,74,22,6,22,2554,6,74,22,6,22,141782,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2273 :
    ∀ k, 2273 ≤ k → k < 2305 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2273 [22,38,6,74,22,6,22,94,6,74,22,6,22,106,6,74,22,6,22,38,6,74,22,6,22,1174,6,74,22,6,22,5] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2305 :
    ∀ k, 2305 ≤ k → k < 2337 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2305 [6,74,22,6,22,38,6,74,22,6,22,5,6,46,22,6,22,626,6,74,22,6,22,38,6,74,22,6,22,118,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2337 :
    ∀ k, 2337 ≤ k → k < 2369 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2337 [22,6,22,46,6,74,22,6,22,38,6,74,22,6,22,72374,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2369 :
    ∀ k, 2369 ≤ k → k < 2401 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2369 [22,72946,6,74,22,6,22,4586,6,74,22,6,22,38,6,46,22,6,22,398,6,74,22,6,22,5,6,74,22,6,22,38] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2401 :
    ∀ k, 2401 ≤ k → k < 2433 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2401 [6,74,22,6,22,46,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,394,6,74,22,6,22,36502,6,74] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2433 :
    ∀ k, 2433 ≤ k → k < 2465 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2433 [22,6,22,38,6,74,22,6,22,106,6,74,22,6,22,622,6,46,22,6,22,38,6,74,22,6,22,5,6,74,22,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2465 :
    ∀ k, 2465 ≤ k → k < 2497 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2465 [22,262,6,74,22,6,22,38,6,74,22,6,22,194,6,74,22,6,22,5,6,74,22,6,22,38,6,74,22,6,22,1382] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part62_2497 :
    ∀ k, 2497 ≤ k → k < 2502 → ¬ (prefixed k 293).Prime :=
  block_sound 293 2497 [6,74,22,6,22] (by decide +kernel)

theorem shorter293 : ∀ k, 1 ≤ k → k < 2502 → ¬ (prefixed k 293).Prime :=
  (join (join (join (join (join (join part62_1 part62_33) (join part62_65 part62_97)) (join (join part62_129 part62_161) (join part62_193 (join part62_225 part62_257)))) (join (join (join part62_289 part62_321) (join part62_353 (join part62_385 part62_417))) (join (join part62_449 part62_481) (join part62_513 (join part62_545 part62_577))))) (join (join (join (join part62_609 part62_641) (join part62_673 (join part62_705 part62_737))) (join (join part62_769 part62_801) (join part62_833 (join part62_865 part62_897)))) (join (join (join part62_929 part62_961) (join part62_993 (join part62_1025 part62_1057))) (join (join part62_1089 part62_1121) (join part62_1153 (join part62_1185 part62_1217)))))) (join (join (join (join (join part62_1249 part62_1281) (join part62_1313 (join part62_1345 part62_1377))) (join (join part62_1409 part62_1441) (join part62_1473 (join part62_1505 part62_1537)))) (join (join (join part62_1569 part62_1601) (join part62_1633 (join part62_1665 part62_1697))) (join (join part62_1729 part62_1761) (join part62_1793 (join part62_1825 part62_1857))))) (join (join (join (join part62_1889 part62_1921) (join part62_1953 (join part62_1985 part62_2017))) (join (join part62_2049 part62_2081) (join part62_2113 (join part62_2145 part62_2177)))) (join (join (join part62_2209 part62_2241) (join part62_2273 (join part62_2305 part62_2337))) (join (join part62_2369 part62_2401) (join part62_2433 (join part62_2465 part62_2497)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part64_1 :
    ∀ k, 1 ≤ k → k < 6 → ¬ (prefixed k 311).Prime :=
  block_sound 311 1 [6,26,86,6,278] (by decide +kernel)

theorem shorter311 : ∀ k, 1 ≤ k → k < 6 → ¬ (prefixed k 311).Prime :=
  part64_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part65_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 313).Prime :=
  block_sound 313 1 [142,6] (by decide +kernel)

theorem shorter313 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 313).Prime :=
  part65_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part66_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 317).Prime :=
  block_sound 317 1 [6] (by decide +kernel)

theorem shorter317 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 317).Prime :=
  part66_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part68_1 :
    ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 337).Prime :=
  block_sound 337 1 [22,6,22] (by decide +kernel)

theorem shorter337 : ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 337).Prime :=
  part68_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part69_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 347).Prime :=
  block_sound 347 1 [6] (by decide +kernel)

theorem shorter347 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 347).Prime :=
  part69_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part71_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 353).Prime :=
  block_sound 353 1 [6,206] (by decide +kernel)

theorem shorter353 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 353).Prime :=
  part71_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part72_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 359).Prime :=
  block_sound 359 1 [6] (by decide +kernel)

theorem shorter359 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 359).Prime :=
  part72_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part73_1 :
    ∀ k, 1 ≤ k → k < 33 → ¬ (prefixed k 367).Prime :=
  block_sound 367 1 [106,6,254,26,6,44494,82,6,38,26,6,82,62,6,46,26,6,34,218,6,398,26,6,10958,86,6,38,26,6,5,5,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part73_33 :
    ∀ k, 33 ≤ k → k < 65 → ¬ (prefixed k 367).Prime :=
  block_sound 367 33 [5,26,6,58,46,6,1726,26,6,82,62,6,38,26,6,39322,178,6,20974,26,6,1454,152294,6,82,26,6,134,5,6,38,26] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part73_65 :
    ∀ k, 65 ≤ k → k < 97 → ¬ (prefixed k 367).Prime :=
  block_sound 367 65 [6,34,82,6,1046,26,6,82,62,6,148646,26,6,5,106,6,38,26,6,21382,3994,6,82,26,6,21214,5,6,134,26,6,662] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part73_97 :
    ∀ k, 97 ≤ k → k < 129 → ¬ (prefixed k 367).Prime :=
  block_sound 367 97 [82,6,38,26,6,82,46,6,106,26,6,5,86,6,838,26,6,34,206,6,38,26,6,58,5,6,3314,26,6,134,82,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part73_129 :
    ∀ k, 129 ≤ k → k < 141 → ¬ (prefixed k 367).Prime :=
  block_sound 367 129 [226,26,6,82,62,6,38,26,6,1754,278,6] (by decide +kernel)

theorem shorter367 : ∀ k, 1 ≤ k → k < 141 → ¬ (prefixed k 367).Prime :=
  (join (join part73_1 part73_33) (join part73_65 (join part73_97 part73_129)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part74_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 373).Prime :=
  block_sound 373 1 [146,6] (by decide +kernel)

theorem shorter373 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 373).Prime :=
  part74_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part75_1 :
    ∀ k, 1 ≤ k → k < 7 → ¬ (prefixed k 379).Prime :=
  block_sound 379 1 [94,6,142,106,6,346] (by decide +kernel)

theorem shorter379 : ∀ k, 1 ≤ k → k < 7 → ¬ (prefixed k 379).Prime :=
  part75_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part76_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 383).Prime :=
  block_sound 383 1 [6] (by decide +kernel)

theorem shorter383 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 383).Prime :=
  part76_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part77_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 389).Prime :=
  block_sound 389 1 [6,26] (by decide +kernel)

theorem shorter389 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 389).Prime :=
  part77_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part78_1 :
    ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 397).Prime :=
  block_sound 397 1 [26,6,86] (by decide +kernel)

theorem shorter397 : ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 397).Prime :=
  part78_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part79_1 :
    ∀ k, 1 ≤ k → k < 6 → ¬ (prefixed k 401).Prime :=
  block_sound 401 1 [6,34,82,6,26] (by decide +kernel)

theorem shorter401 : ∀ k, 1 ≤ k → k < 6 → ¬ (prefixed k 401).Prime :=
  part79_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part80_1 :
    ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 409).Prime :=
  block_sound 409 1 [62,6,1402] (by decide +kernel)

theorem shorter409 : ∀ k, 1 ≤ k → k < 4 → ¬ (prefixed k 409).Prime :=
  part80_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part81_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 419).Prime :=
  block_sound 419 1 [6] (by decide +kernel)

theorem shorter419 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 419).Prime :=
  part81_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part82_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 421).Prime :=
  block_sound 421 1 [82,6] (by decide +kernel)

theorem shorter421 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 421).Prime :=
  part82_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part83_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 431).Prime :=
  block_sound 431 1 [6] (by decide +kernel)

theorem shorter431 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 431).Prime :=
  part83_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part85_1 :
    ∀ k, 1 ≤ k → k < 28 → ¬ (prefixed k 439).Prime :=
  block_sound 439 1 [86,6,26,118,6,422,14594,6,26,46,6,134,38,6,26,158,6,5,922,6,26,86,6,5,34,6,26] (by decide +kernel)

theorem shorter439 : ∀ k, 1 ≤ k → k < 28 → ¬ (prefixed k 439).Prime :=
  part85_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part86_1 :
    ∀ k, 1 ≤ k → k < 5 → ¬ (prefixed k 443).Prime :=
  block_sound 443 1 [6,86,118,6] (by decide +kernel)

theorem shorter443 : ∀ k, 1 ≤ k → k < 5 → ¬ (prefixed k 443).Prime :=
  part86_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_1 :
    ∀ k, 1 ≤ k → k < 33 → ¬ (prefixed k 449).Prime :=
  block_sound 449 1 [6,82,62,6,58,718,6,422,14114,6,46,82,6,38,394,6,82,62,6,34,446,6,562,134,6,278,82,6,5,7066,6,38] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_33 :
    ∀ k, 33 ≤ k → k < 65 → ¬ (prefixed k 449).Prime :=
  block_sound 449 33 [46,6,5,34,6,298,346,6,1678,82,6,5,2518,6,82,62,6,38,214,6,47942,5,6,5,82,6,36758,5,6,82,62,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_65 :
    ∀ k, 65 ≤ k → k < 97 → ¬ (prefixed k 449).Prime :=
  block_sound 449 65 [218,71018,6,34,9598,6,5,82,6,56594,118,6,46,62,6,2722,554,6,191738,34,6,38,82,6,58,134,6,82,62,6,262,382] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_97 :
    ∀ k, 97 ≤ k → k < 129 → ¬ (prefixed k 449).Prime :=
  block_sound 449 97 [6,422,46,6,190222,82,6,38,5,6,82,62,6,10774,1114,6,394,466,6,34,58,6,5,3778,6,38,62,6,346,5,6,422] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_129 :
    ∀ k, 129 ≤ k → k < 161 → ¬ (prefixed k 449).Prime :=
  block_sound 449 129 [5,6,5,34,6,159626,562,6,82,62,6,38,3226,6,46,56162,6,194,82,6,502,94,6,82,62,6,5,134,6,38,5,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_161 :
    ∀ k, 161 ≤ k → k < 193 → ¬ (prefixed k 449).Prime :=
  block_sound 449 161 [5,82,6,34,46,6,82,62,6,1838,6326,6,58,5,6,38,82,6,1658,34,6,82,62,6,718,298,6,226,134,6,118,82] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_193 :
    ∀ k, 193 ≤ k → k < 225 → ¬ (prefixed k 449).Prime :=
  block_sound 449 193 [6,38,5,6,82,62,6,5,58,6,5,5,6,12094,82,6,46,214,6,34,62,6,5,866,6,334,554,6,2866,82,6,898] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_225 :
    ∀ k, 225 ≤ k → k < 257 → ¬ (prefixed k 449).Prime :=
  block_sound 449 225 [262,6,82,34,6,38,46,6,23882,5,6,2734,82,6,5,5,6,82,62,6,734,838,6,38,118,6,5186,82,6,346,134,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_257 :
    ∀ k, 257 ≤ k → k < 289 → ¬ (prefixed k 449).Prime :=
  block_sound 449 257 [58,62,6,34,5,6,214,5,6,38,82,6,9974,5,6,82,62,6,46,34,6,422,5,6,218,82,6,38,58,6,82,62] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_289 :
    ∀ k, 289 ≤ k → k < 321 → ¬ (prefixed k 449).Prime :=
  block_sound 449 289 [6,7094,1186,6,21278,5,6,15374,46,6,502,226,6,38,62,6,5,1214,6,34,394,6,5,82,6,1238,23354,6,82,62,6,38] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_321 :
    ∀ k, 321 ≤ k → k < 353 → ¬ (prefixed k 449).Prime :=
  block_sound 449 321 [134,6,5,34,6,6694,82,6,386,5,6,82,62,6,5,5,6,38,5,6,46,82,6,5,5,6,82,62,6,18118,5,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_353 :
    ∀ k, 353 ≤ k → k < 385 → ¬ (prefixed k 449).Prime :=
  block_sound 449 353 [5,134,6,34,82,6,562,1306,6,82,46,6,118,5,6,422,58,6,5,34,6,38,5606,6,82,62,6,94,382,6,346,334] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_385 :
    ∀ k, 385 ≤ k → k < 417 → ¬ (prefixed k 449).Prime :=
  block_sound 449 385 [6,5,82,6,218,5,6,38,62,6,5,5,6,422,502,6,27134,82,6,34,458,6,46,62,6,38,69002,6,116486,1814,6,898] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_417 :
    ∀ k, 417 ≤ k → k < 449 → ¬ (prefixed k 449).Prime :=
  block_sound 449 417 [82,6,5,34,6,82,62,6,58,94,6,38,46,6,2654,82,6,194,27418,6,82,62,6,278,5,6,562,5,6,38,82,6] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part87_449 :
    ∀ k, 449 ≤ k → k < 461 → ¬ (prefixed k 449).Prime :=
  block_sound 449 449 [502,7354,6,34,58,6,1658,5,6,422,5,6] (by decide +kernel)

theorem shorter449 : ∀ k, 1 ≤ k → k < 461 → ¬ (prefixed k 449).Prime :=
  (join (join (join part87_1 (join part87_33 part87_65)) (join (join part87_97 part87_129) (join part87_161 part87_193))) (join (join (join part87_225 part87_257) (join part87_289 part87_321)) (join (join part87_353 part87_385) (join part87_417 part87_449))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part89_1 :
    ∀ k, 1 ≤ k → k < 11 → ¬ (prefixed k 461).Prime :=
  block_sound 461 1 [6,142,34,6,794,478,6,1522,46,6] (by decide +kernel)

theorem shorter461 : ∀ k, 1 ≤ k → k < 11 → ¬ (prefixed k 461).Prime :=
  part89_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part90_1 :
    ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 463).Prime :=
  block_sound 463 1 [34,6] (by decide +kernel)

theorem shorter463 : ∀ k, 1 ≤ k → k < 3 → ¬ (prefixed k 463).Prime :=
  part90_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part91_1 :
    ∀ k, 1 ≤ k → k < 9 → ¬ (prefixed k 467).Prime :=
  block_sound 467 1 [6,26,478,6,46,202,6,26] (by decide +kernel)

theorem shorter467 : ∀ k, 1 ≤ k → k < 9 → ¬ (prefixed k 467).Prime :=
  part91_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part92_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 479).Prime :=
  block_sound 479 1 [6] (by decide +kernel)

theorem shorter479 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 479).Prime :=
  part92_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part94_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 491).Prime :=
  block_sound 491 1 [6] (by decide +kernel)

theorem shorter491 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 491).Prime :=
  part94_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part96_1 :
    ∀ k, 1 ≤ k → k < 15 → ¬ (prefixed k 503).Prime :=
  block_sound 503 1 [6,34,1126,6,274,82,6,38,386,6,82,46,6,5] (by decide +kernel)

theorem shorter503 : ∀ k, 1 ≤ k → k < 15 → ¬ (prefixed k 503).Prime :=
  part96_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part97_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 509).Prime :=
  block_sound 509 1 [6] (by decide +kernel)

theorem shorter509 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 509).Prime :=
  part97_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part98_1 :
    ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 521).Prime :=
  block_sound 521 1 [6] (by decide +kernel)

theorem shorter521 : ∀ k, 1 ≤ k → k < 2 → ¬ (prefixed k 521).Prime :=
  part98_1

end OMA.PrefixMinimum
#print axioms OMA.PrefixMinimum.shorter293
