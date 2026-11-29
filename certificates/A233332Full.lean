import Mathlib

/-!
# A233332: First-corona counts modulo a power of two

Source: https://oeis.org/A233332
Counting formula: https://oeis.org/A233332/a233332_5.pdf
-/

namespace OMA.S_oeis_a233332

/-- The four core parameters for index `m`, in the order used by Jeffery's
counting formula. -/
def coreParameter (n m : ℕ) (i : Fin 4) : ℕ :=
  1 + m / (n - 1) ^ (3 - i.val) % (n - 1)

/-- The angle available at side `i`, measured in units of `π / n`. -/
def availableAngle (n k m : ℕ) (i : Fin 4) : ℤ :=
  (if Even i.val then (k : ℤ) else (n : ℤ) - k) +
    (coreParameter n m (i - 1) : ℤ) - coreParameter n m i

/-- The number of compositions of the available angle into allowed parts.
A negative angle rules out the core. -/
def angleWays (n : ℕ) (angle : ℤ) : ℕ :=
  if angle < 0 then 0
  else (Finset.univ.filter fun c : Composition angle.toNat =>
    c.blocks.all fun part => decide (part ≤ n - 1)).card

/-- The number of first coronas of the rhombus with angles `k * π / n`
and `(n - k) * π / n`. -/
def coronaCount (n k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range ((n - 1) ^ 4),
    ∏ i : Fin 4, angleWays n (availableAngle n k m i)

end OMA.S_oeis_a233332


/-! The corona congruence of OEIS A233332. The definitions above are from
https://github.com/lefttosolve2/open-math-agents/pull/120400 . The four-angle enumeration is
Jeffery's formula, formalized by @retiredrats. The proof pairs the four-part
cores by a half-turn and counts the exceptions. -/

namespace A233332

open Finset

structure SectorLaws (n : ℕ) (ways : ℤ → ℕ) : Prop where
  negative : ∀ z : ℤ, z < 0 → ways z = 0
  zero : ways 0 = 1
  small : ∀ e : ℕ, 0 < e → e < n → ways (e : ℤ) = 2 ^ (e-1)
  at_n : ways (n : ℤ) = 2 ^ (n-1) - 1
  large : ∀ d : ℕ, 1 ≤ d → d < n → 2 ^ (d-1) ∣ ways ((n:ℤ) + d)

private def exponent (n e : ℕ) : ℕ := if e < n then e-1 else e-n-1

private theorem exponent_dvd {n : ℕ} {ways : ℤ → ℕ} (h : SectorLaws n ways)
    (_hn : 4 ≤ n) {e : ℕ} (he : e < 2*n) :
    2 ^ exponent n e ∣ ways e := by
  unfold exponent
  split_ifs with hl
  · by_cases hz : e = 0
    · subst e; simp
    · rw [h.small e (by omega) hl]
  · by_cases heq : e = n
    · subst e; simp
    · let d := e-n
      have hd : n+d = e := by dsimp [d]; omega
      have hw := h.large d (by dsimp [d]; omega) (by dsimp [d]; omega)
      simpa only [d, ← Nat.cast_add, hd] using hw

private theorem four_power_dvd {ways : ℤ → ℕ} {n a b c d : ℕ}
    (hn : 4 ≤ n) (h : SectorLaws n ways) (ha : a<2*n) (hb : b<2*n)
    (hc : c<2*n) (hd : d<2*n) :
    2 ^ (exponent n a + exponent n b + exponent n c + exponent n d) ∣
      ways a * ways b * ways c * ways d := by
  simpa only [pow_add] using
    mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (exponent_dvd h hn ha)
      (exponent_dvd h hn hb)) (exponent_dvd h hn hc)) (exponent_dvd h hn hd)

private def extreme (n : ℕ) (z : ℤ) : Prop := z=0 ∨ z=n

/-- If the four sectors do not all have angles zero or n, their weight
contains at least n−4 factors of two. -/
private theorem off_weight {ways : ℤ → ℕ} {n : ℕ} (hn : 4 ≤ n)
    (h : SectorLaws n ways) (a b c d : ℤ) (hs : a+b+c+d = 2*n)
    (ha : a<2*n) (hb : b<2*n) (hc : c<2*n) (hd : d<2*n)
    (he : ¬ (extreme n a ∧ extreme n b ∧ extreme n c ∧ extreme n d)) :
    2 ^ (n-4) ∣ ways a * ways b * ways c * ways d := by
  by_cases hna : a < 0
  · simp [h.negative a hna]
  by_cases hnb : b < 0
  · simp [h.negative b hnb]
  by_cases hnc : c < 0
  · simp [h.negative c hnc]
  by_cases hnd : d < 0
  · simp [h.negative d hnd]
  lift a to ℕ using (by omega : 0 ≤ a)
  lift b to ℕ using (by omega : 0 ≤ b)
  lift c to ℕ using (by omega : 0 ≤ c)
  lift d to ℕ using (by omega : 0 ≤ d)
  apply dvd_trans _ (four_power_dvd hn h (by omega) (by omega) (by omega) (by omega))
  apply pow_dvd_pow
  unfold extreme at he
  unfold exponent
  split_ifs <;> omega

private theorem small_weight {ways : ℤ → ℕ} {n : ℕ} (hn : 4 ≤ n)
    (h : SectorLaws n ways) (a b : ℤ) (hs : a+b=n)
    (he : ¬ (extreme n a ∧ extreme n b)) :
    2 ^ (n-3) ∣ ways a * ways b * ways a * ways b := by
  by_cases hna : a < 0
  · simp [h.negative a hna]
  by_cases hnb : b < 0
  · simp [h.negative b hnb]
  lift a to ℕ using (by omega : 0 ≤ a)
  lift b to ℕ using (by omega : 0 ≤ b)
  unfold extreme at he
  have ha : a<n := by omega
  have hb : b<n := by omega
  apply dvd_trans _ (four_power_dvd hn h (by omega) (by omega) (by omega) (by omega))
  apply pow_dvd_pow
  simp only [exponent, if_pos ha, if_pos hb]
  omega

abbrev Pair := ℕ × ℕ

def choices (n : ℕ) : Finset Pair := (Ico 1 n) ×ˢ (Ico 1 n)

def evenAngle (k : ℕ) (x y : Pair) : ℤ := k + (y.2:ℤ) - x.1
def oddAngle (n k : ℕ) (x : Pair) : ℤ := (n:ℤ)-k+x.1-x.2

def weight (ways : ℤ → ℕ) (n k : ℕ) (x y : Pair) : ℕ :=
  ways (evenAngle k x y) * ways (oddAngle n k x) *
    ways (evenAngle k y x) * ways (oddAngle n k y)

private theorem half_turn (ways : ℤ → ℕ) (n k : ℕ) (x y : Pair) :
    weight ways n k x y = weight ways n k y x := by unfold weight; ac_rfl

private theorem off_diagonal {n k : ℕ} (hn : 4≤n) (hk : 1≤k) (hnk : k≤n/2)
    {ways : ℤ→ℕ} (h : SectorLaws n ways) {x y : Pair}
    (hx : x ∈ choices n) (hy : y ∈ choices n) (hne : x≠y) :
    2 ^ (n-4) ∣ weight ways n k x y := by
  simp only [choices, mem_product, mem_Ico] at hx hy
  apply off_weight hn h
  · unfold evenAngle oddAngle; ring
  all_goals simp only [evenAngle, oddAngle]
  all_goals try omega
  unfold extreme
  rintro ⟨h₀,h₁,h₂,h₃⟩
  apply hne
  apply Prod.ext
  · rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> omega
  · rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁ <;> omega

private def residue (n k : ℕ) (x : Pair) : Prop :=
  k+x.2=x.1 ∨ k+x.2=x.1+n

private instance (n k : ℕ) (x : Pair) : Decidable (residue n k x) := by
  unfold residue
  infer_instance

private theorem diag_value {n k : ℕ} (hn : 4≤n) {ways : ℤ→ℕ}
    (h : SectorLaws n ways) (x : Pair) :
    (weight ways n k x x : ZMod (2^(n-3))) = if residue n k x then 1 else 0 := by
  classical
  have hs : evenAngle k x x + oddAngle n k x = n := by unfold evenAngle oddAngle; ring
  have hbig : ((2 ^ (n-1) : ℕ) : ZMod (2^(n-3))) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (pow_dvd_pow 2 (by omega))
  have hm : (ways n : ZMod (2^(n-3))) = -1 := by
    rw [h.at_n, Nat.cast_sub Nat.one_le_two_pow, hbig, Nat.cast_one, zero_sub]
  by_cases hr : residue n k x
  · rw [if_pos hr]
    rcases hr with hr|hr
    · have ha : evenAngle k x x = 0 := by unfold evenAngle; omega
      have hb : oddAngle n k x = n := by omega
      simp [weight, ha, hb, h.zero, hm]
    · have ha : evenAngle k x x = n := by unfold evenAngle; omega
      have hb : oddAngle n k x = 0 := by omega
      simp [weight, ha, hb, h.zero, hm]
  · rw [if_neg hr]
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    apply small_weight hn h _ _ hs
    intro hh
    apply hr
    unfold residue
    rcases hh.1 with h0|h0 <;> unfold evenAngle at h0 <;> omega

private theorem diag_row {n k b : ℕ} (hn : 4≤n) (hk : 1≤k) (hnk : k≤n/2)
    (hb : b ∈ Ico 1 n) :
    ∑ a ∈ Ico 1 n, (if residue n k (a,b) then 1 else 0) =
      if b=n-k then (0:ℕ) else 1 := by
  classical
  let r := if k+b<n then k+b else k+b-n
  have hb' := mem_Ico.mp hb
  have hR (a : ℕ) (ha : a ∈ Ico 1 n) : residue n k (a,b) ↔ a=r := by
    have ha' := mem_Ico.mp ha
    dsimp [residue,r]
    split_ifs <;> omega
  have hmem : r ∈ Ico 1 n ↔ b≠n-k := by
    simp only [mem_Ico, r]
    split_ifs <;> omega
  calc
    _ = ∑ a ∈ Ico 1 n, if a=r then 1 else 0 := by
      apply sum_congr rfl
      intro a ha
      simp only [hR a ha]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      by_cases hz : b=n-k
      · have hr : r ∉ Ico 1 n := fun hh => (hmem.mp hh) hz
        simp [hr, hz]
      · simp [hmem.mpr hz, hz]

private theorem diag_count {n k : ℕ} (hn : 4≤n) (hk : 1≤k) (hnk : k≤n/2) :
    ∑ x ∈ choices n, (if residue n k x then 1 else 0) = n-2 := by
  classical
  rw [choices, Finset.sum_product, Finset.sum_comm]
  have hs : ∑ b ∈ Ico 1 n, ∑ a ∈ Ico 1 n, (if residue n k (a,b) then 1 else 0) =
      ∑ b ∈ Ico 1 n, if b=n-k then 0 else 1 :=
    Finset.sum_congr rfl fun b hb => diag_row hn hk hnk hb
  rw [hs]
  have hm : n-k ∈ Ico 1 n := mem_Ico.mpr (by omega)
  calc
    _ = ∑ b ∈ (Ico 1 n).erase (n-k), 1 := by
      rw [← Finset.sum_erase_add _ _ hm]
      simp only [ite_true, add_zero]
      apply Finset.sum_congr rfl
      intro b hb
      simp [(Finset.mem_erase.mp hb).1]
    _ = _ := by simp [Finset.card_erase_of_mem hm, Nat.card_Ico]; omega

/-- Pair the two off-diagonal entries when enlarging a finite symmetric
matrix by one row and column. -/
private theorem sum_diag {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (s : Finset α) (g : α→α→R)
    (hk : ∀ x∈s, ∀ y∈s, x≠y → g x y + g y x = 0) :
    ∑ x ∈ s, ∑ y ∈ s, g x y = ∑ x ∈ s, g x x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have old := ih (fun x hx y hy hne =>
      hk x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hne)
    have hc : (∑ y ∈ s, g a y) + (∑ y ∈ s, g y a) = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro y hy
      exact hk a (mem_insert_self _ _) y (mem_insert_of_mem hy) (by rintro rfl; exact ha hy)
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, old]
    rw [add_assoc, ← add_assoc (∑ y ∈ s, g a y), hc, zero_add]

/-- Jeffery's weighted sum, indexed directly by the four core parameters. -/
def coreSum (ways : ℤ→ℕ) (n k : ℕ) : ℕ :=
  ∑ x ∈ choices n, ∑ y ∈ choices n, weight ways n k x y

theorem coreSum_modEq {n k : ℕ} (hn : 4≤n) (hk : 1≤k) (hnk : k≤n/2)
    {ways : ℤ→ℕ} (h : SectorLaws n ways) :
    coreSum ways n k ≡ n-2 [MOD 2^(n-3)] := by
  classical
  let M := 2^(n-3)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  unfold coreSum
  push_cast
  rw [sum_diag]
  · have d := congrArg (fun z : ℕ => (z : ZMod M)) (diag_count hn hk hnk)
    push_cast at d
    convert d using 1
    apply Finset.sum_congr rfl
    intro x _
    simpa [M] using diag_value (k:=k) hn h x
  · intro x hx y hy hne
    rw [← half_turn ways n k x y, ← Nat.cast_add]
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    rw [← two_mul, show n-3 = n-4+1 by omega, pow_succ, mul_comm (2^(n-4))]
    exact Nat.mul_dvd_mul_left 2 (off_diagonal hn hk hnk h hx hy hne)

end A233332

namespace A233332
open Finset OMA.S_oeis_a233332

private theorem digit_div (q r b : ℕ) (hb : 0<b) (hr : r<b) :
    (q*b+r)/b=q := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hb,Nat.div_eq_of_lt hr,zero_add]

private theorem digit_mod (q r b : ℕ) (hr : r<b) : (q*b+r)%b=r := by
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]

private theorem sum_blocks (a b : ℕ) (hb : 0<b) (f : ℕ→ℕ) :
    ∑ m ∈ range (a*b), f m = ∑ i ∈ range a, ∑ j ∈ range b, f (i*b+j) := by
  rw [←Finset.sum_product']
  apply Finset.sum_bij' (fun m _ => (m/b,m%b)) (fun z _ => z.1*b+z.2)
  · intro m hm
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr (mem_range.mp hm)),
      mem_range.mpr (Nat.mod_lt _ hb)⟩
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    apply mem_range.mpr
    have h1 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (mem_range.mp hx))
    rw [Nat.succ_mul] at h1
    have h2 := mem_range.mp hy
    omega
  · intro m _
    exact Nat.div_add_mod' _ _
  · intro z hz
    have h := mem_range.mp (mem_product.mp hz).2
    exact Prod.ext (digit_div _ _ _ hb h) (digit_mod _ _ _ h)
  · intro m _
    rw [Nat.div_add_mod']

private theorem four_blocks (b : ℕ) (hb : 0<b) (f : ℕ→ℕ) :
    ∑ m ∈ range (b^4), f m =
      ∑ a ∈ range b, ∑ c ∈ range b, ∑ d ∈ range b, ∑ e ∈ range b,
        f (((a*b+c)*b+d)*b+e) := by
  rw [show b^4=b*b*b*b by ring,sum_blocks (b*b*b) b hb,sum_blocks (b*b) b hb,sum_blocks b b hb]

private theorem term_at_digits (n k a c d e : ℕ)
    (ha : a<n-1) (hc : c<n-1) (hd : d<n-1) (he : e<n-1) :
    let b := n-1
    let m := ((a*b+c)*b+d)*b+e
    (∏ i : Fin 4, angleWays n (availableAngle n k m i)) =
      weight (angleWays n) n k (1+a,1+c) (1+d,1+e) := by
  intro b m
  have pos : 0<b := by dsimp [b]; omega
  have div1 : m/b=(a*b+c)*b+d := digit_div _ _ _ pos he
  have div2 : m/b^2=a*b+c := by
    rw [pow_two,←Nat.div_div_eq_div_mul,div1,digit_div _ _ _ pos hd]
  have div3 : m/b^3=a := by
    rw [pow_succ b 2,←Nat.div_div_eq_div_mul,div2,digit_div _ _ _ pos hc]
  have p0 : coreParameter n m 0 = 1+a := by
    change 1+m/b^3%b=1+a; rw [div3,Nat.mod_eq_of_lt ha]
  have p1 : coreParameter n m 1 = 1+c := by
    change 1+m/b^2%b=1+c; rw [div2,digit_mod _ _ _ hc]
  have p2 : coreParameter n m 2 = 1+d := by
    change 1+m/b^1%b=1+d; rw [pow_one,div1,digit_mod _ _ _ hd]
  have p3 : coreParameter n m 3 = 1+e := by
    change 1+m/b^0%b=1+e; rw [pow_zero,Nat.div_one]; exact congrArg (1+·) (digit_mod _ _ _ he)
  have t0 : availableAngle n k m 0 = evenAngle k (1+a,1+c) (1+d,1+e) := by
    change (if Even (0:ℕ) then (k:ℤ) else _) + (coreParameter n m 3:ℤ) - coreParameter n m 0 = _
    rw [if_pos (by decide),p3,p0]; rfl
  have t1 : availableAngle n k m 1 = oddAngle n k (1+a,1+c) := by
    change (if Even (1:ℕ) then (k:ℤ) else _) + (coreParameter n m 0:ℤ) - coreParameter n m 1 = _
    rw [if_neg (by decide),p0,p1]; rfl
  have t2 : availableAngle n k m 2 = evenAngle k (1+d,1+e) (1+a,1+c) := by
    change (if Even (2:ℕ) then (k:ℤ) else _) + (coreParameter n m 1:ℤ) - coreParameter n m 2 = _
    rw [if_pos (by decide),p1,p2]; rfl
  have t3 : availableAngle n k m 3 = oddAngle n k (1+d,1+e) := by
    change (if Even (3:ℕ) then (k:ℤ) else _) + (coreParameter n m 2:ℤ) - coreParameter n m 3 = _
    rw [if_neg (by decide),p2,p3]; rfl
  rw [Fin.prod_univ_four,t0,t1,t2,t3]
  rfl

/-- Reindex Jeffery's integer code by the four independently chosen core parameters. -/
theorem corona_eq_coreSum (n k : ℕ) (hn : 2≤n) :
    coronaCount n k = coreSum (angleWays n) n k := by
  unfold coronaCount coreSum choices
  rw [four_blocks (n-1) (by omega)]
  simp_rw [Finset.sum_product,Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc =>
    Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
  exact term_at_digits n k a c d e (mem_range.mp ha) (mem_range.mp hc) (mem_range.mp hd) (mem_range.mp he)

end A233332

namespace CoronaSectors
open Finset OMA.S_oeis_a233332

private abbrev Good (n e : ℕ) := {c : Composition e // ∀ a ∈ c.blocks, a < n}

private noncomputable def count (n e : ℕ) := Nat.card (Good n e)

private theorem angle_count {n : ℕ} (hn : 0 < n) (e : ℕ) : angleWays n (e : ℤ) = count n e := by
  classical
  unfold angleWays count Good
  rw [if_neg (by exact not_lt_of_ge (Int.natCast_nonneg e))]
  simp only [Int.toNat_natCast, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro c _
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact forall₂_congr fun a _ => by omega

private def peel {n e : ℕ} (he : 0 < e) :
    Good n e → (j : ↥(Ico (e+1-n) e)) × Good n j.val
  | ⟨⟨[], _, hs⟩, _⟩ => by simp at hs; omega
  | ⟨⟨a::t, hpos, hs⟩, hsmall⟩ => by
    have ha := hpos (List.mem_cons_self ..)
    have hb := hsmall a (List.mem_cons_self ..)
    simp only [List.sum_cons] at hs
    exact ⟨⟨t.sum,mem_Ico.mpr ⟨by omega,by omega⟩⟩,
      ⟨⟨t,fun h => hpos (List.mem_cons_of_mem _ h),rfl⟩,
        fun b h => hsmall b (List.mem_cons_of_mem _ h)⟩⟩

private def split {n e : ℕ} (_hn : 1 < n) (he : 0 < e) (hlen : n ≤ e+1) :
    Good n e ≃ (j : ↥(Ico (e+1-n) e)) × Good n j.val where
  toFun := peel he
  invFun := fun ⟨⟨j,hj⟩,⟨⟨l,hpos,hs⟩,hsmall⟩⟩ => by
    have hlo := (mem_Ico.mp hj).1
    have hhi := (mem_Ico.mp hj).2
    refine ⟨⟨(e-j)::l,?_,?_⟩,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · omega
      · exact hpos h
    · simp only [List.sum_cons,hs]; omega
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · omega
      · exact hsmall b h
  left_inv := by
    rintro ⟨⟨l,hpos,hs⟩,hsmall⟩
    cases l with
    | nil => simp at hs; omega
    | cons a t =>
      apply Subtype.ext
      apply Composition.ext
      change (e-t.sum)::t = a::t
      simp only [List.sum_cons] at hs
      rw [show e-t.sum = a by omega]
  right_inv := by
    rintro ⟨⟨j,hj⟩,⟨⟨l,hpos,hs⟩,hsmall⟩⟩
    change l.sum = j at hs
    subst j
    rfl

private theorem recurrence {n e : ℕ} (hn : 1 < n) (he : 0 < e) (hlen : n ≤ e+1) :
    count n e = ∑ j ∈ Ico (e+1-n) e, count n j := by
  classical
  unfold count
  rw [Nat.card_congr (split hn he hlen), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]
  rw [Finset.sum_coe_sort_eq_attach]
  exact Finset.sum_attach _ (fun j => Fintype.card (Good n j))

private theorem count_small {n e : ℕ} (h : e < n) : count n e = 2 ^ (e-1) := by
  classical
  unfold count Good
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have full : (univ.filter fun c : Composition e => ∀ a ∈ c.blocks, a<n) = univ := by
    exact filter_eq_self.mpr fun c _ a ha => (c.blocks_le ha).trans_lt h
  rw [full,Finset.card_univ,composition_card]

theorem negative (n : ℕ) (z : ℤ) (hz : z < 0) : angleWays n z = 0 := by simp [angleWays,hz]

theorem zero {n : ℕ} (hn : 0 < n) : angleWays n 0 = 1 := by
  simpa using (angle_count hn 0).trans (count_small hn)

theorem small {n e : ℕ} (he : 0 < e) (h : e < n) : angleWays n (e:ℤ) = 2^(e-1) :=
  (angle_count (by omega) e).trans (count_small h)

private theorem step {n : ℕ} (hn : 4 ≤ n) (d : ℕ) :
    count n (n+d) + count n d = 2 * count n (n+d-1) := by
  let m := n+d-1
  have hm : d+1 ≤ m := by dsimp [m]; omega
  have he : m+1=n+d := by dsimp [m]; omega
  have h1 := recurrence (n:=n) (e:=m+1) (by omega) (by omega) (by omega)
  have h0 := recurrence (n:=n) (e:=m) (by omega) (by omega) (by omega)
  rw [show m+1+1-n=d+1 by omega, Finset.sum_Ico_succ_top hm] at h1
  rw [show m+1-n=d by omega, Finset.sum_eq_sum_Ico_succ_bot (show d < m by omega)] at h0
  change count n (n+d) + count n d = 2 * count n m
  rw [← he]
  omega

theorem at_n {n : ℕ} (hn : 4 ≤ n) : angleWays n (n:ℤ) = 2^(n-1)-1 := by
  rw [angle_count (by omega)]
  have h := step hn 0
  simp only [Nat.add_zero, count_small (show 0<n by omega), zero_tsub, pow_zero,
    count_small (show n-1<n by omega)] at h
  rw [show n-1 = (n-1-1)+1 by omega,pow_succ]
  omega

private theorem large_count {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) (hlt : d<n) :
    2^(d-1) ∣ count n (n+d) := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have hb := ih (by omega)
    obtain ⟨v,hv⟩ := hb
    have h := step hn (d+1)
    rw [show n+(d+1)-1 = n+d by omega, hv, count_small hlt] at h
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at h ⊢
    have pow_step : 2^d = 2^(d-1)*2 := by
      conv_lhs => rw [show d = (d-1)+1 by omega,pow_succ]
    have hsum : 2^d ∣ count n (n+(d+1)) + 2^d := by
      rw [h, pow_step]
      exact ⟨v,by ring⟩
    exact (Nat.dvd_add_left (dvd_refl _)).mp hsum

theorem large {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) (hlt : d < n) :
    2^(d-1) ∣ angleWays n ((n:ℤ)+d) := by
  rw [← Nat.cast_add,angle_count (by omega)]
  exact large_count hn hd hlt

end CoronaSectors

open OMA.S_oeis_a233332 in
theorem A233332.full :
    ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k ≤ n / 2 →
      Nat.ModEq (2 ^ (n - 3)) (coronaCount n k) (n - 2) := by
  intro n k hn hk hnk
  by_cases hsmall : n=3
  · subst n
    exact Nat.modEq_one
  · have hn4 : 4 ≤ n := by omega
    rw [A233332.corona_eq_coreSum n k (by omega)]
    apply A233332.coreSum_modEq hn4 hk hnk
    exact ⟨CoronaSectors.negative n, CoronaSectors.zero (by omega),
      fun _ he hlt => CoronaSectors.small he hlt, CoronaSectors.at_n hn4,
      fun _ hd hlt => CoronaSectors.large hn4 hd hlt⟩

#print axioms A233332.full
