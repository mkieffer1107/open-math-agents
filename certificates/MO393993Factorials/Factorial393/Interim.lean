import Factorial393.Segment000
import Factorial393.Segment001
import Factorial393.Segment002
import Factorial393.Segment003
import Factorial393.Segment004
import Factorial393.Segment005
import Factorial393.Segment006
import OMAReductions.R_mo_393993_R1
import Factorial393.Code

/-!
Recurrence for the last 256 decimal digits of a factorial after removal of
all trailing zeros. On the range of interest the stripped factorial is
divisible by `2^256`. Its quotient by that power is determined modulo
`5^256`, and a division by two there is an ordinary integer halving
after adding the odd modulus when necessary. The factorial lemmas are due
to @connoranderson in the parent reduction.
-/
namespace OMA.Factorial393
open OMA.S_mo_393993

private abbrev corrected (m : ℕ) : ZMod M :=
  ((m / 5^(padicValNat 5 m) : ℕ) : ZMod M) * (2 : ZMod M)⁻¹ ^ padicValNat 5 m

private theorem corr_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    corrected (a*b) = corrected a * corrected b := Fact393.corrected_mul 256 ha hb

private theorem corr_factorial (n : ℕ) :
    corrected n.factorial = ((n.factorial / 10^(padicValNat 10 n.factorial) : ℕ) : ZMod M) :=
  Fact393.corrected_factorial_eq 256 n

private theorem half_cast (r : ℕ) : (half r : ZMod M) = (r : ZMod M) * 2⁻¹ := by
  have he : 2 * half r = (if r%2=0 then r else r+M) := by
    have hM : M%2=1 := by decide
    simp only [half]
    split <;> omega
  have hc : (2:ZMod M) * (half r : ZMod M) = (r:ZMod M) := by
    have hx : ((2 * half r : ℕ) : ZMod M) =
        ((if r%2=0 then r else r+M : ℕ) : ZMod M) := congrArg Nat.cast he
    split_ifs at hx <;> simpa using hx
  calc
    (half r : ZMod M) = (2 * (half r : ZMod M)) * 2⁻¹ := by
      rw [mul_comm 2, mul_assoc, ZMod.mul_inv_of_unit _ (Fact393.two_unit 256), mul_one]
    _ = _ := by rw [hc]

private theorem advance_lt (f m r : ℕ) : advance f m r < M := by
  induction f generalizing m r with
  | zero => exact Nat.mod_lt _ (by positivity)
  | succ f ih =>
    simp only [advance]
    split
    · exact ih _ _
    · exact Nat.mod_lt _ (by positivity)

private theorem advance_plain {r m : ℕ} (h : ¬ 5 ∣ m) :
    ((r*m%M : ℕ) : ZMod M) = (r : ZMod M) * corrected m := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  simp [corrected, padicValNat.eq_zero_of_not_dvd h, ZMod.natCast_mod]

private theorem advance_cast (f m r : ℕ) (hm : 0 < m) (hb : m < 5^(f+1)) :
    ((advance f m r : ℕ) : ZMod M) = (r : ZMod M)*corrected m := by
  induction f generalizing m r with
  | zero =>
    exact advance_plain (Nat.not_dvd_of_pos_of_lt hm (by simpa using hb))
  | succ f ih =>
    simp only [advance]
    split_ifs with h
    · have hd := Nat.dvd_of_mod_eq_zero h
      have he : 5*(m/5)=m := Nat.mul_div_cancel' hd
      have hm5 : 0 < m/5 := Nat.div_pos (Nat.le_of_dvd hm hd) (by decide)
      have hb5 : m/5 < 5^(f+1) := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0<5)).mpr
        simpa only [pow_succ] using hb
      have hcf : corrected m = corrected 5 * corrected (m/5) := by
        conv_lhs => rw [← he]
        exact corr_mul (by decide) hm5.ne'
      have h5 : corrected 5=(2:ZMod M)⁻¹ := by
        have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
        simp [corrected]
      rw [ih _ _ hm5 hb5, half_cast, hcf, h5]
      ring
    · exact advance_plain (fun d => h (Nat.mod_eq_zero_of_dvd d))

def State (n r : ℕ) : Prop :=
  (Q : ℕ)*(r : ZMod M) = corrected n.factorial

private theorem state_step (n r : ℕ) (hn : n < 100000000) (h : State n r) :
    State (n+1) (advance 12 (n+1) r) := by
  have hb : n+1 < 5^(12+1) := by norm_num; omega
  unfold State at *
  rw [advance_cast _ _ _ (by omega) hb, ← mul_assoc, h,
    Nat.factorial_succ, corr_mul (by omega) (Nat.factorial_ne_zero _)]
  ring

private theorem suffix (n r : ℕ) (hn : 50040<n) (hr : r<M) (h : State n r) :
    (n.factorial / 10^(padicValNat 10 n.factorial)) % 10^256 = Q*r := by
  have hcrt : Q*r<10^256 := by
    calc
      _ < Q*M := Nat.mul_lt_mul_of_pos_left hr (by positivity)
      _ = 10^256 := by rw [← mul_pow]; rfl
  apply (Fact393.decimal_suffix_iff (by omega) hcrt (dvd_mul_right _ _)).mpr
  unfold State at h
  rw [corr_factorial, ← Nat.cast_mul] at h
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h.symm


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem mask_sound : ∀ u : Fin 1000, digitMask.testBit u.val = true →
    u.val%10=0 ∨ u.val/10%10=0 ∨ u.val/100%10=0 := by decide +kernel

private theorem found (f n : ℕ) (hc : contains f n = true) :
    ∃ j, j < 3*f+1 ∧ n/10^j%10=0 := by
  induction f generalizing n with
  | zero =>
    exact ⟨0,by decide,by simpa [contains] using hc⟩
  | succ f ih =>
    change (digitMask.testBit (n%1000) || contains f (n/1000)) = true at hc
    rcases Bool.or_eq_true_iff.mp hc with h|h
    · have hu := mask_sound ⟨n%1000,Nat.mod_lt _ (by decide)⟩ h
      change n%1000%10=0 ∨ n%1000/10%10=0 ∨ n%1000/100%10=0 at hu
      rcases hu with hh|hh|hh
      · exact ⟨0,by omega,by simp; omega⟩
      · exact ⟨1,by omega,by simp; omega⟩
      · exact ⟨2,by omega,by norm_num; omega⟩
    · obtain ⟨j,hj,hz⟩ := ih _ h
      refine ⟨j+3,by omega,?_⟩
      rw [show (10:ℕ)^(j+3)=1000*10^j by rw [pow_add]; ring,
        ← Nat.div_div_eq_div_mul]
      exact hz

private theorem zero_in_take {x j : ℕ} (hp : 0<x/10^j) (hz : x/10^j%10=0) :
    0 ∈ (Nat.digits 10 x).take (j+1) := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero,Nat.div_one] at hp hz
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) hp.ne']
    simp [hz]
  | succ j ih =>
    have hx : x ≠ 0 := by rintro rfl; simp at hp
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) hx]
    exact List.mem_cons_of_mem _ (ih
      (by simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ'] using hp)
      (by simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ'] using hz))

def Good (n : ℕ) : Prop :=
  0 ∈ (Nat.digits 10 (n.factorial/10^(padicValNat 10 n.factorial))).take 256

private theorem good_of_contains {n r : ℕ} (hn : 50040<n) (hr : r<M) (hs : State n r)
    (h : contains 85 (Q*r)=true) : Good n := by
  let X := n.factorial/10^(padicValNat 10 n.factorial)
  have he : X%10^256=Q*r := suffix n r hn hr hs
  obtain ⟨j,hj,hzero⟩ := found _ _ h
  have hle : j+1 ≤ 256 := by omega
  have hd := pow_dvd_pow 10 hle
  have hz : X/10^j%10=0 := by
    rw [←Nat.mod_mul_right_div_self,←pow_succ,←Nat.mod_mod_of_dvd X hd,he,
      pow_succ,Nat.mod_mul_right_div_self,hzero]
  have hbig := (Fact393.stripped_size (m:=128) (n:=n) (by omega)).2
  have h10 : (10:ℕ)^256 ≤ X := by
    change (100:ℕ)^128 ≤ X at hbig
    rw [show (256:ℕ)=2*128 by decide, pow_mul]
    exact hbig
  have hp : 0<X/10^j := Nat.div_pos ((Nat.pow_le_pow_right (by decide) (by omega : j≤256)).trans h10) (by positivity)
  exact (List.take_prefix_take_left hle).subset (zero_in_take hp hz)

def Certified (lo hi x y : ℕ) : Prop :=
  State lo x → State hi y ∧ ∀ m, lo < m → m ≤ hi → Good m

theorem checked {L lo x y : ℕ} (hl : 50040≤lo) (hh : lo+L ≤ 100000000)
    (hc : loop y L lo x = true) : Certified lo (lo+L) x y := by
  induction L generalizing lo x with
  | zero =>
    change (x==y)=true at hc
    obtain rfl := beq_iff_eq.mp hc
    intro h
    exact ⟨by simpa using h,by intro m hm hb; omega⟩
  | succ L ih =>
    intro hs
    obtain ⟨hz,ht⟩ := Bool.and_eq_true_iff.mp hc
    let next := advance 12 (lo+1) x
    have hn : State (lo+1) next := state_step lo x (by omega) hs
    have hg := good_of_contains (by omega : 50040<lo+1) (advance_lt 12 (lo+1) x) hn hz
    obtain ⟨hend,hrest⟩ := ih (lo:=lo+1) (x:=next) (by omega) (by omega) ht hn
    have he : lo+(L+1)=lo+1+L := by omega
    rw [he]
    refine ⟨hend,?_⟩
    intro m hm hlo
    rcases eq_or_lt_of_le (by omega : lo+1 ≤ m) with h|h
    · exact h ▸ hg
    · exact hrest m h hlo

theorem join {a b c x y z : ℕ} (h₁ : Certified a b x y)
    (h₂ : Certified b c y z) : Certified a c x z := by
  intro hs
  obtain ⟨hmid,hleft⟩ := h₁ hs
  obtain ⟨hend,hright⟩ := h₂ hmid
  refine ⟨hend,?_⟩
  intro m hlo hhi
  by_cases h : m≤b
  · exact hleft m hlo h
  · exact hright m (by omega) hhi


private def skip : ℕ → ℕ → ℕ → ℕ
  | 0,_,r => r
  | k+1,n,r => skip k (n+1) (advance 12 (n+1) r)

private theorem skip_sound (k n r : ℕ) (hb : n+k ≤ 100000000) (hs : State n r) :
    State (n+k) (skip k n r) := by
  induction k generalizing n r with
  | zero => simpa [skip]
  | succ k ih =>
    rw [skip,show n+(k+1)=n+1+k by omega]
    exact ih _ _ (by omega) (state_step _ _ (by omega) hs)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem at_start : State (boundary 0) (checkpoint 0) := by
  have h : State 0 0x32bb13ebd57c989dc1fc1a6e2faaa36e800c0ac293abcc866576efe79c3b20c4d0a7cd2990490f5c2388cf350ca072e00d6b8ccb32e03e3c486b4691691b44fdb7d86ff85ffba70804c9f := by
    unfold State
    rw [show (0:ℕ).factorial = 1 by rfl]
    have hc : corrected 1 = 1 := Fact393.corrected_one 256
    rw [hc]
    decide +kernel
  have cert : skip 50040 0 0x32bb13ebd57c989dc1fc1a6e2faaa36e800c0ac293abcc866576efe79c3b20c4d0a7cd2990490f5c2388cf350ca072e00d6b8ccb32e03e3c486b4691691b44fdb7d86ff85ffba70804c9f = checkpoint 0 := by decide +kernel
  have hs := skip_sound 50040 0 0x32bb13ebd57c989dc1fc1a6e2faaa36e800c0ac293abcc866576efe79c3b20c4d0a7cd2990490f5c2388cf350ca072e00d6b8ccb32e03e3c486b4691691b44fdb7d86ff85ffba70804c9f (by decide) h
  rw [cert] at hs
  exact hs

private theorem boundary_step {i : ℕ} (hi : i < 1999) (ok : Valid i) :
    Certified (boundary i) (boundary (i+1)) (checkpoint i) (checkpoint (i+1)) := by
  have hlo : 50040 ≤ boundary i := by simp [boundary]
  have hhi : boundary (i+1) ≤ 100000000 := min_le_right _ _
  have hmono : boundary i ≤ boundary (i+1) := by
    exact min_le_min_right _ (by omega)
  have add : boundary i + (boundary (i+1) - boundary i) = boundary (i+1) := by omega
  have hh : boundary i + (boundary (i+1)-boundary i) ≤ 100000000 := by omega
  have result := checked hlo hh ok
  rw [add] at result
  exact result

theorem prefix_1450040 : ∀ n : ℕ, 50040<n → n≤1450040 → Good n := by
  have h : ∀ i, 0 ≤ i → i < 28 → Valid i :=
    (join_intervals (join_intervals range0 (join_intervals range1 range2)) (join_intervals (join_intervals range3 range4) (join_intervals range5 range6)))
  have cumulative (i : ℕ) (hi : i ≤ 28) :
      Certified (boundary 0) (boundary i) (checkpoint 0) (checkpoint i) := by
    induction i with
    | zero =>
      intro hs
      exact ⟨hs,by intro m lo hb; omega⟩
    | succ i ih =>
      exact join (ih (by omega)) (boundary_step (by omega) (h i (by omega) (by omega)))
  have result := (cumulative 28 (by decide) at_start).2
  exact result

end OMA.Factorial393
#print axioms OMA.Factorial393.prefix_1450040
