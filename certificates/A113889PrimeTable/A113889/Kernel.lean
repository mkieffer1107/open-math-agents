import Mathlib

/-!
A polynomial scalar multiplication check in Jacobian coordinates. Incomplete
addition can return the zero triple on equal points. This triple remains zero
through all later operations. A final nonzero representative rules out every
such intermediate degeneracy over each prime divisor of the modulus.
-/

namespace OMA.JacobianReplay

open WeierstrassCurve
open scoped WeierstrassCurve.Jacobian

variable {F : Type} [Field F] [DecidableEq F] {W : Jacobian F}

private abbrev zeroRep (F : Type) [Zero F] : Fin 3 → F := ![0,0,0]

private def Represents (P : Fin 3 → F) (U : W.Point) : Prop :=
  P = zeroRep F ∨ (⟦P⟧ : Jacobian.PointClass F) = U.point

private theorem scale_zeroRep (s : F) : s • zeroRep F = zeroRep F := by
  simp [zeroRep, Jacobian.smul_fin3]

private theorem zero_scale (P : Fin 3 → F) : (0 : F) • P = zeroRep F := by
  simp [zeroRep, Jacobian.smul_fin3]

private theorem dbl_zero : W.dblXYZ (zeroRep F) = zeroRep F := by
  have h := Jacobian.dblXYZ_smul (W' := W) (zeroRep F) (0 : F)
  simpa [zero_scale] using h

private theorem add_zero_left (Q : Fin 3 → F) : W.addXYZ (zeroRep F) Q = zeroRep F := by
  have h := Jacobian.addXYZ_smul (W' := W) (zeroRep F) Q (0 : F) 1
  simpa [zero_scale] using h

private theorem add_zero_right (Q : Fin 3 → F) : W.addXYZ Q (zeroRep F) = zeroRep F := by
  have h := Jacobian.addXYZ_smul (W' := W) Q (zeroRep F) 1 (0 : F)
  simpa [zero_scale] using h

private theorem represents_double {P : Fin 3 → F} {U : W.Point} (h : Represents P U) :
    Represents (W.dblXYZ P) (U+U) := by
  rcases h with rfl | h
  · exact Or.inl dbl_zero
  · right
    rw [Jacobian.Point.add_point, ← h, Jacobian.addMap_eq, Jacobian.add_self]

private theorem represents_add {P Q : Fin 3 → F} {U V : W.Point}
    (hP : Represents P U) (hQ : Represents Q V) :
    Represents (W.addXYZ P Q) (U+V) := by
  rcases hP with rfl | hP
  · exact Or.inl (add_zero_left _)
  rcases hQ with rfl | hQ
  · exact Or.inl (add_zero_right _)
  by_cases h : P ≈ Q
  · left
    have hn : W.NonsingularLift ⟦Q⟧ := hQ ▸ V.nonsingular
    obtain ⟨u, rfl⟩ := h
    have he := Jacobian.addXYZ_smul (W' := W) Q Q (u : F) 1
    simpa [Units.smul_def, Jacobian.addXYZ_self hn.left, scale_zeroRep] using he
  · right
    rw [Jacobian.Point.add_point, ← hP, ← hQ, Jacobian.addMap_eq,
      Jacobian.add_of_not_equiv h]

private theorem infinity_of_representative {P : Fin 3 → F} {U : W.Point}
    (h : Represents P U) (hx : P 0 ≠ 0) (hz : P 2 = 0) : U = 0 := by
  rcases h with rfl | h
  · exact (hx rfl).elim
  · have hn : W.NonsingularLift ⟦P⟧ := h ▸ U.nonsingular
    apply Jacobian.Point.ext
    rw [← h, Jacobian.Point.zero_point]
    exact Quotient.sound (Jacobian.equiv_zero_of_Z_eq_zero hn hz)


private def curve (a b : F) : Jacobian F := ⟨0,0,0,a,b⟩

private def doubleFormula (a : F) (P : Fin 3 → F) : Fin 3 → F :=
  let x := P 0
  let y := P 1
  let z := P 2
  let m := 3*x^2 + a*z^4
  let v := 4*x*y^2
  let X := m^2 - 2*v
  ![X, m*(v-X) - 8*y^4, 2*y*z]

private def mixedFormula (u v : F) (P : Fin 3 → F) : Fin 3 → F :=
  let x := P 0
  let y := P 1
  let z := P 2
  let h := x-u*z^2
  let r := y-v*z^3
  let X := r^2 - (x+u*z^2)*h^2
  ![X, r*(x*h^2-X)-y*h^3, z*h]

private theorem double_formula_eq (a b : F) (P : Fin 3 → F) :
    doubleFormula a P = (curve a b).dblXYZ P := by
  ext i
  fin_cases i <;>
    simp [doubleFormula, Jacobian.dblXYZ, Jacobian.dblX, Jacobian.dblY,
      Jacobian.negDblY, Jacobian.dblZ, Jacobian.dblU_eq, Jacobian.negY, curve] <;> ring

private theorem mixed_formula_eq (a b u v : F) (P : Fin 3 → F)
    (hP : (curve a b).Equation P) (hQ : (curve a b).Equation ![u,v,1]) :
    mixedFormula u v P = P 2 • (curve a b).addXYZ P ![u,v,1] := by
  let W := curve a b
  let Q : Fin 3 → F := ![u,v,1]
  have hx := Jacobian.addX_eq' hP hQ
  have hy := Jacobian.negAddY_eq' (W' := W) P Q
  change mixedFormula u v P = P 2 • W.addXYZ P Q
  have ha₁ : W.a₁ = 0 := rfl
  have ha₂ : W.a₂ = 0 := rfl
  have ha₃ : W.a₃ = 0 := rfl
  have hc₁ : (curve a b).a₁ = 0 := rfl
  have hc₂ : (curve a b).a₂ = 0 := rfl
  change W.addX P Q * _ = _ at hx
  simp [Jacobian.addZ, Q, hc₁, hc₂] at hx hy
  ext i
  fin_cases i
  · simp [mixedFormula, Jacobian.smul_fin3, Jacobian.addXYZ, Q]
    linear_combination -hx
  · simp [mixedFormula, Jacobian.smul_fin3, Jacobian.addXYZ, Jacobian.addY,
      Jacobian.negY, Q, ha₁, ha₃]
    linear_combination hy + (P 1 - v * (P 2)^3)*hx
  · simp [mixedFormula, Jacobian.smul_fin3, Jacobian.addXYZ, Jacobian.addZ, Q]

private theorem equation_of_represents {P : Fin 3 → F} {U : W.Point} (h : Represents P U) :
    W.Equation P := by
  rcases h with rfl | h
  · rw [Jacobian.equation_iff]
    simp [zeroRep]
  · have hn : W.NonsingularLift ⟦P⟧ := h ▸ U.nonsingular
    exact hn.left

private theorem represents_scale {P : Fin 3 → F} {U : W.Point} (h : Represents P U) (s : F) :
    Represents (s • P) U := by
  rcases h with rfl | h
  · exact Or.inl (scale_zeroRep s)
  · by_cases hs : s = 0
    · exact Or.inl (hs ▸ zero_scale P)
    · exact Or.inr ((Jacobian.smul_eq P (isUnit_iff_ne_zero.mpr hs)).trans h)

private theorem represents_mixed {a b u v : F} {P : Fin 3 → F}
    {U V : (curve a b).Point} (hP : Represents P U) (hQ : Represents ![u,v,1] V) :
    Represents (mixedFormula u v P) (U+V) := by
  rw [mixed_formula_eq a b u v P (equation_of_represents hP) (equation_of_represents hQ)]
  exact represents_scale (represents_add hP hQ) _


private structure Raw where
  x : ℕ
  y : ℕ
  z : ℕ

private def Raw.reduce (p : ℕ) (R : Raw) : Fin 3 → ZMod p :=
  ![R.x, R.y, R.z]

private def diff (n x y : ℕ) : ℕ := (x % n + n - y % n) % n

private def rawDouble (n a : ℕ) (R : Raw) : Raw :=
  let yy := R.y^2%n
  let zz := R.z^2%n
  let m := (3*R.x^2 + a*(zz^2%n))%n
  let v := 4*R.x*yy%n
  let X := diff n (m^2) (2*v)
  ⟨X, diff n (m*diff n v X) (8*yy^2), 2*R.y*R.z%n⟩

private def rawMixed (n u v : ℕ) (R : Raw) : Raw :=
  let zz := R.z^2%n
  let zzz := zz*R.z%n
  let U := u*zz%n
  let h := diff n R.x U
  let r := diff n R.y (v*zzz)
  let hh := h^2%n
  let X := diff n (r^2) ((R.x+U)*hh)
  ⟨X, diff n (r*diff n (R.x*hh) X) (R.y*(hh*h%n)), R.z*h%n⟩

private theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t%n : ℕ) : ZMod p) = t := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

private theorem cast_diff {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((diff n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b%n ≤ a%n+n := by have := Nat.mod_lt b hn; omega
  simp only [diff, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

private theorem rawDouble_reduce {p n : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (a : ℕ) (R : Raw) : (rawDouble n a R).reduce p = doubleFormula (a : ZMod p) (R.reduce p) := by
  ext i
  fin_cases i <;>
    simp [Raw.reduce, rawDouble, doubleFormula, cast_diff hp hn, cast_mod hp] <;> ring

private theorem rawMixed_reduce {p n : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (u v : ℕ) (R : Raw) : (rawMixed n u v R).reduce p = mixedFormula (u : ZMod p) v (R.reduce p) := by
  ext i
  fin_cases i <;>
    simp [Raw.reduce, rawMixed, mixedFormula, cast_diff hp hn, cast_mod hp] <;> ring

private def rawMul (n a x y : ℕ) : ℕ → ℕ → Raw
  | 0, _ => ⟨1,1,0⟩
  | f+1, q =>
    if q = 0 then ⟨1,1,0⟩ else if q = 1 then ⟨x,y,1⟩ else
      let D := rawDouble n a (rawMul n a x y f (q/2))
      if q%2 = 1 then rawMixed n x y D else D

private theorem rawMul_rep {p n a b x y : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (V : (curve (a : ZMod p) b).Point) (hV : Represents ![(x : ZMod p),y,1] V) :
    ∀ f q, q < 2^f → Represents ((rawMul n a x y f q).reduce p) (q • V)
  | 0, q, h => by
    have hq : q = 0 := by simpa using h
    subst q
    simp only [zero_nsmul]
    right
    simp only [rawMul, Raw.reduce, Nat.cast_one, Nat.cast_zero, Jacobian.Point.zero_point]
  | f+1, q, h => by
    by_cases hz : q = 0
    · subst q
      simp only [zero_nsmul, rawMul, ↓reduceIte]
      right
      simp only [Raw.reduce, Nat.cast_one, Nat.cast_zero, Jacobian.Point.zero_point]
    by_cases ho : q = 1
    · subst q
      simpa [rawMul, Raw.reduce] using hV
    have hhalf : q/2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa [pow_succ] using h)
    have hR := rawMul_rep hp hn V hV f (q/2) hhalf
    have hD := represents_double hR
    rw [← double_formula_eq, ← rawDouble_reduce hp hn] at hD
    simp only [rawMul, if_neg hz, if_neg ho]
    by_cases hb : q%2=1
    · rw [if_pos hb, rawMixed_reduce hp hn]
      have hsum : q • V = ((q/2)•V+(q/2)•V)+V := by
        conv_lhs => rw [show q = q/2+q/2+1 by omega]
        simp [add_nsmul]
      rw [hsum]
      exact represents_mixed hD hV
    · rw [if_neg hb]
      have hsum : q • V = (q/2)•V+(q/2)•V := by
        conv_lhs => rw [show q = q/2+q/2 by omega]
        simp [add_nsmul]
      rwa [hsum]


private def code (p a b : ℕ) [Fact p.Prime] :
    (curve (a : ZMod p) b).toAffine.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem code_injective (p a b : ℕ) [Fact p.Prime] : Function.Injective (code p a b) := by
  rintro (_ | ⟨x,y,hy⟩) (_ | ⟨X,Y,hY⟩) h
  · rfl
  · contradiction
  · contradiction
  · have hh : x=X ∧ (y.val ≤ (-y).val ↔ Y.val ≤ (-Y).val) := by simpa [code] using h
    obtain ⟨rfl, hh⟩ := hh
    have e₁ := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
    have e₂ := (WeierstrassCurve.Affine.equation_iff ..).mp hY.1
    simp [curve] at e₁ e₂
    have e : y^2=Y^2 := by rw [e₁,e₂]
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp e
    · subst Y; rfl
    · have hv : y.val = Y.val := by
        have hh' := hh
        rw [h,neg_neg] at hh'
        rw [h]
        omega
      have he := ZMod.val_injective p hv
      subst Y; rfl

private def check (n q a x y : ℕ) : Bool :=
  let R := rawMul n a x y (q.log2+1) q
  decide (1 < n) && decide (2*n.sqrt+1 < q) && decide (Nat.Coprime n (2*y)) &&
    decide (Nat.Coprime n R.x) && (R.z == 0)

private theorem prime_of_check {n q : ℕ} (a x y : ℕ) (hq : q.Prime)
    (h : check n q a x y = true) : n.Prime := by
  let R := rawMul n a x y (q.log2+1) q
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn, hqsize⟩, hunit⟩, hX⟩, hZ⟩ := h
  change R.z = 0 at hZ
  change Nat.Coprime n R.x at hX
  by_contra hc
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hsmall : p ≤ n.sqrt := Nat.le_sqrt.mpr (by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0<n) hc)
  letI : Fact p.Prime := ⟨hp⟩
  let b := diff n (y^2) (x^3+a*x)
  let W := curve (a : ZMod p) b
  have hEq : W.toAffine.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [W, curve, b, cast_diff hpn (by omega)]
  have h2y : ((2 : ZMod p) * (y : ZMod p)) ≠ 0 := by
    have hd := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpn hunit)
    simpa using not_congr (ZMod.natCast_eq_zero_iff (2*y) p) |>.mpr hd
  have hnonsing : W.toAffine.Nonsingular x y := by
    apply (WeierstrassCurve.Affine.nonsingular_iff' ..).mpr
    exact ⟨hEq, Or.inr (by simpa [W, curve] using h2y)⟩
  let Q : W.Point := ⟨(Jacobian.nonsingularLift_some _ _).mpr hnonsing⟩
  have hQ : Q ≠ 0 := Jacobian.Point.mk_ne_zero _
  have hrep : Represents ![(x:ZMod p),y,1] Q := Or.inr rfl
  have hbound : q < 2^(q.log2+1) := by
    simpa [Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1<2) q
  have hR := rawMul_rep hpn (by omega) Q hrep (q.log2+1) q hbound
  have hRawX : (R.x : ZMod p) ≠ 0 := by
    exact fun hzero => hp.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left hpn hX) ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  have hRawZ : (R.z : ZMod p) = 0 := by rw [hZ]; simp
  have hzero : q • Q = 0 := infinity_of_representative hR hRawX hRawZ
  let inj := (code_injective p a b).comp (Jacobian.Point.toAffineAddEquiv W).injective
  letI := Fintype.ofInjective _ inj
  letI : Fact q.Prime := ⟨hq⟩
  have ho : addOrderOf Q = q := addOrderOf_eq_prime hzero hQ
  have hdiv : q ∣ Fintype.card W.Point := ho ▸ addOrderOf_dvd_card (x := Q)
  have hle := Nat.le_of_dvd Fintype.card_pos hdiv
  have hb := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hb
  omega


/-- The executable arithmetic of one primality implication. -/
def verify (n q a x : ℕ) : Bool := check n q a x x

theorem prime_of_verified {n q : ℕ} (a x : ℕ) (hq : q.Prime)
    (hw : verify n q a x = true) : n.Prime := prime_of_check a x x hq hw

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

theorem leaf2 : Nat.Prime 2 := by norm_num1
theorem leaf3 : Nat.Prime 3 := by norm_num1
theorem leaf5 : Nat.Prime 5 := by norm_num1
theorem leaf7 : Nat.Prime 7 := by norm_num1
theorem leaf11 : Nat.Prime 11 := by norm_num1
theorem leaf17 : Nat.Prime 17 := by norm_num1
theorem leaf571 : Nat.Prime 571 := by norm_num1
theorem leaf135899 : Nat.Prime 135899 := by
  apply pratt 135899 2 [(2,1),(7,1),(17,1),(571,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf7
  · exact leaf17
  · exact leaf571
theorem leaf104642231 : Nat.Prime 104642231 := by
  apply pratt 104642231 11 [(2,1),(5,1),(7,1),(11,1),(135899,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf7
  · exact leaf11
  · exact leaf135899
theorem leaf8371378481 : Nat.Prime 8371378481 := by
  apply pratt 8371378481 6 [(2,4),(5,1),(104642231,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf104642231
theorem leaf50228270887 : Nat.Prime 50228270887 := by
  apply pratt 50228270887 5 [(2,1),(3,1),(8371378481,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf8371378481
end OMA.JacobianReplay
