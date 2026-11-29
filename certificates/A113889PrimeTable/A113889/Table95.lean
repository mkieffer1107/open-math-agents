import OMAReductions.R_oeis_a113889_R1

/-!
Primality certificates for repeated leading sevens in OEIS A113889. Joshua
Albert reported numerical verification up to index 99 in the OEIS entry in
2006. The Lucas checker is adapted from @ehsanmok's A231577 proof. The
injective encoding of curve points is adapted from the repository's A072849
proof, which credits Kim Morrison's Apache-2.0-licensed Hex ECPP work.
The scalar verification uses Mathlib's Jacobian polynomial formulas.
-/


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

end OMA.JacobianReplay
namespace OMA.PrefixSeven
private theorem equalCoordinates {n q : ℕ} (a x : ℕ) (hq : q.Prime)
    (h : OMA.JacobianReplay.check n q a x x = true) : n.Prime :=
  OMA.JacobianReplay.prime_of_check a x x hq h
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
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf (p.log2+1) a (p - 1) p == 1 &&
    L.all (fun qk => pmf (p.log2+1) a ((p - 1) / qk.1) p != 1)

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
private theorem leaf2 : Nat.Prime 2 := by norm_num1
private theorem leaf5 : Nat.Prime 5 := by norm_num1
private theorem leaf19 : Nat.Prime 19 := by norm_num1
private theorem leaf409 : Nat.Prime 409 := by norm_num1
private theorem leaf77711 : Nat.Prime 77711 := by
  apply pratt 77711 14 [(2,1),(5,1),(19,1),(409,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf19
  · exact leaf409
private theorem leaf3 : Nat.Prime 3 := by norm_num1
private theorem leaf1619 : Nat.Prime 1619 := by norm_num1
private theorem leaf77713 : Nat.Prime 77713 := by
  apply pratt 77713 7 [(2,4),(3,1),(1619,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf1619
private theorem leaf643 : Nat.Prime 643 := by norm_num1
private theorem leaf7717 : Nat.Prime 7717 := by
  apply pratt 7717 2 [(2,2),(3,1),(643,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf643
private theorem leaf719 : Nat.Prime 719 := by norm_num1
private theorem leaf11 : Nat.Prime 11 := by norm_num1
private theorem leaf13 : Nat.Prime 13 := by norm_num1
private theorem leaf7723 : Nat.Prime 7723 := by
  apply pratt 7723 3 [(2,1),(3,3),(11,1),(13,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf11
  · exact leaf13
private theorem leaf7 : Nat.Prime 7 := by norm_num1
private theorem leaf107 : Nat.Prime 107 := by norm_num1
private theorem leaf4409 : Nat.Prime 4409 := by norm_num1
private theorem leaf28351 : Nat.Prime 28351 := by
  apply pratt 28351 6 [(2,1),(3,4),(5,2),(7,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf7
private theorem leaf283511 : Nat.Prime 283511 := by
  apply pratt 283511 13 [(2,1),(5,1),(28351,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf28351
private theorem leaf241 : Nat.Prime 241 := by norm_num1
private theorem leaf2693 : Nat.Prime 2693 := by norm_num1
private theorem leaf1298027 : Nat.Prime 1298027 := by
  apply pratt 1298027 2 [(2,1),(241,1),(2693,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf241
  · exact leaf2693
private theorem leaf77777777777777777729 : Nat.Prime 77777777777777777729 := by
  apply pratt 77777777777777777729 3 [(2,6),(7,1),(107,1),(4409,1),(283511,1),(1298027,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf7
  · exact leaf107
  · exact leaf4409
  · exact leaf283511
  · exact leaf1298027
private theorem leaf2591 : Nat.Prime 2591 := by norm_num1
private theorem leaf77731 : Nat.Prime 77731 := by
  apply pratt 77731 2 [(2,1),(3,1),(5,1),(2591,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf2591
private theorem leaf67 : Nat.Prime 67 := by norm_num1
private theorem leaf1451 : Nat.Prime 1451 := by norm_num1
private theorem leaf777737 : Nat.Prime 777737 := by
  apply pratt 777737 3 [(2,3),(67,1),(1451,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf67
  · exact leaf1451
private theorem leaf43 : Nat.Prime 43 := by norm_num1
private theorem leaf7741 : Nat.Prime 7741 := by
  apply pratt 7741 7 [(2,2),(3,2),(5,1),(43,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf43
private theorem leaf743 : Nat.Prime 743 := by norm_num1
private theorem leaf113 : Nat.Prime 113 := by norm_num1
private theorem leaf38873 : Nat.Prime 38873 := by
  apply pratt 38873 3 [(2,3),(43,1),(113,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf43
  · exact leaf113
private theorem leaf77747 : Nat.Prime 77747 := by
  apply pratt 77747 2 [(2,1),(38873,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf38873
private theorem leaf17 : Nat.Prime 17 := by norm_num1
private theorem leaf7753 : Nat.Prime 7753 := by
  apply pratt 7753 10 [(2,3),(3,1),(17,1),(19,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf17
  · exact leaf19
private theorem leaf431 : Nat.Prime 431 := by norm_num1
private theorem leaf7759 : Nat.Prime 7759 := by
  apply pratt 7759 3 [(2,1),(3,2),(431,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf431
private theorem leaf761 : Nat.Prime 761 := by norm_num1
private theorem leaf71 : Nat.Prime 71 := by norm_num1
private theorem leaf281 : Nat.Prime 281 := by norm_num1
private theorem leaf58655941 : Nat.Prime 58655941 := by
  apply pratt 58655941 22 [(2,2),(3,1),(5,1),(7,2),(71,1),(281,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf7
  · exact leaf71
  · exact leaf281
private theorem leaf77777777767 : Nat.Prime 77777777767 := by
  apply pratt 77777777767 3 [(2,1),(3,1),(13,1),(17,1),(58655941,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf13
  · exact leaf17
  · exact leaf58655941
private theorem leaf37 : Nat.Prime 37 := by norm_num1
private theorem leaf101 : Nat.Prime 101 := by norm_num1
private theorem leaf9901 : Nat.Prime 9901 := by
  apply pratt 9901 2 [(2,2),(3,2),(5,2),(11,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf11
private theorem leaf7777777777771 : Nat.Prime 7777777777771 := by
  apply pratt 7777777777771 10 [(2,1),(3,1),(5,1),(7,2),(11,1),(13,1),(37,1),(101,1),(9901,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf7
  · exact leaf11
  · exact leaf13
  · exact leaf37
  · exact leaf101
  · exact leaf9901
private theorem leaf773 : Nat.Prime 773 := by norm_num1
private theorem leaf1103 : Nat.Prime 1103 := by norm_num1
private theorem leaf1307 : Nat.Prime 1307 := by norm_num1
private theorem leaf403653881 : Nat.Prime 403653881 := by
  apply pratt 403653881 12 [(2,3),(5,1),(7,1),(1103,1),(1307,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf7
  · exact leaf1103
  · exact leaf1307
private theorem leaf29 : Nat.Prime 29 := by norm_num1
private theorem leaf709 : Nat.Prime 709 := by norm_num1
private theorem leaf1907 : Nat.Prime 1907 := by norm_num1
private theorem leaf1176294811 : Nat.Prime 1176294811 := by
  apply pratt 1176294811 2 [(2,1),(3,1),(5,1),(29,1),(709,1),(1907,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf29
  · exact leaf709
  · exact leaf1907
private theorem leaf31 : Nat.Prime 31 := by norm_num1
private theorem leaf41 : Nat.Prime 41 := by norm_num1
private theorem leaf2039 : Nat.Prime 2039 := by norm_num1
private theorem leaf2083 : Nat.Prime 2083 := by norm_num1
private theorem leaf283289 : Nat.Prime 283289 := by
  apply pratt 283289 3 [(2,3),(17,1),(2083,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf17
  · exact leaf2083
private theorem leaf3599766920873 : Nat.Prime 3599766920873 := by
  apply pratt 3599766920873 3 [(2,3),(19,1),(41,1),(2039,1),(283289,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf19
  · exact leaf41
  · exact leaf2039
  · exact leaf283289
private theorem leaf223185549094127 : Nat.Prime 223185549094127 := by
  apply pratt 223185549094127 5 [(2,1),(31,1),(3599766920873,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf31
  · exact leaf3599766920873
private theorem leaf853 : Nat.Prime 853 := by norm_num1
private theorem leaf122833 : Nat.Prime 122833 := by
  apply pratt 122833 10 [(2,4),(3,2),(853,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf853
private theorem leaf23 : Nat.Prime 23 := by norm_num1
private theorem leaf73 : Nat.Prime 73 := by norm_num1
private theorem leaf1303 : Nat.Prime 1303 := by norm_num1
private theorem leaf43754741 : Nat.Prime 43754741 := by
  apply pratt 43754741 2 [(2,2),(5,1),(23,1),(73,1),(1303,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf23
  · exact leaf73
  · exact leaf1303
private theorem leaf838426071795469 : Nat.Prime 838426071795469 := by
  apply pratt 838426071795469 2 [(2,2),(3,1),(13,1),(122833,1),(43754741,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf13
  · exact leaf122833
  · exact leaf43754741
private theorem leaf389 : Nat.Prime 389 := by norm_num1
private theorem leaf1699 : Nat.Prime 1699 := by norm_num1
private theorem leaf2879 : Nat.Prime 2879 := by norm_num1
private theorem leaf89 : Nat.Prime 89 := by norm_num1
private theorem leaf109 : Nat.Prime 109 := by norm_num1
private theorem leaf11059141 : Nat.Prime 11059141 := by
  apply pratt 11059141 14 [(2,2),(3,1),(5,1),(19,1),(89,1),(109,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf19
  · exact leaf89
  · exact leaf109
private theorem leaf4376927724399657233 : Nat.Prime 4376927724399657233 := by
  apply pratt 4376927724399657233 3 [(2,4),(13,1),(389,1),(1699,1),(2879,1),(11059141,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf13
  · exact leaf389
  · exact leaf1699
  · exact leaf2879
  · exact leaf11059141
private theorem leaf777777777777777777777777777777777777777777777777777777777777777779 : Nat.Prime 777777777777777777777777777777777777777777777777777777777777777779 := by
  apply pratt 777777777777777777777777777777777777777777777777777777777777777779 2 [(2,1),(403653881,1),(1176294811,1),(223185549094127,1),(838426071795469,1),(4376927724399657233,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf403653881
  · exact leaf1176294811
  · exact leaf223185549094127
  · exact leaf838426071795469
  · exact leaf4376927724399657233
private theorem leaf3889 : Nat.Prime 3889 := by norm_num1
private theorem leaf38891 : Nat.Prime 38891 := by
  apply pratt 38891 2 [(2,1),(5,1),(3889,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf3889
private theorem leaf77783 : Nat.Prime 77783 := by
  apply pratt 77783 5 [(2,1),(38891,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf38891
private theorem leaf59 : Nat.Prime 59 := by norm_num1
private theorem leaf7789 : Nat.Prime 7789 := by
  apply pratt 7789 2 [(2,2),(3,1),(11,1),(59,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf11
  · exact leaf59
private theorem leaf797 : Nat.Prime 797 := by norm_num1
private theorem leaf257 : Nat.Prime 257 := by norm_num1
private theorem leaf77101 : Nat.Prime 77101 := by
  apply pratt 77101 7 [(2,2),(3,1),(5,2),(257,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf257
private theorem leaf53 : Nat.Prime 53 := by norm_num1
private theorem leaf7103 : Nat.Prime 7103 := by
  apply pratt 7103 5 [(2,1),(53,1),(67,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf53
  · exact leaf67
private theorem leaf149 : Nat.Prime 149 := by norm_num1
private theorem leaf77777107 : Nat.Prime 77777107 := by
  apply pratt 77777107 5 [(2,1),(3,1),(11,2),(149,1),(719,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf11
  · exact leaf149
  · exact leaf719
private theorem leaf1777 : Nat.Prime 1777 := by norm_num1
private theorem leaf7109 : Nat.Prime 7109 := by
  apply pratt 7109 2 [(2,2),(1777,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf1777
private theorem leaf1181 : Nat.Prime 1181 := by norm_num1
private theorem leaf66137 : Nat.Prime 66137 := by
  apply pratt 66137 3 [(2,3),(7,1),(1181,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf7
  · exact leaf1181
private theorem leaf77777113 : Nat.Prime 77777113 := by
  apply pratt 77777113 10 [(2,3),(3,1),(7,2),(66137,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf7
  · exact leaf66137
private theorem leaf509 : Nat.Prime 509 := by norm_num1
private theorem leaf7127 : Nat.Prime 7127 := by
  apply pratt 7127 5 [(2,1),(7,1),(509,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf7
  · exact leaf509
private theorem leaf151 : Nat.Prime 151 := by norm_num1
private theorem leaf22349 : Nat.Prime 22349 := by
  apply pratt 22349 2 [(2,2),(37,1),(151,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf37
  · exact leaf151
private theorem leaf44699 : Nat.Prime 44699 := by
  apply pratt 44699 2 [(2,1),(22349,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf22349
private theorem leaf89399 : Nat.Prime 89399 := by
  apply pratt 89399 7 [(2,1),(44699,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf44699
private theorem leaf77777131 : Nat.Prime 77777131 := by
  apply pratt 77777131 15 [(2,1),(3,1),(5,1),(29,1),(89399,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf29
  · exact leaf89399
private theorem leaf1607 : Nat.Prime 1607 := by norm_num1
private theorem leaf77137 : Nat.Prime 77137 := by
  apply pratt 77137 13 [(2,4),(3,1),(1607,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf1607
private theorem leaf191 : Nat.Prime 191 := by norm_num1
private theorem leaf20359 : Nat.Prime 20359 := by
  apply pratt 20359 11 [(2,1),(3,3),(13,1),(29,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf13
  · exact leaf29
private theorem leaf7777139 : Nat.Prime 7777139 := by
  apply pratt 7777139 2 [(2,1),(191,1),(20359,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf191
  · exact leaf20359
private theorem leaf47 : Nat.Prime 47 := by norm_num1
private theorem leaf179 : Nat.Prime 179 := by norm_num1
private theorem leaf1531 : Nat.Prime 1531 := by norm_num1
private theorem leaf9187 : Nat.Prime 9187 := by
  apply pratt 9187 3 [(2,1),(3,1),(1531,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf1531
private theorem leaf1747 : Nat.Prime 1747 := by norm_num1
private theorem leaf27953 : Nat.Prime 27953 := by
  apply pratt 27953 3 [(2,4),(1747,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf1747
private theorem leaf77777777777149 : Nat.Prime 77777777777149 := by
  apply pratt 77777777777149 2 [(2,2),(3,2),(47,1),(179,1),(9187,1),(27953,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf47
  · exact leaf179
  · exact leaf9187
  · exact leaf27953
private theorem leaf7151 : Nat.Prime 7151 := by
  apply pratt 7151 7 [(2,1),(5,2),(11,1),(13,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf11
  · exact leaf13
private theorem leaf2243 : Nat.Prime 2243 := by norm_num1
private theorem leaf94207 : Nat.Prime 94207 := by
  apply pratt 94207 6 [(2,1),(3,1),(7,1),(2243,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf7
  · exact leaf2243
private theorem leaf3727 : Nat.Prime 3727 := by norm_num1
private theorem leaf20640127 : Nat.Prime 20640127 := by
  apply pratt 20640127 3 [(2,1),(3,1),(13,1),(71,1),(3727,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf13
  · exact leaf71
  · exact leaf3727
private theorem leaf7777777777157 : Nat.Prime 7777777777157 := by
  apply pratt 7777777777157 2 [(2,2),(94207,1),(20640127,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf94207
  · exact leaf20640127
private theorem leaf1489 : Nat.Prime 1489 := by norm_num1
private theorem leaf1249 : Nat.Prime 1249 := by norm_num1
private theorem leaf9697 : Nat.Prime 9697 := by
  apply pratt 9697 10 [(2,5),(3,1),(101,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf101
private theorem leaf1489139664457 : Nat.Prime 1489139664457 := by
  apply pratt 1489139664457 5 [(2,3),(3,1),(47,1),(109,1),(1249,1),(9697,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf47
  · exact leaf109
  · exact leaf1249
  · exact leaf9697
private theorem leaf1409 : Nat.Prime 1409 := by norm_num1
private theorem leaf19727 : Nat.Prime 19727 := by
  apply pratt 19727 5 [(2,1),(7,1),(1409,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf7
  · exact leaf1409
private theorem leaf2593 : Nat.Prime 2593 := by norm_num1
private theorem leaf181 : Nat.Prime 181 := by norm_num1
private theorem leaf6361 : Nat.Prime 6361 := by
  apply pratt 6361 19 [(2,3),(3,1),(5,1),(53,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf53
private theorem leaf6908047 : Nat.Prime 6908047 := by
  apply pratt 6908047 3 [(2,1),(3,1),(181,1),(6361,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf181
  · exact leaf6361
private theorem leaf2652690049 : Nat.Prime 2652690049 := by
  apply pratt 2652690049 19 [(2,7),(3,1),(6908047,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf6908047
private theorem leaf127329122353 : Nat.Prime 127329122353 := by
  apply pratt 127329122353 5 [(2,4),(3,1),(2652690049,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf2652690049
private theorem leaf1320657657045317 : Nat.Prime 1320657657045317 := by
  apply pratt 1320657657045317 2 [(2,2),(2593,1),(127329122353,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf2593
  · exact leaf127329122353
private theorem leaf19487354973198660407333 : Nat.Prime 19487354973198660407333 := by
  apply pratt 19487354973198660407333 3 [(2,2),(11,1),(17,1),(19727,1),(1320657657045317,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf11
  · exact leaf17
  · exact leaf19727
  · exact leaf1320657657045317
private theorem leaf777777777777777777777777777777777777163 : Nat.Prime 777777777777777777777777777777777777163 := by
  apply pratt 777777777777777777777777777777777777163 2 [(2,1),(3,2),(1489,1),(1489139664457,1),(19487354973198660407333,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf1489
  · exact leaf1489139664457
  · exact leaf19487354973198660407333
private theorem leaf1429 : Nat.Prime 1429 := by norm_num1
private theorem leaf77167 : Nat.Prime 77167 := by
  apply pratt 77167 21 [(2,1),(3,3),(1429,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf1429
private theorem leaf1039 : Nat.Prime 1039 := by norm_num1
private theorem leaf777173 : Nat.Prime 777173 := by
  apply pratt 777173 2 [(2,2),(11,1),(17,1),(1039,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf11
  · exact leaf17
  · exact leaf1039
private theorem leaf197 : Nat.Prime 197 := by norm_num1
private theorem leaf7487 : Nat.Prime 7487 := by
  apply pratt 7487 5 [(2,1),(19,1),(197,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf19
  · exact leaf197
private theorem leaf4941421 : Nat.Prime 4941421 := by
  apply pratt 4941421 2 [(2,2),(3,1),(5,1),(11,1),(7487,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf11
  · exact leaf7487
private theorem leaf78699809 : Nat.Prime 78699809 := by
  apply pratt 78699809 6 [(2,5),(11,1),(47,1),(67,1),(71,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf11
  · exact leaf47
  · exact leaf67
  · exact leaf71
private theorem leaf777777777777179 : Nat.Prime 777777777777179 := by
  apply pratt 777777777777179 2 [(2,1),(4941421,1),(78699809,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf4941421
  · exact leaf78699809
private theorem leaf12953 : Nat.Prime 12953 := by
  apply pratt 12953 3 [(2,3),(1619,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf1619
private theorem leaf777181 : Nat.Prime 777181 := by
  apply pratt 777181 2 [(2,2),(3,1),(5,1),(12953,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf12953
private theorem leaf83 : Nat.Prime 83 := by norm_num1
private theorem leaf77191 : Nat.Prime 77191 := by
  apply pratt 77191 6 [(2,1),(3,1),(5,1),(31,1),(83,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf31
  · exact leaf83
private theorem leaf7193 : Nat.Prime 7193 := by
  apply pratt 7193 3 [(2,3),(29,1),(31,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf29
  · exact leaf31
private theorem leaf61 : Nat.Prime 61 := by norm_num1
private theorem leaf353 : Nat.Prime 353 := by norm_num1
private theorem leaf77777197 : Nat.Prime 77777197 := by
  apply pratt 77777197 6 [(2,2),(3,1),(7,1),(43,1),(61,1),(353,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf7
  · exact leaf43
  · exact leaf61
  · exact leaf353
private theorem leaf129533 : Nat.Prime 129533 := by
  apply pratt 129533 2 [(2,2),(13,1),(47,1),(53,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf13
  · exact leaf47
  · exact leaf53
private theorem leaf777199 : Nat.Prime 777199 := by
  apply pratt 777199 6 [(2,1),(3,1),(129533,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf129533
private theorem leaf103 : Nat.Prime 103 := by norm_num1
private theorem leaf7211 : Nat.Prime 7211 := by
  apply pratt 7211 2 [(2,1),(5,1),(7,1),(103,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf7
  · exact leaf103
private theorem leaf3888611 : Nat.Prime 3888611 := by
  apply pratt 3888611 2 [(2,1),(5,1),(11,1),(23,1),(29,1),(53,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf11
  · exact leaf23
  · exact leaf29
  · exact leaf53
private theorem leaf7777223 : Nat.Prime 7777223 := by
  apply pratt 7777223 5 [(2,1),(3888611,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf3888611
private theorem leaf79 : Nat.Prime 79 := by norm_num1
private theorem leaf7337521 : Nat.Prime 7337521 := by
  apply pratt 7337521 46 [(2,4),(3,3),(5,1),(43,1),(79,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf43
  · exact leaf79
private theorem leaf777777227 : Nat.Prime 777777227 := by
  apply pratt 777777227 2 [(2,1),(53,1),(7337521,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf53
  · exact leaf7337521
private theorem leaf139 : Nat.Prime 139 := by norm_num1
private theorem leaf7229 : Nat.Prime 7229 := by
  apply pratt 7229 2 [(2,2),(13,1),(139,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf13
  · exact leaf139
private theorem leaf3407 : Nat.Prime 3407 := by norm_num1
private theorem leaf48611077 : Nat.Prime 48611077 := by
  apply pratt 48611077 2 [(2,2),(3,1),(29,1),(41,1),(3407,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf29
  · exact leaf41
  · exact leaf3407
private theorem leaf777777233 : Nat.Prime 777777233 := by
  apply pratt 777777233 3 [(2,4),(48611077,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf48611077
private theorem leaf613 : Nat.Prime 613 := by norm_num1
private theorem leaf77239 : Nat.Prime 77239 := by
  apply pratt 77239 3 [(2,1),(3,2),(7,1),(613,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf7
  · exact leaf613
private theorem leaf127 : Nat.Prime 127 := by norm_num1
private theorem leaf777241 : Nat.Prime 777241 := by
  apply pratt 777241 7 [(2,3),(3,2),(5,1),(17,1),(127,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf17
  · exact leaf127
private theorem leaf3109 : Nat.Prime 3109 := by norm_num1
private theorem leaf777251 : Nat.Prime 777251 := by
  apply pratt 777251 2 [(2,1),(5,3),(3109,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf3109
private theorem leaf2111 : Nat.Prime 2111 := by norm_num1
private theorem leaf42221 : Nat.Prime 42221 := by
  apply pratt 42221 2 [(2,2),(5,1),(2111,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf2111
private theorem leaf30298661 : Nat.Prime 30298661 := by
  apply pratt 30298661 2 [(2,2),(5,1),(7,2),(43,1),(719,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf7
  · exact leaf43
  · exact leaf719
private theorem leaf97222222222157 : Nat.Prime 97222222222157 := by
  apply pratt 97222222222157 2 [(2,2),(19,1),(42221,1),(30298661,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf19
  · exact leaf42221
  · exact leaf30298661
private theorem leaf777777777777257 : Nat.Prime 777777777777257 := by
  apply pratt 777777777777257 3 [(2,3),(97222222222157,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf97222222222157
private theorem leaf163 : Nat.Prime 163 := by norm_num1
private theorem leaf77263 : Nat.Prime 77263 := by
  apply pratt 77263 5 [(2,1),(3,1),(79,1),(163,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf79
  · exact leaf163
private theorem leaf137 : Nat.Prime 137 := by norm_num1
private theorem leaf77269 : Nat.Prime 77269 := by
  apply pratt 77269 2 [(2,2),(3,1),(47,1),(137,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf47
  · exact leaf137
private theorem leaf379 : Nat.Prime 379 := by norm_num1
private theorem leaf40933 : Nat.Prime 40933 := by
  apply pratt 40933 2 [(2,2),(3,3),(379,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf379
private theorem leaf7777271 : Nat.Prime 7777271 := by
  apply pratt 7777271 13 [(2,1),(5,1),(19,1),(40933,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf19
  · exact leaf40933
private theorem leaf2399 : Nat.Prime 2399 := by norm_num1
private theorem leaf777277 : Nat.Prime 777277 := by
  apply pratt 777277 2 [(2,2),(3,4),(2399,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf2399
private theorem leaf777777281 : Nat.Prime 777777281 := by
  apply pratt 777777281 3 [(2,7),(5,1),(7,1),(139,1),(1249,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf7
  · exact leaf139
  · exact leaf1249
private theorem leaf331 : Nat.Prime 331 := by norm_num1
private theorem leaf7283 : Nat.Prime 7283 := by
  apply pratt 7283 2 [(2,1),(11,1),(331,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf11
  · exact leaf331
private theorem leaf7307 : Nat.Prime 7307 := by
  apply pratt 7307 2 [(2,1),(13,1),(281,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf13
  · exact leaf281
private theorem leaf13693 : Nat.Prime 13693 := by
  apply pratt 13693 6 [(2,2),(3,1),(7,1),(163,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf7
  · exact leaf163
private theorem leaf54773 : Nat.Prime 54773 := by
  apply pratt 54773 2 [(2,2),(13693,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf13693
private theorem leaf1095461 : Nat.Prime 1095461 := by
  apply pratt 1095461 2 [(2,2),(5,1),(54773,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf54773
private theorem leaf777777311 : Nat.Prime 777777311 := by
  apply pratt 777777311 11 [(2,1),(5,1),(71,1),(1095461,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf71
  · exact leaf1095461
private theorem leaf2699 : Nat.Prime 2699 := by norm_num1
private theorem leaf777313 : Nat.Prime 777313 := by
  apply pratt 777313 5 [(2,5),(3,2),(2699,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf2699
private theorem leaf77317 : Nat.Prime 77317 := by
  apply pratt 77317 2 [(2,2),(3,1),(17,1),(379,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf17
  · exact leaf379
private theorem leaf733 : Nat.Prime 733 := by norm_num1
private theorem leaf7331 : Nat.Prime 7331 := by
  apply pratt 7331 2 [(2,1),(5,1),(733,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf733
private theorem leaf4789 : Nat.Prime 4789 := by norm_num1
private theorem leaf7777337 : Nat.Prime 7777337 := by
  apply pratt 7777337 3 [(2,3),(7,1),(29,1),(4789,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf7
  · exact leaf29
  · exact leaf4789
private theorem leaf4297 : Nat.Prime 4297 := by norm_num1
private theorem leaf77347 : Nat.Prime 77347 := by
  apply pratt 77347 3 [(2,1),(3,2),(4297,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf4297
private theorem leaf167 : Nat.Prime 167 := by norm_num1
private theorem leaf7349 : Nat.Prime 7349 := by
  apply pratt 7349 2 [(2,2),(11,1),(167,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf11
  · exact leaf167
private theorem leaf6073 : Nat.Prime 6073 := by
  apply pratt 6073 10 [(2,3),(3,1),(11,1),(23,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf11
  · exact leaf23
private theorem leaf97169 : Nat.Prime 97169 := by
  apply pratt 97169 3 [(2,4),(6073,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf6073
private theorem leaf777353 : Nat.Prime 777353 := by
  apply pratt 777353 3 [(2,3),(97169,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf97169
private theorem leaf293 : Nat.Prime 293 := by norm_num1
private theorem leaf12893 : Nat.Prime 12893 := by
  apply pratt 12893 3 [(2,2),(11,1),(293,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf11
  · exact leaf293
private theorem leaf77359 : Nat.Prime 77359 := by
  apply pratt 77359 3 [(2,1),(3,1),(12893,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf12893
private theorem leaf91733 : Nat.Prime 91733 := by
  apply pratt 91733 2 [(2,2),(17,1),(19,1),(71,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf17
  · exact leaf19
  · exact leaf71
private theorem leaf152389 : Nat.Prime 152389 := by
  apply pratt 152389 7 [(2,2),(3,3),(17,1),(83,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf17
  · exact leaf83
private theorem leaf51031 : Nat.Prime 51031 := by
  apply pratt 51031 3 [(2,1),(3,6),(5,1),(7,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf7
private theorem leaf5006447287 : Nat.Prime 5006447287 := by
  apply pratt 5006447287 3 [(2,1),(3,1),(83,1),(197,1),(51031,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf83
  · exact leaf197
  · exact leaf51031
private theorem leaf65353 : Nat.Prime 65353 := by
  apply pratt 65353 5 [(2,3),(3,1),(7,1),(389,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf7
  · exact leaf389
private theorem leaf1366291 : Nat.Prime 1366291 := by
  apply pratt 1366291 3 [(2,1),(3,2),(5,1),(17,1),(19,1),(47,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf17
  · exact leaf19
  · exact leaf47
private theorem leaf49186477 : Nat.Prime 49186477 := by
  apply pratt 49186477 2 [(2,2),(3,2),(1366291,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf1366291
private theorem leaf491864771 : Nat.Prime 491864771 := by
  apply pratt 491864771 2 [(2,1),(5,1),(49186477,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf49186477
private theorem leaf3278773514674627 : Nat.Prime 3278773514674627 := by
  apply pratt 3278773514674627 3 [(2,1),(3,1),(17,1),(65353,1),(491864771,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf17
  · exact leaf65353
  · exact leaf491864771
private theorem leaf8419 : Nat.Prime 8419 := by
  apply pratt 8419 3 [(2,1),(3,1),(23,1),(61,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf23
  · exact leaf61
private theorem leaf26387 : Nat.Prime 26387 := by
  apply pratt 26387 2 [(2,1),(79,1),(167,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf79
  · exact leaf167
private theorem leaf199 : Nat.Prime 199 := by norm_num1
private theorem leaf68059 : Nat.Prime 68059 := by
  apply pratt 68059 2 [(2,1),(3,2),(19,1),(199,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf19
  · exact leaf199
private theorem leaf816709 : Nat.Prime 816709 := by
  apply pratt 816709 2 [(2,2),(3,1),(68059,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf68059
private theorem leaf17780498946998747 : Nat.Prime 17780498946998747 := by
  apply pratt 17780498946998747 2 [(2,1),(7,2),(8419,1),(26387,1),(816709,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf7
  · exact leaf8419
  · exact leaf26387
  · exact leaf816709
private theorem leaf2371 : Nat.Prime 2371 := by norm_num1
private theorem leaf137519 : Nat.Prime 137519 := by
  apply pratt 137519 7 [(2,1),(29,1),(2371,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf29
  · exact leaf2371
private theorem leaf439 : Nat.Prime 439 := by norm_num1
private theorem leaf553141 : Nat.Prime 553141 := by
  apply pratt 553141 2 [(2,2),(3,2),(5,1),(7,1),(439,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf7
  · exact leaf439
private theorem leaf6637693 : Nat.Prime 6637693 := by
  apply pratt 6637693 2 [(2,2),(3,1),(553141,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf553141
private theorem leaf39826159 : Nat.Prime 39826159 := by
  apply pratt 39826159 3 [(2,1),(3,1),(6637693,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf6637693
private theorem leaf17921771551 : Nat.Prime 17921771551 := by
  apply pratt 17921771551 3 [(2,1),(3,2),(5,2),(39826159,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf39826159
private theorem leaf537653146531 : Nat.Prime 537653146531 := by
  apply pratt 537653146531 3 [(2,1),(3,1),(5,1),(17921771551,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf17921771551
private theorem leaf3225918879187 : Nat.Prime 3225918879187 := by
  apply pratt 3225918879187 2 [(2,1),(3,1),(537653146531,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf537653146531
private theorem leaf887250276693834107 : Nat.Prime 887250276693834107 := by
  apply pratt 887250276693834107 2 [(2,1),(137519,1),(3225918879187,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf137519
  · exact leaf3225918879187
private theorem leaf809 : Nat.Prime 809 := by norm_num1
private theorem leaf1163 : Nat.Prime 1163 := by norm_num1
private theorem leaf55661 : Nat.Prime 55661 := by
  apply pratt 55661 2 [(2,2),(5,1),(11,2),(23,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf11
  · exact leaf23
private theorem leaf111323 : Nat.Prime 111323 := by
  apply pratt 111323 2 [(2,1),(55661,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf55661
private theorem leaf222647 : Nat.Prime 222647 := by
  apply pratt 222647 5 [(2,1),(111323,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf111323
private theorem leaf3821 : Nat.Prime 3821 := by norm_num1
private theorem leaf7643 : Nat.Prime 7643 := by
  apply pratt 7643 2 [(2,1),(3821,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf3821
private theorem leaf15287 : Nat.Prime 15287 := by
  apply pratt 15287 5 [(2,1),(7643,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf7643
private theorem leaf7246039 : Nat.Prime 7246039 := by
  apply pratt 7246039 6 [(2,1),(3,1),(79,1),(15287,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf79
  · exact leaf15287
private theorem leaf3226617690467 : Nat.Prime 3226617690467 := by
  apply pratt 3226617690467 2 [(2,1),(222647,1),(7246039,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf222647
  · exact leaf7246039
private theorem leaf6446782145553067 : Nat.Prime 6446782145553067 := by
  apply pratt 6446782145553067 3 [(2,1),(3,3),(37,1),(3226617690467,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf37
  · exact leaf3226617690467
private theorem leaf373 : Nat.Prime 373 := by norm_num1
private theorem leaf52967 : Nat.Prime 52967 := by
  apply pratt 52967 5 [(2,1),(71,1),(373,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf71
  · exact leaf373
private theorem leaf2383 : Nat.Prime 2383 := by norm_num1
private theorem leaf867413 : Nat.Prime 867413 := by
  apply pratt 867413 2 [(2,2),(7,1),(13,1),(2383,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf7
  · exact leaf13
  · exact leaf2383
private theorem leaf347 : Nat.Prime 347 := by norm_num1
private theorem leaf478861 : Nat.Prime 478861 := by
  apply pratt 478861 2 [(2,2),(3,1),(5,1),(23,1),(347,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf23
  · exact leaf347
private theorem leaf19154441 : Nat.Prime 19154441 := by
  apply pratt 19154441 3 [(2,3),(5,1),(478861,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf478861
private theorem leaf383 : Nat.Prime 383 := by norm_num1
private theorem leaf15973 : Nat.Prime 15973 := by
  apply pratt 15973 7 [(2,2),(3,1),(11,3)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf11
private theorem leaf191677 : Nat.Prime 191677 := by
  apply pratt 191677 2 [(2,2),(3,1),(15973,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf15973
private theorem leaf1150063 : Nat.Prime 1150063 := by
  apply pratt 1150063 3 [(2,1),(3,1),(191677,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf191677
private theorem leaf554997402541 : Nat.Prime 554997402541 := by
  apply pratt 554997402541 11 [(2,2),(3,2),(5,1),(7,1),(383,1),(1150063,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf7
  · exact leaf383
  · exact leaf1150063
private theorem leaf2203 : Nat.Prime 2203 := by norm_num1
private theorem leaf223063 : Nat.Prime 223063 := by
  apply pratt 223063 3 [(2,1),(3,1),(7,1),(47,1),(113,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf7
  · exact leaf47
  · exact leaf113
private theorem leaf815736929741 : Nat.Prime 815736929741 := by
  apply pratt 815736929741 2 [(2,2),(5,1),(83,1),(2203,1),(223063,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf83
  · exact leaf2203
  · exact leaf223063
private theorem leaf3984206676988098445818382662514274219202911 : Nat.Prime 3984206676988098445818382662514274219202911 := by
  apply pratt 3984206676988098445818382662514274219202911 19 [(2,1),(5,1),(52967,1),(867413,1),(19154441,1),(554997402541,1),(815736929741,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf52967
  · exact leaf867413
  · exact leaf19154441
  · exact leaf554997402541
  · exact leaf815736929741
private theorem leaf9013123998390400062778152652756573181392761535352878422252672521943841 : Nat.Prime 9013123998390400062778152652756573181392761535352878422252672521943841 := by
  apply pratt 9013123998390400062778152652756573181392761535352878422252672521943841 13 [(2,5),(3,2),(5,1),(7,1),(37,1),(809,1),(1163,1),(6446782145553067,1),(3984206676988098445818382662514274219202911,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf7
  · exact leaf37
  · exact leaf809
  · exact leaf1163
  · exact leaf6446782145553067
  · exact leaf3984206676988098445818382662514274219202911
private theorem leaf777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777367 : Nat.Prime 777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777367 := by
  apply pratt 777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777367 3 [(2,1),(3,1),(29,1),(137,1),(91733,1),(152389,1),(5006447287,1),(3278773514674627,1),(17780498946998747,1),(887250276693834107,1),(9013123998390400062778152652756573181392761535352878422252672521943841,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf29
  · exact leaf137
  · exact leaf91733
  · exact leaf152389
  · exact leaf5006447287
  · exact leaf3278773514674627
  · exact leaf17780498946998747
  · exact leaf887250276693834107
  · exact leaf9013123998390400062778152652756573181392761535352878422252672521943841
private theorem leaf64781 : Nat.Prime 64781 := by
  apply pratt 64781 2 [(2,2),(5,1),(41,1),(79,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf41
  · exact leaf79
private theorem leaf777373 : Nat.Prime 777373 := by
  apply pratt 777373 2 [(2,2),(3,1),(64781,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf64781
private theorem leaf11257 : Nat.Prime 11257 := by
  apply pratt 11257 10 [(2,3),(3,1),(7,1),(67,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf7
  · exact leaf67
private theorem leaf8960573 : Nat.Prime 8960573 := by
  apply pratt 8960573 2 [(2,2),(199,1),(11257,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf199
  · exact leaf11257
private theorem leaf555555527 : Nat.Prime 555555527 := by
  apply pratt 555555527 5 [(2,1),(31,1),(8960573,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf31
  · exact leaf8960573
private theorem leaf7777777379 : Nat.Prime 7777777379 := by
  apply pratt 7777777379 6 [(2,1),(7,1),(555555527,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf7
  · exact leaf555555527
private theorem leaf1433 : Nat.Prime 1433 := by norm_num1
private theorem leaf77383 : Nat.Prime 77383 := by
  apply pratt 77383 3 [(2,1),(3,3),(1433,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf1433
private theorem leaf1783 : Nat.Prime 1783 := by norm_num1
private theorem leaf777389 : Nat.Prime 777389 := by
  apply pratt 777389 2 [(2,2),(109,1),(1783,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf109
  · exact leaf1783
private theorem leaf16069 : Nat.Prime 16069 := by
  apply pratt 16069 2 [(2,2),(3,1),(13,1),(103,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf13
  · exact leaf103
private theorem leaf7777397 : Nat.Prime 7777397 := by
  apply pratt 7777397 2 [(2,2),(11,2),(16069,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf11
  · exact leaf16069
private theorem leaf4973 : Nat.Prime 4973 := by norm_num1
private theorem leaf3888887 : Nat.Prime 3888887 := by
  apply pratt 3888887 10 [(2,1),(17,1),(23,1),(4973,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf17
  · exact leaf23
  · exact leaf4973
private theorem leaf777777401 : Nat.Prime 777777401 := by
  apply pratt 777777401 3 [(2,3),(5,2),(3888887,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf3888887
private theorem leaf60761 : Nat.Prime 60761 := by
  apply pratt 60761 6 [(2,3),(5,1),(7,2),(31,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf7
  · exact leaf31
private theorem leaf7777409 : Nat.Prime 7777409 := by
  apply pratt 7777409 3 [(2,7),(60761,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf60761
private theorem leaf77419 : Nat.Prime 77419 := by
  apply pratt 77419 2 [(2,1),(3,2),(11,1),(17,1),(23,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf11
  · exact leaf17
  · exact leaf23
private theorem leaf617 : Nat.Prime 617 := by norm_num1
private theorem leaf777421 : Nat.Prime 777421 := by
  apply pratt 777421 29 [(2,2),(3,2),(5,1),(7,1),(617,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf7
  · exact leaf617
private theorem leaf77431 : Nat.Prime 77431 := by
  apply pratt 77431 3 [(2,1),(3,1),(5,1),(29,1),(89,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf29
  · exact leaf89
private theorem leaf929 : Nat.Prime 929 := by norm_num1
private theorem leaf7433 : Nat.Prime 7433 := by
  apply pratt 7433 3 [(2,3),(929,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf929
private theorem leaf229 : Nat.Prime 229 := by norm_num1
private theorem leaf313 : Nat.Prime 313 := by norm_num1
private theorem leaf653 : Nat.Prime 653 := by norm_num1
private theorem leaf311 : Nat.Prime 311 := by norm_num1
private theorem leaf11783 : Nat.Prime 11783 := by
  apply pratt 11783 5 [(2,1),(43,1),(137,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf43
  · exact leaf137
private theorem leaf23567 : Nat.Prime 23567 := by
  apply pratt 23567 5 [(2,1),(11783,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf11783
private theorem leaf29317349 : Nat.Prime 29317349 := by
  apply pratt 29317349 2 [(2,2),(311,1),(23567,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf311
  · exact leaf23567
private theorem leaf443 : Nat.Prime 443 := by norm_num1
private theorem leaf5843 : Nat.Prime 5843 := by
  apply pratt 5843 2 [(2,1),(23,1),(127,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf23
  · exact leaf127
private theorem leaf10353797 : Nat.Prime 10353797 := by
  apply pratt 10353797 2 [(2,2),(443,1),(5843,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf443
  · exact leaf5843
private theorem leaf24994065959 : Nat.Prime 24994065959 := by
  apply pratt 24994065959 7 [(2,1),(17,1),(71,1),(10353797,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf17
  · exact leaf71
  · exact leaf10353797
private theorem leaf7777777777777777777777777777439 : Nat.Prime 7777777777777777777777777777439 := by
  apply pratt 7777777777777777777777777777439 13 [(2,1),(149,1),(229,1),(313,1),(653,1),(761,1),(29317349,1),(24994065959,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf149
  · exact leaf229
  · exact leaf313
  · exact leaf653
  · exact leaf761
  · exact leaf29317349
  · exact leaf24994065959
private theorem leaf349 : Nat.Prime 349 := by norm_num1
private theorem leaf4127 : Nat.Prime 4127 := by norm_num1
private theorem leaf77777443 : Nat.Prime 77777443 := by
  apply pratt 77777443 5 [(2,1),(3,3),(349,1),(4127,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf349
  · exact leaf4127
private theorem leaf401 : Nat.Prime 401 := by norm_num1
private theorem leaf3166549 : Nat.Prime 3166549 := by
  apply pratt 3166549 14 [(2,2),(3,1),(7,1),(11,1),(23,1),(149,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf7
  · exact leaf11
  · exact leaf23
  · exact leaf149
private theorem leaf56997883 : Nat.Prime 56997883 := by
  apply pratt 56997883 2 [(2,1),(3,2),(3166549,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf3166549
private theorem leaf33058772141 : Nat.Prime 33058772141 := by
  apply pratt 33058772141 2 [(2,2),(5,1),(29,1),(56997883,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf29
  · exact leaf56997883
private theorem leaf198352632847 : Nat.Prime 198352632847 := by
  apply pratt 198352632847 5 [(2,1),(3,1),(33058772141,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf33058772141
private theorem leaf56728852994243 : Nat.Prime 56728852994243 := by
  apply pratt 56728852994243 2 [(2,1),(11,1),(13,1),(198352632847,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf11
  · exact leaf13
  · exact leaf198352632847
private theorem leaf272979240608297317 : Nat.Prime 272979240608297317 := by
  apply pratt 272979240608297317 5 [(2,2),(3,1),(401,1),(56728852994243,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf401
  · exact leaf56728852994243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row66 : Nat.Prime 29143849695468485100146457224023 :=
  equalCoordinates 0 11939931569643025246501201505660 leaf272979240608297317 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row65 : Nat.Prime 20506457817372794694866707855582296817 :=
  equalCoordinates 0 9718949077695138824122820064698929365 p87row66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row64 : Nat.Prime 63023422271023009316328339116261152471010202961231 :=
  equalCoordinates 0 39352063377303313490520406506596263862945159113829 p87row65 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row63 : Nat.Prime 88134695789878166168065893550349973065278063803263652324973 :=
  equalCoordinates 0 18943070720785411690217328062668504868248441221975885915431 p87row64 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row62 : Nat.Prime 482335841461877684998696705633289574765492346872394088515681958522761 :=
  equalCoordinates 210647317026117267670037790080270603966900600188932006423174001016153 399425245825852311162727338080357215348736315307033805748871830845284 p87row63 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row61 : Nat.Prime 58236459690104138529957382318221192526673665363044916988646032500419759430721 :=
  equalCoordinates 6563070251889885452170173179000373197472713179726126861528609632146801221767 28363437649018762745901704057577302397020505585185972330405183121020484031647 p87row62 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row60 : Nat.Prime 2768615941718308946388005346344266194165791521322483200048594793980949237847357032548781693 :=
  equalCoordinates 2205717797282925925993052299756663754703176055275144557338504494287284337431035218920716807 126310013596146265590772169016546789952668702918065083301494702920115596088759004595183560 p87row61 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row59 : Nat.Prime 33743891097662749438577009161243916374492667061653237541903307890567303210412882334827114042277 :=
  equalCoordinates 32581742299488712934587087745159666293138186180608918549881829028461260888491179939552930946864 25829484363323970205341591110580965052489956510618225051862827580187108114620559950838572251819 p87row60 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row58 : Nat.Prime 1077982345005934193564781134665098152499542741951515460585315087898668161945474300051620565039587341 :=
  equalCoordinates 859650778399420063546858207225830514469829268225812797761889531588404637655825799299517602846752419 521605785362791790401702337436946390640250302176479165391041218395940292395725398286974793508095212 p87row59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row57 : Nat.Prime 284053737820788689675287652889926688674392010217934094586731708775411091869722653347680725726585605816427 :=
  equalCoordinates 166137151817031842889225660408503007927668400438223778513113515945058021099752142236231338820101084550114 204074961892448914762394035435427171652992815507818794677424631459439640458609787630368372653196381002842 p87row58 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row56 : Nat.Prime 26895344111823556293214936126229818590446133095474871819173209751775582928116074718444518280337839079639891537 :=
  equalCoordinates 0 13754099581231325793235493967752415713437727140004689070428675153427155041991457211033618819016542785983376171 p87row57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row55 : Nat.Prime 110270910858476580802181238117542256220829145691446974458662990789660466570916911637257931725930005179119920325001 :=
  equalCoordinates 77397692757049414589334277785960205823332940897121294926528776776565494681162061511233501420174406309434854424837 25659155342566337166601784754070218203140221982228880467378972277058960067797877353825437430788115783153322837663 p87row56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row54 : Nat.Prime 1543792752018672131230537333645591587091608039680257642422348451636365302396900751755455378009708663224237145984651 :=
  equalCoordinates 698330339412240864771299133252514004750122656950649633103109211717252756340069245751902995166590097902469687590366 369670127113987298312779777283667965192763210132132147532629851737135998310685033625513153575210743528657364575650 p87row55 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row53 : Nat.Prime 518714364678273836093460544104918773262780301332566567853863550015038006141637187045025495006555906642758110609848341 :=
  equalCoordinates 0 79202500312728104502447238472959621388726900141181759647676695989515059285731733379848351727825103077294320171741738 p87row54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row52 : Nat.Prime 23281975544219642859218883061605174219126631045010917831552803839457603766220815850381730796417250612997892022018069799769 :=
  equalCoordinates 0 21384176716886517091364853152366082266969459582107571914737334195530373695799362288121550847740214612515116340640692393635 p87row53 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row51 : Nat.Prime 1516215375341760021563770540503975365846402720175291012862044796078646030080348954044828904695240548809651314379594938404100139 :=
  equalCoordinates 1139842058749154567302705654788431229352643809089306895763764429176236947614399422589793663769698301755794878407143350087419715 1325667894656018099691232276257903937979538182744592945938232695508693678234429590023652608897195335192187598242464104299030210 p87row52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row50 : Nat.Prime 744094518196662503999580576122328722901577190969492201595341916078489982213100520411397639367520771744739524264329728089746848547728927248539 :=
  equalCoordinates 221408707155696891521707524344818713350196535189567989009499582481788676199934724835092635790230448635984253589759036444282497901748081193031 454913525213864244032172380068503370749124675506924510652262218101000987316754767344587888996522367579945936438087591592330063036342104927231 p87row51 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row49 : Nat.Prime 278146703783970490878365649002397370640087586029283141868605354907604923524005587601279249588685029704680962465504785928473336221156121463154376567027 :=
  equalCoordinates 256166031520020506385286032048182033181311464224756501836979554568328570697427839299495295581844510443356383581891556826128699007540292940537592950245 167153807552570841739649554548029774097068281416876220529275497591766374132247345360427596753276431964846309873878707840525490054729158469605515086487 p87row50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row48 : Nat.Prime 4147445500122783989487310192274747193614345995282640928402774447027297014666534654133311975019615882749274975805027323598695734354876005187461835725214389 :=
  equalCoordinates 0 2356947746027150735255062029451380816637300761236195358869817070934561987771237179870133223335489249104391620080265178513068162072915292908089217170562092 p87row49 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row47 : Nat.Prime 21875153827591607945064205284207773806089310858446912268257884654618470500652701081235798326282971908511601709115237116741802054621325577137472966804943719613333 :=
  equalCoordinates 20336036266051446928826857036175812419036348704301731581357650620341109588688484149362522580469971119746003088628097850623149764515511598193773022992681335738277 7091775601205821501379950635978356856138313502562253511747543578223590684727294498488035768568496578446401022912217813608613248682454763268607530145783847976466 p87row48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row46 : Nat.Prime 9775073182739327498203904572900261515557388089174568898088558380336936370500957272893094173930757786198202422545252719198540745635663141243983593056548683298025385089591 :=
  equalCoordinates 4106741342687641109756318580690711307697692399226826281100818003463409386919333401865549903273899856461654202996825459109711520834112196017119138000245551656576336740698 4325287637115190922989774672876731910097621936537280327761854151730388488207328173094034819365704955318620347904712267103247771296709968896068638868508220021831551359426 p87row47 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row45 : Nat.Prime 19550146365478654996407809145800523031114776178349137796177116760673872741001914545778037397990176577100499274848641787620974899906739811050545622576144641040433233509131 :=
  equalCoordinates 15170948630443129752009201388587031034597034122994753783296612432980920982174918376411535279577545446479062791551884319551319578714469102258593536224633821987688382171832 1152986887324278419203647998345601138362034454998923495236067033391720946516210564345888156164088070388054798478773101549713227557058190538581550790175387664988701964277 p87row46 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row44 : Nat.Prime 39100292730957309992815618291601046062229552356698275592354233521347745482003829091565412271723940902006975374376936851252614765954060015493055227394643700302611146560579 :=
  equalCoordinates 34262433277807069221077496159279991323947185966278087956082505811193095793143170323953342495149652263789092708340930501837692383213925622503431924002800639948832894920937 14008527849493769460664512890969221108320614315016333513140194945338491762591629510782327779989308955206305148981259355297682490296930650012213709630667451334849551229650 p87row45 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row43 : Nat.Prime 74633075240644524791462480560701541541423122660249459302976166861680306210393319486440137435890781979159647892864586073816305216480989636603829466770724254810807187769406526755184517 :=
  equalCoordinates 0 60888182547873014717479317089255616804420781868431433625381467864252976168411084138645508282007896637614188854271743572211302558591437892410852778607720187139285041427149460141807340 p87row44 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row42 : Nat.Prime 3024729273352841300748391412164112075590796315174590086631018090570179450094820452146445890005157508924856172133746770335811265643304528397990750169401234867838510883621657714099211944873 :=
  equalCoordinates 1716523655711331608147471235879787621274962510564756999669332924267375548590878657774250232270962165922726124953896196481088760374452258380230938338611130197902722700309191085521771951203 368769498927082053675968133177393897546748807620067432009117484114692588831200662115419056369124596360041826076647220385156041556449173782027776025388580198979983122904769201425516116519 p87row43 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row41 : Nat.Prime 4810009182905342116006512978582911617742600842687458044283070636131235326565386137975938354771123383361795400858826034195864188131336307238727038370305216054865833412584426770018832940403792119 :=
  equalCoordinates 1291533417486986593806330997976729784092264936110712759219816880728381205584632692995310630298055573196369569990198964129573624712888088469744940311139351854959454728041769435226072017468106818 1367989217255171061441803085690261950101172565884761451229035969653422054511538376893020025719367843247649565403055609762711410871448607227433019561972472814822070732411762387817870898331070291 p87row42 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row40 : Nat.Prime 3405486501496982218132611188836701425361761396622720295352414010380914611208293385686964355177955397016306353083774446929310249246407678490424376476722064959848046778886363943251730688782604586759 :=
  equalCoordinates 3220341561564651480274793663991575839364527886535361881721430650248918349057908885541610157563098706426466407577621010998533228696257028492369539369696519999456496090411128237764518591150903541567 489938180083958460458399585351661060143466717727707070350308605068748929099020583115318213606303797465670734390028923975668241600050835511513072888876558371283167896312965554018372598601080260302 p87row41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row39 : Nat.Prime 30531409055574483002175168915337820654179895793064075004420423119694626237827773980009097064373879020540270906423429668394538902565026906315176231642548860059290777265240353785154877211980106529439238871 :=
  equalCoordinates 0 23457813186952682059634405783219552148723809405429156265727817606917609381416760907854074035280483574952049779510746257969386879847821232373427936439834435959396113513506953372648836858608346737661381384 p87row40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row38 : Nat.Prime 8509427245130370335502593626969646451205409301882676803734793766682691736436842869149401508242591253020548381096732772983421172147999895585482101798924904343066175294741018198984220158716942330496156498811161693 :=
  equalCoordinates 4648231268616396871702659267340716258936665889972798038825301515494984633272704394624580824076491335172863641362726338253908638421303045885653687982410217154854633288121102610179406464593011658591959188577339242 2137400819663964866277736417651740050948687863358888823045871296817441650634459110092821508284063223535158141156393802307399833962935291090850476242030359682420019181660315538441460668443086793125197820216676914 p87row39 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row37 : Nat.Prime 4747971649494832375009526720268636925589909843886853708971923675782227264480950619207760619447190210533996224356041784394622510633293388133194668725159189265778201819791346531279398677804073379370518727959426132665257065209 :=
  equalCoordinates 4536901766183807868158589819871803361605557643404524445968408043979618329798733299804085504906964222082723911108974063461365822144979309832335853450465787384126590017218266134187601331383345968874973075536780442275190434421 2576388453833229693493501486257045400801837827782141339483146947465892361615117872554815504168816690823936312244347038530887981947915671663941914837408519065143823787647260030327961046898851741335447876836219403903521462170 p87row38 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row36 : Nat.Prime 12694499864161549486426971287127205951568123072485276382359545230381316005770254280155974919876130155818008617181572607008126912979093206795566881530155625264765559945175030717861222729267822129615230331871984389612637104224140539 :=
  equalCoordinates 10929834409095258930719064652194913734124353499176209041645460291722749658718855069646697539044545310053496035920525955845286081829859642970929320149554887514157878530614674447275890611657269262763739459112513052280347987997653129 9333311710325686041111777969684939615587220694461994203812077380188991533524712386069831438201062321873408555437527969353784427627659972645738108154830149785298463747133930538435505225427724636872364366802397722078479727359430035 p87row37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row35 : Nat.Prime 53012231432738630655319032095043212053748481950698514172733460882072375640096581873931351265402719530696003985350246775874660131332128220870828526717941664904539747706294516224735368177669758705096721870376706535143807712888112803249 :=
  equalCoordinates 28375897271314618225750730229502499935896742567595779296586598783692063677519715832711715338653994244377775204907156611116719565985292793423275289854212054572161076688781076426318661998269144979301894440835626033864984950477011562482 935111912215812764566740570677993121725487770375047479367509299680356559546435331670161301676842389199171387491743862340430075259084824242463109868186565012396881539449650865335318198032381901147048974610913811952766850189208971398 p87row36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row34 : Nat.Prime 2491211213431087053793699019906858970091489937096648374311247709915750638587648285523118340404247155286731612724122095776323389656420800598774903385081847528468919618191247502620251199110297596856539362498700493092165295074623483168438034151 :=
  equalCoordinates 1602699474023013172855191874315367260898736876636457939924107324694533121814161229045695556166249545117858471977236981354755073077099462196670699410412474132345038559140103392853263935428352148469757447521905751536266677183073505512375020920 1546066953269437578915010045711690088909321031951626416659776347498054757784814084850237606183659295041868205274490973402889658130231861406614731322054783189112934488727702222210014218406882033442517137346960036882310785551627360145062234914 p87row35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row33 : Nat.Prime 9964844853724348215174796079627435880365959748386593497244990839663002554350593142092473361616988621146926450896488383110309672178546922926012723869161761646708104257495360324437514319019958556845632309475985456940093224446078311781284707087 :=
  equalCoordinates 1113193260309943035871064098806224498461202696343083258322066237579426833503017489454579084254244060537048552060746324845016205066502038840101857811336672644084488705975938747840232287869561399412004127903542129847581767133185457841483003980 9684797564448930032077545254979422270552562497276173284554282712992555359891309365352497863117410040527448964789945335798038224351894072476405468589124825346468547125663163345548073866208675286859929004251926918597986248825785769782484738110 p87row34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row32 : Nat.Prime 119346645372348481812582148735494433105061914105826581942415505572539416385039111467251828342808967102252752492841848115141169995479714937950973712151716564331088457717579425017446318960350541529904582643111283179117080423746271369344356061446021362897 :=
  equalCoordinates 34444340367529727097850488236742970367984485864631781330011654965777758656257279190886635227027050910937302358056755670919715313494635298266849503614046841871258850988640135232982040334768579274078880996500658995801732116496318434405953644187446117020 112212391578656172517358865048275820346844358783105742247044190587575991449202864371870740262649895622663641266214970756920793973359800215241298987918735393381741095863854277516949615781889100846823095009950246010856294229815793165596916088671830300158 p87row33 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row31 : Nat.Prime 17635511439506871476729351426811960978063198413161700394916345038209844168603395436589128636207509609406857785721933901711832078519401764432562091224677916774028488522747833902627385262090177219706292025573654181772137780732112819711562828376048876640226446857219 :=
  equalCoordinates 0 466430055862386501973854158735340165890402700361271182791334470726070140492484126702215843092435082117382250733458407836440785530600920843014062744853799736775311703071333093486219509375069768695563062750851534050970528775989574177634301495795176195492243526503 p87row32 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row30 : Nat.Prime 249629324127350363230871738015814869935450240735224468800810850373637440258424248546865935071740946750423757035702259511754452972204164495064480937092630589993333055289967614503418791753401564947540872477077807956226280292127176848193907809833525483762416099355431357583 :=
  equalCoordinates 0 61929142401395336810304121533701961986081100383000281000671606274226992904697252358386582001440550993288965908053338672996266708310899012878582572390132271835220323717906206620719900670473845993827606824043771754308288373146802692547160519290559762962784897846296079283 p87row31 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row29 : Nat.Prime 50425123473724773372636091079194603726960948628515342697763791775474762932201698206466918884491671243585598921211856421374399500385241214408112858294035303127109795600055713459388713902863705512798738581976951798092408742212258081838160031906255981095931508510870708426551 :=
  equalCoordinates 4316610009650963950156707062282410982388701457274279693206159491680947879168078038215237250704977286894169469208302063747680195787506547147082072067700017549121665598890005009620519348419068298265020024956614192678173983941367122997931443177823629625650889778372276560660 24741990629142942560965779111520329820594294959013799049645884204769077838973954990523801409029962077652933228074548266244661598799933829857459192467558674310196367687266232780608082000319251669343179412902092302131269804834539204777532142407342733260481755209655526915446 p87row30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row28 : Nat.Prime 13461897551249561539597008425825983405285715285095555292181033102276462517111403168265680621788051898662755136081266407540196000970519772469331613532357222312063914870723276424036165178352344380295070745761907289701269466302338338097609237615974017766619114554582581009720833938785974517 :=
  equalCoordinates 3429014988552739443907946682564541046664502853938748528396079374621339196081293210826334991759239312144923084291540574535402563931895007886904205578511655381851628654884332458877388701039445702820284296662027455315474099000241593748170547984309623813290399112421749177247846628461981409 10647651781845750842587100660914276599871022542783553353145957606748658850170568767779116905690647208764711249442148167733993470358191618546348095483544829851440489146677151070668265471881617015362881981358667390630134557903842420199784455659557539514752218321343952897547633299682826814 p87row29 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row27 : Nat.Prime 215390360819992984633552134813215734484571444561528884674896529636423400273782450692250889948608830378604082177300262520643136015528316359509306560426862627166196534001290810055800204572801495370739142072599504258948611362179128472552070798497594525672658513545741588535575621251058017589 :=
  equalCoordinates 36363187573750952401701512388870534851544392783765273126866901078041334969835231107514208226974638618093853223297311440921359554064836140372609712278903341109500785095410511912654301491643714220346922698240863496467004343393758464797994245568259270000058458680652123984455680608200157285 172421567651434122546168152293350728123631071124037340005092861803852566045284300424077862170154215276184177917738970966185974157156820127790408281952137306679981844314665279072943784247916046230926120103716883599936941570553181567717383694931600433871545131009512470659758224899402510910 p87row28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row26 : Nat.Prime 7463491392773576910537215023412738415624885125501537382869839648431707242886835698937185587609244581449010051525631396602805306074071690173356981656644596535411567101480700211304922624740856376000747304827731058593384378010158923335014528616053845033291504420422541004850394577869967211801671 :=
  equalCoordinates 6046398188346425995499492848105016229956589313351079451058971804255816192750658628164527753921085896595685232724667368050969207349098071722390542038222464925090034442791412720172936713821583407819336113731176298631263505355686746830754180396796198235154873510330811977177411139013519341482025 2594088808523244025122461397671475126696994473284012834316422170051402461493189262692877948537469453074259543241908249771485768939503298040836911125864400310786831507036552297482037482381467342537173033853072070531452785763658443406470635196932684095584219342816277019720052858299137319209308 p87row27 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row25 : Nat.Prime 122214671556667321910046896008383591555857493930087674644493624243069206102271934570096413997101380021227539593732214119370936886962923926588720574644453605114837027225879177835750885224794675808116489960551451334004072331569559557191723209990153223937639432211312221929721641433164214102013254619 :=
  equalCoordinates 58996281990410715421393191747890431505424579412842756583001176578562649142038640811959757147298374934000434133188032135025326145346071165890946581192413190386992545712207407208681168228288486275355410470552764478949405662002963444954273472490869537133711507418253565739389574927878004078988414428 33954532257529373114929377683746851257256102541054292412263611585892429257366899261779972373830274518248760064705627706883583839431598272207552763926629448440644534071207595220612539453434779137218836499893967378651208282751813547810118269502861265559226564165933713774715249945384229664805974260 p87row26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row24 : Nat.Prime 9899388396090053074713798576679070916024457008337101646203983563688605694284026700177809533765211781719430707092309343669045887843996838053686366546395752543362006090104297216819571697943889419466639226503054208831086819060580816181699438526153612739505105828654085388733620062664577224312221986781 :=
  equalCoordinates 680934967585333222273446062490296020169778678850047773506384149119476941387960833193744757656174203528251329324722233431378475996088313807520177300643190210382155411175305292489996576639417752175728792785802163322273025272914266022797953978601294609158787303748084405151110402638199013192702492928 9124068411565983367970930425225044776635428258536746554106583860184225499226765052672443922472388336300543572428981115234489903233733108024237958239688795047108821847984460305630001450426893549741005851839141742230195235382655902694294322098391176090116323148113066196867748907516808181320677014174 p87row25 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row23 : Nat.Prime 43170777423482501316385438758162901027520519888335716772419846938002079756910703374247219197511535380336478219817034801510900340776829386897575774935971016965444116533888064894793845395332906462321779090627925343194110790232156707137404955142230930976322154904353551142664980043210287421041690975563006051 :=
  equalCoordinates 33462205694506774379129412779458519897361712488431068227836034203966994008461307768487325343000542427998387115176013432180881074758069001123951449121293957238511049100503899208346697063443132173971517811222763415847652365562222300342682440004944779766753939372902160078369220081079614695530795926074907198 39049077350333641898468990669304130491792303749785141243664325282956247603109112803252161013425981837118287606560233693505579484520087710379353287286668638717334823772359233798522320209615586991842411168662669296042464974561880984290833004161685061310879469645229325392184896400810721269372336655410607548 p87row24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row22 : Nat.Prime 1077499433712699750355664165964987846745884655892971154922826959725593908652734245517836343950690411557818159888413371610910561605448884667576593766626900576355075790052214513619296851166897310217073616322997085710854000939326285493739298841209756487930632716664312780206792797076535317281210179727600562148979 :=
  equalCoordinates 457820592961718075887622555079958273549379938210857032570038825833757672552456407056753999824610952406234398732971265044795874947746825331363933751751900616645193975867428386849809683345822335015278845560928052139394501520643558410582398401666267615838841488175641627942194548989986229240971578150954315026763 149021593580468249968607107164059169479497635498972845157179352036167540310445937197604731191953075167551881842221669677739903724564497358895513260598271634853506908526565167799963031447841331622322877695790156325459667607323048470830610017900637506935286165726265971624791957858401589627505275850562066997316 p87row23 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row21 : Nat.Prime 179880987962299234423625642858692966099298222108740283516281501137469823892213413149484152768160109376696837066251393496840241886098453153059239293181994662891636717537681875006407930390319393091211846778950244246834156736834139711998651495207020232590018959635116545944329659698432467389929496274980032126558016271 :=
  equalCoordinates 63847370548435462126891908252192781780141705585995395623305753365470840889808527894435910785270393695585471692832449685464754954432469375513802217807745378467269038937894033393122552333216058427295544406228950043425585699603258520539063160118281085805348266559902504989002261092254583387651423933582011096455301974 12338883995663845417308559902724892601608552904371602300241796297307813027344841614827849082885722851658319212210843876653197066086070059281678121957124499155129052070131429902860490877599307557634593806181661338823528265432428668387384139191070878632953619225356339705314911641412026075089990830815970817995223981 p87row22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row20 : Nat.Prime 31603863516162024456649194017890629292389764807823774640038212775141695063542247363740338757380463438180122706898926267896756036298802571935817092037054133794438463395476289892263315133138140556305225109583189439529890053744899729555254670004279462585241972714108672099908549300780396983321884268706977169354650341773996047 :=
  equalCoordinates 15670148416944726847325658621208323765323665007977695597669473400611412259310128019443755988795150002694841536729388399143344927472734558265702797630459537165698997948772779843669173285292219180278766594993014139977516702369698124875277601582332634677705598759596132102213470174197604672636158321546601614215096223185994861 3553090640762628971149483856559270142296715069924914803580872934024709312387923133105991455721190170810060224092870139184227901331734256520401215641723024534638317220026252825496158876385913887500653157168122941318294187708071289266310090953984684269045314043003305820992767103641719977041458997723245237981419838380684401 p87row21 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row19 : Nat.Prime 546062804807659212242691341354184661977938447105850763494352093932646157751325570990767064610617274729860152253483304074471522040319633211622656867100986514971938589472310878849660808475057324315780893342467768918471191462818882123651538303649180952143521932078278753833393646542096910516515046657690954235491430789323876036696269 :=
  equalCoordinates 0 179804202987501503285096375591474602594501391007310089852720070482034261622401843596783755482526179023358701708780786243164694779465516433106373344215785929884302100648383707475410488539269896137546612346267305181113471707572245307060248049482062081703858319914211974040177447985718633850988319706236227083399231006513491049380678 p87row20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row18 : Nat.Prime 12790429077009801728360559288539067337509252246560342433328209096184370953009298849316736954374488425997514346233339431336346460750406768715837491798106407140187717581079192489439016342232479794870572329296780904370907418143643083911146119906666950837343215730236258559693049119594505916893402217016501913212769513388560684388486613593 :=
  equalCoordinates 6111550647966191511310769070807235712269826109515230484085152293256849432431461349208974046474371404002618383963573783789990790666862572350876494803383035667649314977632994506583113109659205375124342883635905715026358897572257795487416921828903693508222735497871978972379751224071057839039196259037805503411850350153398010452764575118 1302190408141387401155219188456968558849310737627841059408334314294954450741237170214174651460193592775403159878232864381782883099708771160621867653754564281803608496503463854881008186040214658892438537298115125634646543192703479562191022076458346142267514088653057886577674898899112892478030516079799648166010139251498965171170381315 p87row19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row17 : Nat.Prime 2758366355633372114774781964327091331067252936126952785623162577125852480311285057675346186054399029471229206628954576045215406776202454225196217508994250413599335328097246059958407036956773601613388809846305737139499195720647863481133747313803792323378146129389132138108497864573534477378920437615157371263780006020901189822144345522953629970807 :=
  equalCoordinates 292775045404445000397914338416385600031738938831712509767149218858938455880463911140325149673060861956541629353814179330571654566787114311752460775226115018989967681652701369786529964546218829608689266726321664286471271007815310924352831213918446883072554577055682271043168962270585328445665528545380682583836887138586205038802175848688889186572 339809676042413914269819068951324179946330851393346410407608382130512475912472134664906100557957716288801668464262981310092517015640494592851879148838337593963554277614535417618175717371647588258443993944720644373957876453717424840781919351636891317658719249164488983258516504432966590561915523059313308108471893432015562989685454099939511013193 p87row18 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row16 : Nat.Prime 10978256719925486516221910596292358591277700676991230182488402709522235983851709860272012690303717321310050173945139778341316640738184124779467567742534481732369150615797117860043944328537723575175904258684480538475939928357314650342244769868734244798060600558909781470204432153543486576804975925887232270804134616106025340493263645531403154376003276263 :=
  equalCoordinates 1770827381611486199698615359817257807405043559867417716250835186420852393183366881395786537715411041180309150899136580574537644903844016125448099425347763636701764543122734453305868012360475747438060295286263182407842746995542784855554187970540734971491529604656581197203507123562070091642937565273142778143805925760385049675015797024153042110640984254 1613224070538819136428320632068268979655032474570444327331617342765352648588644753820117419349395029580661260675587528457132327397265662220863353833582907393600041539661053250842139130059811628038818812700567842307608832791460837170961479728868654261977491309146079029983130136034609653972921633296799219124607620788435094267412424839494828743925417222 p87row17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row15 : Nat.Prime 7370857335265259544355993814012628448627033376702601004365874716137306990654363157043186761652579133611201894834578601282629426461367078658772873722969575065334796064116576552894992626430643024857953627888204121517153512809881688829478818464985393226413654749162271881250288778532817664488609686491512241200454697357928445818166159451404199928029920645300180238737 :=
  equalCoordinates 3227640857275380292697452207226813083520900967449172051668838833057207000052526672652901668400555793529365413138274287751367444049920683198709134717872978346819525361741461698816453347698749550983648200838167395169173531358524944211300343986236077888423179497182484406552170368381143672318211305451042512357496788715651894808983781800069865384285371577500068342153 4333694077083284124316492358813210949086462088688055854798612202414827045204644722536258996675151362367802453494328763408971288365738755792532134363870927575171499642037503481819016032286701167026972069336379334232240042056442713237657721405532089915694659336877578872637880733046348327718132527540255001005976738609565261427421613496311402586663032318193413580554 p87row16 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row14 : Nat.Prime 29483429341061038177423975256050513794508133506810404017463498864549227962617452628172747046610316534444807579338314405130517705845468314635091494891878300261339184256466306211579970234257207179267726528853047451401549005513689972880211229911477524225524077883367779344588740957800045699018053174844745622397600246838749969051149825559487645400620020969028768118929 :=
  equalCoordinates 19242633447574116244759611721656946696087193870199343561461969438412551963537701038368414258731619907754641384202688876255260160368625817776841334664455942544466822978168795105570081917334811142838739046124649185978989087769411624491511565845217299568339995439766051739048423310929075666641097254045085761693490675568284974737621515180994700588497440085323586058168 11739066943239936272954407103281869448822305756286253793540561853697155257301204914813929019296838485636290323382905929782387082896808605394966945082137722142965025593090824097068733361280514520563520995937150434166624018963535877586953590550404130116011853839614768432072308321041152031229288611993202843931317005205553308770005000295213247254445745959196302383850 p87row15 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row13 : Nat.Prime 5766716779123507638502769264094578835588565591172291126019685037507148769424856570019417280409219336659289639537963088758891951974044022738697371569861322994029399368540432419543657529426372200191545763227670908908933505468861715421143912945732063152440692011203451638680759703136435399343929581170435796847320501057350513357326202505617938062337794907828285285563149477633 :=
  equalCoordinates 1351726187193983001204997957636214718757126633109642445592703975609800335180176706858857677973572304238420215655171390634563287669489102356762574058247740061388824488154137045274844914911307164183562474942145998691744369168279279407467753833254963080883040821385085321410121152166656518684602995306290100797115635537174935376863773948810600195014145419541605307441833933624 2911844692011215405784780671236009244062605355367015488369023927691742699983750706577365412534253559601566416474865551166020040148668313667072326847726943630455765536793052732081679190965768783117665818892203916456333319806649523855705236700076307017114240997546176291223992542898622795514140543713302554124061622552077853124905551717292074527442292039891427445639660334272 p87row14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row12 : Nat.Prime 2439321197569243731086671398712006847453963245065879146306326770865523929466714329118213509613099779406879517524558386545011295685020621618468988174051339626474435932892602913466967134947316873992399224305228624329219576860969478636979711816735899102986994166472194717723717317437457043386736419436648335301532551687943397129201251010081118901616119296736326707762862783789261 :=
  equalCoordinates 1812343384773387011296619793235775995242942107488024363251070027787657149265221772147748912935541819519096872731479794068291312238586410935743073281314664844162826308271524240886220454868285061774539825320377273543404242525376652990754098943131245617191039158864878495114989951031387925548243791150635215874439343066373431185064467374000195210045285842533640187864735847978128 740281291433298171931010982956708841040128609193844206545164329245114887545015162531783491020336238998935584202165356176513579526963266761351985122603730318338321211366857528761732174360859705613052370425637724228179001034225417920808105193604211696800701393786981599350380106928896483643143345217724721338087773282231512723552744709420903901202888602124395932553354666996604 p87row13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row11 : Nat.Prime 786374097643367013951894268489094302242151065259354483793227732380018041066491985142304329680039870251480288614389613987819453186857190626725564363969852668446013780595709905516437083206576572967477432093387205173902846642279784595912574548134491474207448390593265154116335964644960362101042294051110608399387560429815792571719962146252617723336030710037200364815284187659331791507741 :=
  equalCoordinates 575575430104399319849765461512431385120276451185544979771231584208442232112610341237868998762848982976186114322856622140060847248547973670960564720729064075690394093376541123700260855570208523945467003039116381175113226844045735466527997387356974242989948847473972637700627593763416232112927078716709549729030967962547902912838307014830295113372566214473126621221764700321876019507898 686493358357627288957979899320764184306168612473969284409426467907492929773386882586627828129521445239957443794389507410435603968104381769016573790350326875520444130573136684433602809163116957769837620297209538586588587737109557934850557970778433059445213058587134472688869119592639267411659039027735119833077042763576499586961968865584318383405161544332088416962192869810395741620743 p87row12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row10 : Nat.Prime 58775834116334743604104001087175340596718316570686071251373747199899824861328098374379737662764761105583676643212419629212381070419898290567698792966870207571338818744781452173120008555736559932902590040870578496209229379354408209574283204883571730524936134460490481856293578913130475749419929199639271241876549416456649371285652024955849115219887612100924117307560960840982186625295401798275693806708226679 :=
  equalCoordinates 53251546241412468101001212955501304190121106759298474168064200727548994982271181262580365973474781489581062873596583905884509821111432806009334636009604611124273083922179964645665695301648248618138662162295793238077488118706917107904138249048908652618390610060855088445122016357166025460539192159608107090651206162901950921391988873116620551662764676489997087101248856341750831295613363883559361904054785780 19888177866627977506757156377065302026090675169755848365190462636812910036215191300476725867571971532636506208742900387865753796765417223573665212128029303364966380834323421442517061547336114679257078874125906803986743784554367109879532512479604198889470136442371574716469027420492416591290775313953623314951845846952075574285093230531215086471343558397899930479824022815882495489618677379350001635363536547 p87row11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row9 : Nat.Prime 528982507047012692436936009784578065370464849136174641262363724799098423751952885369417638964882849950253089788911776662911429633779084615109289136701831868142049368703033069558080077001629039396123310366874968178496255419034123025002546099251040482671380632284880257555237140026484523685309263109330165747726153141937028649184881905758344068728436544182690985911167659329326146190230076931724814268311154007 :=
  equalCoordinates 328855824135402524932532474932437620003726239690586005178797224747934323266171435966986762270776504547850029106420410516845024456075369045539633966569080681295523979415093912588564466504395019948086627262437298474748555790165087745134026313667566724783509683954288508448284044605495101369348355637843915714686419499308687441814090475623514377826465340820998555757647874166690873791569220710673471882813208012 91715508803006460642073654039030452478595294616342706760811730322518438870897159587040499356790797487968830701509405362682922740222422404178019816901302209641807454899524637607291240418066745901390190811885466536289688869374317771159145508633216919499932550335620644114216198628610907371475930300287405048502421839262119741845458229958235851923325864883250160531335768660615314016070701138755711158755473424 p87row10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row8 : Nat.Prime 229026150321046427266726067052291780870534979222601627982387948834118457153950513438001583295679819183061776742648087176867480928522457358619257387469878318303309126476190385663588117818317302380787963963201547505550161681175115451647409097306589542289277230778833986052498896794534471715408757500423244819910445806094369455722501181906895359921823994708213813215895702987579035016321362786397542969557832049793537 :=
  equalCoordinates 70766620361993209498908962390944743454568714156677261497625828982757119333726049659254396003938523732654963916905576093225240538128494491780321473948859694754801445624033754231135120415405113514403200558222043010392146718415635197386066112786536160799914065897515233745847648054029728003127571980325041278705920063453131000329373010568964145794173303311776147130522242998185712439129927845193405593083293525669846 124678674588486311197452557106988264718597767902692212470663383910857587944987083663687161398812420551603368904451643687858737907908839087786137450693188699655219494555078861763799134102568649791610320153183154556454243980440777454329325242972646358138788966040997786794474169777530124371385107405461564207063019992991831660146494535292494915606129463339847169112977003988617982813141170690269514088747066089629609 p87row9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row7 : Nat.Prime 55653354528014281825814434293706902751539999951092195599720271566690785088409974765434384740850196061484011748463485183978797865630957138144479545155180431347704117733714263716251912629851104478531475243057961534353517597912740085826248529009995984571150327107135052129887062491092304403074728952505619998017239263672573767537676778642772629218669790919466930066881858035758126042292742906652100889014754197076813387 :=
  equalCoordinates 28319114603382374681331815892536985170072462286368916766772304509550876985284000608170315180775037004753368050936959673348856995667724240282274373514988645622528732611508489383973805180623616355513076390876847397936177366280974016737702982160289466074946772338896207079090558406682595419243408444456094600000168467299926840462272515702734458467502041281129063428476058679489341629789665881672134812063421837982213740 6238012345418622778718910594397145046421399860200710023356073600659613453554367730689283764760912855038398493957406930142594414553800840190377792071012049362666345912138695988794516616519618234298175562226633530817599288991004706315200183304053608870325292456795677386636788293688049481880043086117153992784828623787962538396587915506597196331659771096344162841424986277766178325291101160033969239278574317736920669 p87row8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row6 : Nat.Prime 7029241290306315851727666309032356645130508153822748673027069179959312919806533452773424530308343163349676619877932032677258085620652410376200344471279909200940420886239046364417481572800713900056439449099192774369466203028560988020801265131364402607660499220351745160983846853884805399796959451482976807301261621636169702145239778998637044433917689619480420611694925950856615058041417984672199268026859798403877074957457 :=
  equalCoordinates 940567802861084468058045965764129815551326396548551238076125699664526253625768454411815277990177106595906226704871354064669681000778887564289135515025073245435730019099329446753490195774220831904978398636807960948827589685010135049252899976150533967967976680746294695711597946230026213464369606663380750557095753407403135152131432454153347420612350022525266782691776253024243734227646442682237380477539570004944931437665 6244718479375973449898498893938768605962355541797079672900062094333028579752663966498409261467984788383965792913521288302665127534195659891251545607702911413494981900667134895852905512097871004380004403232425025857415368217573422240041809985995575494637969824150395445305073401389517658276143050425941912118549878886510849341428135903756661168387336394475675823421103921789655019557801565889628866894814109785241049212351 p87row7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row5 : Nat.Prime 9714411463203328507087634839082716883570362268583038666123409606703770455172629231732872700886130251749253088671302069159970674327741631139908876059308834515699661664782362075624959533610586609877999318655084414289165180327126424551204451788795829749118605624368031785055372954530935511573429607554075830062910754202301238169608216009839590202115927388758679618041369415207176390884321054549012963760541726235889220583615663 :=
  equalCoordinates 6045335854187389702957018589940136898004352835028539980376075012812403393302655996836828025971987813635072564972135641786427338641508220086725174170475130051753690042484698077319106836492306513395276396908024317384828639063813144779018645455554568524225057757929260174490089594655108808426678561376414082030686284309997218627421711379834771599033744157292470963903369069224407615710324874247810190125872037519606339916385624 5611174409479598898177380166526143011069396035886315543285097663249488533855006084291872879148380427788334078838240970130584279924193506345538356068753852774478450524868138103191872416208692337171418894411032669400594664925569201232430131119712125858143927762560692399434863127321086217154904357001592386326034334710705872132642077934031684939324232795738956210611579064304481774007629874404592637309170894970874071800812093 p87row6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row4 : Nat.Prime 2418492718357852284271427845951156791371334199029441360618587122732090551840952311304472200485430434397498509756081012388441328182247576943009563670883871730417549697413569917746740189892515371392895230286871966984214854328361291378699978761311309031089599204256253745086961329821745296647539781788436450116909793425279469839732823614239643045416358625836032839005221589861001442900853715053935892411329979623695102063489465620990467 :=
  equalCoordinates 1128705614936896822241711529334818074570300504091340256427400253614483288006063495012185551968828890989805193473753027177418631760073918960110739635168843849481320512938429050727429869920225684765665974527495442702877665216242990786660490134835846039986886477753340162204506871748976836220142137428037433843342953120273241050559704887939187084282252140061987420008892330867624265699322564836439223971180138841657191537260308977270922 1886351784196091468971927003911908653390534919942057717848432301053090576881878348732283425048407780375991810583593516393191974570581411761481642569236167714089904214678193082676637577482200433858403227571002327968420465227203970415554710948894576145886828825275994811823380950548872133771882110863927837851322883715582320030480466185494765435098707954718630984870857700509639503015863963751124708973604732494337611008573764304618660 p87row5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row3 : Nat.Prime 365963899649191849803668190221483094513518919662936037247443984824697210214021062794281428905254847902595076997780422713606553339209521095439264165114476586375053202662923986383518978794345533483801513351779179172084406432938600577538565852230345792102534131698717507581561679956834999383381207784543917665911207065942251866800754646188610407826158944150244941198476290332896635379188491406009675847171591710973074209518294784816080276437 :=
  equalCoordinates 301343693339283376418227933074570888239089615683842385757405819513601378372208383813326424034212341153055356274058028730531329710618201561751020801302141202076384911183349082388801863404834407377745225008176833598494076197872358454150069426801334979009477863899061604622238140033640272689046594077436570410856636844268517101504712733642402516105471563910812890108592946376097601717672804147740256233376184261369071386900370904460537903480 119315984706966866949332260556164320456138679647535627278755772902409372558240143908638773947417546905338223821598504367482724795331890481744752771370743496507378464891220879388476174706451034259085808670548058281163785849341052105846357825996286257193962393504438378830333403721705496073616413533331084539126376651785924500853732702118946016390085617946553894331698569950698866707052058216605684477602805614317771589588490677926738648011 p87row4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row2 : Nat.Prime 1463855598596767399214672760885932378054075678651744148989775939298788840856084251177125715621019391610380307991121690854426213356838084381757056660457906345500212810651695945534075915177382133935206053407116716688337627175462081946708848223600828503657753103459166241076979817557491885823300279253781563387548242259258572930626385562502447417368704623927504014356822495138556312046653236833298763864157633983147653262853269753531739981129 :=
  equalCoordinates 0 114928665513371108067842478720977883415254316682312490485966409032541716169081354898204367448476469063185115425860658527482729001705977709135636833466887829670542557704224435870396576339069002797039766946368943404634222562061010970251222394235716834021691552770556533889291174068474285201600928280961001827496270911813143387011013219097819715103189197598008850351508979959265188577762487723262082461210842484808966381588166847053060846499 p87row3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row1 : Nat.Prime 709397908117767755080711985490796111614071708019786954467545914000145892721660394368556965472038298005025812075894785601071093967001178883832794403663857553262657876002223578628863448402289996149218664599252747266362547095439926895208460406652018796146296098845650411188359811243029074243724506604191096990329444428367567284438393816289270715393658154343006928068848682254962108896113205009135850737554273000029785144392401363242960618795414792169 :=
  equalCoordinates 438639621157579056024268391988897937939235164463255666354473218675856499937693341190927825310114030406122220870000502651885269039239153082428002801269288885268811724248830843698058737741181858657061757357025929194501133254763823075669344969755412417516466414290100260382995739603828409198352752820836273412559687222436632552698378770667608188650835282771668830251359880866560241896842505981630088532896213122997173695732902414592391340668403619801 479541308062643570210323775975492420154771176265062713592396568920455743268721211810108278850140418667747438741365084708137709998838951510752992525782774087440503984689436648162617230393590508594010502319983683872046224824308754423593598878207312498601888413815978335227534104612388370062912974400110276917409482143832735414724091718852236014784358285362505671656298319671965927977286259191406465903371177555639357012149383660674851465611268244761 p87row2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p87row0 : Nat.Prime 77777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777449 :=
  equalCoordinates 3874453729289170505375670750810129156177071402329078178961683813861508257940914552846373522185847592134528970726853857100495029269181825108732008260283751086159645543906179117473642461607307255090303215893776118653243163146761859807903371506578158402835082535159176093616423269829349281388419096633161524875230543494098597190077028621171364880197449014531861370770835279096441887582219992371012767821178126995237063509695014658970497162645493852900352950434402621 65615340399569788562155968654264409303834887239872262319644639629012013237341042957776168172329315426517397183074839137888182446330168053740273720305494401036875146319079452206337274625460385693206085773880572044039981632050051685284093353717667912463721510276292779016107098839300567752592531601270479196187530286110750713608214735212149699371748479510477493559135204752824038091252957002723336870587480245419489271549802955018701029374754029119588397429629507567 p87row1 (by decide +kernel)
private theorem leaf233 : Nat.Prime 233 := by norm_num1
private theorem leaf7457 : Nat.Prime 7457 := by
  apply pratt 7457 3 [(2,5),(233,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf233
private theorem leaf1051 : Nat.Prime 1051 := by norm_num1
private theorem leaf283 : Nat.Prime 283 := by norm_num1
private theorem leaf6053 : Nat.Prime 6053 := by
  apply pratt 6053 2 [(2,2),(17,1),(89,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf17
  · exact leaf89
private theorem leaf36319 : Nat.Prime 36319 := by
  apply pratt 36319 6 [(2,1),(3,1),(6053,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf6053
private theorem leaf1233393241 : Nat.Prime 1233393241 := by
  apply pratt 1233393241 7 [(2,3),(3,1),(5,1),(283,1),(36319,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf283
  · exact leaf36319
private theorem leaf77777777777461 : Nat.Prime 77777777777461 := by
  apply pratt 77777777777461 2 [(2,2),(3,1),(5,1),(1051,1),(1233393241,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf1051
  · exact leaf1233393241
private theorem leaf173 : Nat.Prime 173 := by norm_num1
private theorem leaf777463 : Nat.Prime 777463 := by
  apply pratt 777463 6 [(2,1),(3,1),(7,1),(107,1),(173,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf7
  · exact leaf107
  · exact leaf173
private theorem leaf3931 : Nat.Prime 3931 := by norm_num1
private theorem leaf12491 : Nat.Prime 12491 := by
  apply pratt 12491 2 [(2,1),(5,1),(1249,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf1249
private theorem leaf4496761 : Nat.Prime 4496761 := by
  apply pratt 4496761 7 [(2,3),(3,2),(5,1),(12491,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf12491
private theorem leaf98928743 : Nat.Prime 98928743 := by
  apply pratt 98928743 5 [(2,1),(11,1),(4496761,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf11
  · exact leaf4496761
private theorem leaf777777777467 : Nat.Prime 777777777467 := by
  apply pratt 777777777467 2 [(2,1),(3931,1),(98928743,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3931
  · exact leaf98928743
private theorem leaf77479 : Nat.Prime 77479 := by
  apply pratt 77479 6 [(2,1),(3,1),(37,1),(349,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf37
  · exact leaf349
private theorem leaf77491 : Nat.Prime 77491 := by
  apply pratt 77491 3 [(2,1),(3,3),(5,1),(7,1),(41,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf7
  · exact leaf41
private theorem leaf7499 : Nat.Prime 7499 := by
  apply pratt 7499 2 [(2,1),(23,1),(163,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf23
  · exact leaf163
private theorem leaf1459 : Nat.Prime 1459 := by norm_num1
private theorem leaf56393 : Nat.Prime 56393 := by
  apply pratt 56393 3 [(2,3),(7,1),(19,1),(53,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf7
  · exact leaf19
  · exact leaf53
private theorem leaf200227 : Nat.Prime 200227 := by
  apply pratt 200227 2 [(2,1),(3,1),(13,1),(17,1),(151,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf13
  · exact leaf17
  · exact leaf151
private theorem leaf429687143 : Nat.Prime 429687143 := by
  apply pratt 429687143 5 [(2,1),(29,1),(37,1),(200227,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf29
  · exact leaf37
  · exact leaf200227
private theorem leaf777777777777777503 : Nat.Prime 777777777777777503 := by
  apply pratt 777777777777777503 5 [(2,1),(11,1),(1459,1),(56393,1),(429687143,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf11
  · exact leaf1459
  · exact leaf56393
  · exact leaf429687143
private theorem leaf2153 : Nat.Prime 2153 := by norm_num1
private theorem leaf77509 : Nat.Prime 77509 := by
  apply pratt 77509 2 [(2,2),(3,2),(2153,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf2153
private theorem leaf77521 : Nat.Prime 77521 := by
  apply pratt 77521 7 [(2,4),(3,1),(5,1),(17,1),(19,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf3
  · exact leaf5
  · exact leaf17
  · exact leaf19
private theorem leaf3761 : Nat.Prime 3761 := by norm_num1
private theorem leaf7523 : Nat.Prime 7523 := by
  apply pratt 7523 2 [(2,1),(3761,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf2
  · exact leaf3761
private theorem leaf7541 : Nat.Prime 7541 := by
  apply pratt 7541 2 [(2,2),(5,1),(13,1),(29,1)] (by decide +kernel) (by decide)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf5
  · exact leaf13
  · exact leaf29

private theorem of_certificate (n p k : ℕ) (hp : p.Prime)
    (hi : Nat.count Nat.Prime p = n-1) (hk : 1 ≤ k)
    (hc : (OMA.S_oeis_a113889.prefixed k p).Prime) : OMA.S_oeis_a113889.HasPrime n := by
  refine ⟨k, hk, ?_⟩
  have hn : OMA.S_oeis_a113889.prime n = p := by
    unfold OMA.S_oeis_a113889.prime
    rw [← hi]
    exact Nat.nth_count hp
  rw [hn]
  exact hc
private theorem suffix5 : OMA.S_oeis_a113889.HasPrime 5 := by
  exact of_certificate 5 11 3 (by decide +kernel) (by decide +kernel) (by decide) leaf77711
private theorem suffix6 : OMA.S_oeis_a113889.HasPrime 6 := by
  exact of_certificate 6 13 3 (by decide +kernel) (by decide +kernel) (by decide) leaf77713
private theorem suffix7 : OMA.S_oeis_a113889.HasPrime 7 := by
  exact of_certificate 7 17 2 (by decide +kernel) (by decide +kernel) (by decide) leaf7717
private theorem suffix8 : OMA.S_oeis_a113889.HasPrime 8 := by
  exact of_certificate 8 19 1 (by decide +kernel) (by decide +kernel) (by decide) leaf719
private theorem suffix9 : OMA.S_oeis_a113889.HasPrime 9 := by
  exact of_certificate 9 23 2 (by decide +kernel) (by decide +kernel) (by decide) leaf7723
private theorem suffix10 : OMA.S_oeis_a113889.HasPrime 10 := by
  exact of_certificate 10 29 18 (by decide +kernel) (by decide +kernel) (by decide) leaf77777777777777777729
private theorem suffix11 : OMA.S_oeis_a113889.HasPrime 11 := by
  exact of_certificate 11 31 3 (by decide +kernel) (by decide +kernel) (by decide) leaf77731
private theorem suffix12 : OMA.S_oeis_a113889.HasPrime 12 := by
  exact of_certificate 12 37 4 (by decide +kernel) (by decide +kernel) (by decide) leaf777737
private theorem suffix13 : OMA.S_oeis_a113889.HasPrime 13 := by
  exact of_certificate 13 41 2 (by decide +kernel) (by decide +kernel) (by decide) leaf7741
private theorem suffix14 : OMA.S_oeis_a113889.HasPrime 14 := by
  exact of_certificate 14 43 1 (by decide +kernel) (by decide +kernel) (by decide) leaf743
private theorem suffix15 : OMA.S_oeis_a113889.HasPrime 15 := by
  exact of_certificate 15 47 3 (by decide +kernel) (by decide +kernel) (by decide) leaf77747
private theorem suffix16 : OMA.S_oeis_a113889.HasPrime 16 := by
  exact of_certificate 16 53 2 (by decide +kernel) (by decide +kernel) (by decide) leaf7753
private theorem suffix17 : OMA.S_oeis_a113889.HasPrime 17 := by
  exact of_certificate 17 59 2 (by decide +kernel) (by decide +kernel) (by decide) leaf7759
private theorem suffix18 : OMA.S_oeis_a113889.HasPrime 18 := by
  exact of_certificate 18 61 1 (by decide +kernel) (by decide +kernel) (by decide) leaf761
private theorem suffix19 : OMA.S_oeis_a113889.HasPrime 19 := by
  exact of_certificate 19 67 9 (by decide +kernel) (by decide +kernel) (by decide) leaf77777777767
private theorem suffix20 : OMA.S_oeis_a113889.HasPrime 20 := by
  exact of_certificate 20 71 11 (by decide +kernel) (by decide +kernel) (by decide) leaf7777777777771
private theorem suffix21 : OMA.S_oeis_a113889.HasPrime 21 := by
  exact of_certificate 21 73 1 (by decide +kernel) (by decide +kernel) (by decide) leaf773
private theorem suffix22 : OMA.S_oeis_a113889.HasPrime 22 := by
  exact of_certificate 22 79 64 (by decide +kernel) (by decide +kernel) (by decide) leaf777777777777777777777777777777777777777777777777777777777777777779
private theorem suffix23 : OMA.S_oeis_a113889.HasPrime 23 := by
  exact of_certificate 23 83 3 (by decide +kernel) (by decide +kernel) (by decide) leaf77783
private theorem suffix24 : OMA.S_oeis_a113889.HasPrime 24 := by
  exact of_certificate 24 89 2 (by decide +kernel) (by decide +kernel) (by decide) leaf7789
private theorem suffix25 : OMA.S_oeis_a113889.HasPrime 25 := by
  exact of_certificate 25 97 1 (by decide +kernel) (by decide +kernel) (by decide) leaf797
private theorem suffix26 : OMA.S_oeis_a113889.HasPrime 26 := by
  exact of_certificate 26 101 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77101
private theorem suffix27 : OMA.S_oeis_a113889.HasPrime 27 := by
  exact of_certificate 27 103 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7103
private theorem suffix28 : OMA.S_oeis_a113889.HasPrime 28 := by
  exact of_certificate 28 107 5 (by decide +kernel) (by decide +kernel) (by decide) leaf77777107
private theorem suffix29 : OMA.S_oeis_a113889.HasPrime 29 := by
  exact of_certificate 29 109 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7109
private theorem suffix30 : OMA.S_oeis_a113889.HasPrime 30 := by
  exact of_certificate 30 113 5 (by decide +kernel) (by decide +kernel) (by decide) leaf77777113
private theorem suffix31 : OMA.S_oeis_a113889.HasPrime 31 := by
  exact of_certificate 31 127 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7127
private theorem suffix32 : OMA.S_oeis_a113889.HasPrime 32 := by
  exact of_certificate 32 131 5 (by decide +kernel) (by decide +kernel) (by decide) leaf77777131
private theorem suffix33 : OMA.S_oeis_a113889.HasPrime 33 := by
  exact of_certificate 33 137 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77137
private theorem suffix34 : OMA.S_oeis_a113889.HasPrime 34 := by
  exact of_certificate 34 139 4 (by decide +kernel) (by decide +kernel) (by decide) leaf7777139
private theorem suffix35 : OMA.S_oeis_a113889.HasPrime 35 := by
  exact of_certificate 35 149 11 (by decide +kernel) (by decide +kernel) (by decide) leaf77777777777149
private theorem suffix36 : OMA.S_oeis_a113889.HasPrime 36 := by
  exact of_certificate 36 151 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7151
private theorem suffix37 : OMA.S_oeis_a113889.HasPrime 37 := by
  exact of_certificate 37 157 10 (by decide +kernel) (by decide +kernel) (by decide) leaf7777777777157
private theorem suffix38 : OMA.S_oeis_a113889.HasPrime 38 := by
  exact of_certificate 38 163 36 (by decide +kernel) (by decide +kernel) (by decide) leaf777777777777777777777777777777777777163
private theorem suffix39 : OMA.S_oeis_a113889.HasPrime 39 := by
  exact of_certificate 39 167 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77167
private theorem suffix40 : OMA.S_oeis_a113889.HasPrime 40 := by
  exact of_certificate 40 173 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777173
private theorem suffix41 : OMA.S_oeis_a113889.HasPrime 41 := by
  exact of_certificate 41 179 12 (by decide +kernel) (by decide +kernel) (by decide) leaf777777777777179
private theorem suffix42 : OMA.S_oeis_a113889.HasPrime 42 := by
  exact of_certificate 42 181 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777181
private theorem suffix43 : OMA.S_oeis_a113889.HasPrime 43 := by
  exact of_certificate 43 191 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77191
private theorem suffix44 : OMA.S_oeis_a113889.HasPrime 44 := by
  exact of_certificate 44 193 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7193
private theorem suffix45 : OMA.S_oeis_a113889.HasPrime 45 := by
  exact of_certificate 45 197 5 (by decide +kernel) (by decide +kernel) (by decide) leaf77777197
private theorem suffix46 : OMA.S_oeis_a113889.HasPrime 46 := by
  exact of_certificate 46 199 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777199
private theorem suffix47 : OMA.S_oeis_a113889.HasPrime 47 := by
  exact of_certificate 47 211 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7211
private theorem suffix48 : OMA.S_oeis_a113889.HasPrime 48 := by
  exact of_certificate 48 223 4 (by decide +kernel) (by decide +kernel) (by decide) leaf7777223
private theorem suffix49 : OMA.S_oeis_a113889.HasPrime 49 := by
  exact of_certificate 49 227 6 (by decide +kernel) (by decide +kernel) (by decide) leaf777777227
private theorem suffix50 : OMA.S_oeis_a113889.HasPrime 50 := by
  exact of_certificate 50 229 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7229
private theorem suffix51 : OMA.S_oeis_a113889.HasPrime 51 := by
  exact of_certificate 51 233 6 (by decide +kernel) (by decide +kernel) (by decide) leaf777777233
private theorem suffix52 : OMA.S_oeis_a113889.HasPrime 52 := by
  exact of_certificate 52 239 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77239
private theorem suffix53 : OMA.S_oeis_a113889.HasPrime 53 := by
  exact of_certificate 53 241 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777241
private theorem suffix54 : OMA.S_oeis_a113889.HasPrime 54 := by
  exact of_certificate 54 251 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777251
private theorem suffix55 : OMA.S_oeis_a113889.HasPrime 55 := by
  exact of_certificate 55 257 12 (by decide +kernel) (by decide +kernel) (by decide) leaf777777777777257
private theorem suffix56 : OMA.S_oeis_a113889.HasPrime 56 := by
  exact of_certificate 56 263 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77263
private theorem suffix57 : OMA.S_oeis_a113889.HasPrime 57 := by
  exact of_certificate 57 269 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77269
private theorem suffix58 : OMA.S_oeis_a113889.HasPrime 58 := by
  exact of_certificate 58 271 4 (by decide +kernel) (by decide +kernel) (by decide) leaf7777271
private theorem suffix59 : OMA.S_oeis_a113889.HasPrime 59 := by
  exact of_certificate 59 277 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777277
private theorem suffix60 : OMA.S_oeis_a113889.HasPrime 60 := by
  exact of_certificate 60 281 6 (by decide +kernel) (by decide +kernel) (by decide) leaf777777281
private theorem suffix61 : OMA.S_oeis_a113889.HasPrime 61 := by
  exact of_certificate 61 283 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7283
private theorem suffix63 : OMA.S_oeis_a113889.HasPrime 63 := by
  exact of_certificate 63 307 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7307
private theorem suffix64 : OMA.S_oeis_a113889.HasPrime 64 := by
  exact of_certificate 64 311 6 (by decide +kernel) (by decide +kernel) (by decide) leaf777777311
private theorem suffix65 : OMA.S_oeis_a113889.HasPrime 65 := by
  exact of_certificate 65 313 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777313
private theorem suffix66 : OMA.S_oeis_a113889.HasPrime 66 := by
  exact of_certificate 66 317 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77317
private theorem suffix67 : OMA.S_oeis_a113889.HasPrime 67 := by
  exact of_certificate 67 331 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7331
private theorem suffix68 : OMA.S_oeis_a113889.HasPrime 68 := by
  exact of_certificate 68 337 4 (by decide +kernel) (by decide +kernel) (by decide) leaf7777337
private theorem suffix69 : OMA.S_oeis_a113889.HasPrime 69 := by
  exact of_certificate 69 347 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77347
private theorem suffix70 : OMA.S_oeis_a113889.HasPrime 70 := by
  exact of_certificate 70 349 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7349
private theorem suffix71 : OMA.S_oeis_a113889.HasPrime 71 := by
  exact of_certificate 71 353 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777353
private theorem suffix72 : OMA.S_oeis_a113889.HasPrime 72 := by
  exact of_certificate 72 359 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77359
private theorem suffix73 : OMA.S_oeis_a113889.HasPrime 73 := by
  exact of_certificate 73 367 141 (by decide +kernel) (by decide +kernel) (by decide) leaf777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777367
private theorem suffix74 : OMA.S_oeis_a113889.HasPrime 74 := by
  exact of_certificate 74 373 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777373
private theorem suffix75 : OMA.S_oeis_a113889.HasPrime 75 := by
  exact of_certificate 75 379 7 (by decide +kernel) (by decide +kernel) (by decide) leaf7777777379
private theorem suffix76 : OMA.S_oeis_a113889.HasPrime 76 := by
  exact of_certificate 76 383 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77383
private theorem suffix77 : OMA.S_oeis_a113889.HasPrime 77 := by
  exact of_certificate 77 389 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777389
private theorem suffix78 : OMA.S_oeis_a113889.HasPrime 78 := by
  exact of_certificate 78 397 4 (by decide +kernel) (by decide +kernel) (by decide) leaf7777397
private theorem suffix79 : OMA.S_oeis_a113889.HasPrime 79 := by
  exact of_certificate 79 401 6 (by decide +kernel) (by decide +kernel) (by decide) leaf777777401
private theorem suffix80 : OMA.S_oeis_a113889.HasPrime 80 := by
  exact of_certificate 80 409 4 (by decide +kernel) (by decide +kernel) (by decide) leaf7777409
private theorem suffix81 : OMA.S_oeis_a113889.HasPrime 81 := by
  exact of_certificate 81 419 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77419
private theorem suffix82 : OMA.S_oeis_a113889.HasPrime 82 := by
  exact of_certificate 82 421 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777421
private theorem suffix83 : OMA.S_oeis_a113889.HasPrime 83 := by
  exact of_certificate 83 431 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77431
private theorem suffix84 : OMA.S_oeis_a113889.HasPrime 84 := by
  exact of_certificate 84 433 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7433
private theorem suffix85 : OMA.S_oeis_a113889.HasPrime 85 := by
  exact of_certificate 85 439 28 (by decide +kernel) (by decide +kernel) (by decide) leaf7777777777777777777777777777439
private theorem suffix86 : OMA.S_oeis_a113889.HasPrime 86 := by
  exact of_certificate 86 443 5 (by decide +kernel) (by decide +kernel) (by decide) leaf77777443
private theorem suffix87 : OMA.S_oeis_a113889.HasPrime 87 := by
  exact of_certificate 87 449 461 (by decide +kernel) (by decide +kernel) (by decide) p87row0
private theorem suffix88 : OMA.S_oeis_a113889.HasPrime 88 := by
  exact of_certificate 88 457 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7457
private theorem suffix89 : OMA.S_oeis_a113889.HasPrime 89 := by
  exact of_certificate 89 461 11 (by decide +kernel) (by decide +kernel) (by decide) leaf77777777777461
private theorem suffix90 : OMA.S_oeis_a113889.HasPrime 90 := by
  exact of_certificate 90 463 3 (by decide +kernel) (by decide +kernel) (by decide) leaf777463
private theorem suffix91 : OMA.S_oeis_a113889.HasPrime 91 := by
  exact of_certificate 91 467 9 (by decide +kernel) (by decide +kernel) (by decide) leaf777777777467
private theorem suffix92 : OMA.S_oeis_a113889.HasPrime 92 := by
  exact of_certificate 92 479 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77479
private theorem suffix93 : OMA.S_oeis_a113889.HasPrime 93 := by
  exact of_certificate 93 487 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7487
private theorem suffix94 : OMA.S_oeis_a113889.HasPrime 94 := by
  exact of_certificate 94 491 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77491
private theorem suffix95 : OMA.S_oeis_a113889.HasPrime 95 := by
  exact of_certificate 95 499 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7499
private theorem suffix96 : OMA.S_oeis_a113889.HasPrime 96 := by
  exact of_certificate 96 503 15 (by decide +kernel) (by decide +kernel) (by decide) leaf777777777777777503
private theorem suffix97 : OMA.S_oeis_a113889.HasPrime 97 := by
  exact of_certificate 97 509 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77509
private theorem suffix98 : OMA.S_oeis_a113889.HasPrime 98 := by
  exact of_certificate 98 521 2 (by decide +kernel) (by decide +kernel) (by decide) leaf77521
private theorem suffix99 : OMA.S_oeis_a113889.HasPrime 99 := by
  exact of_certificate 99 523 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7523
private theorem suffix100 : OMA.S_oeis_a113889.HasPrime 100 := by
  exact of_certificate 100 541 1 (by decide +kernel) (by decide +kernel) (by decide) leaf7541
end OMA.PrefixSeven

open OMA.PrefixSeven
theorem OMA.PrefixSeven.tableExcept62 (n : ℕ) (lo : 4 < n) (hi : n ≤ 100) (hne62 : n ≠ 62) : OMA.S_oeis_a113889.HasPrime n := by
  interval_cases n
  · exact suffix5
  · exact suffix6
  · exact suffix7
  · exact suffix8
  · exact suffix9
  · exact suffix10
  · exact suffix11
  · exact suffix12
  · exact suffix13
  · exact suffix14
  · exact suffix15
  · exact suffix16
  · exact suffix17
  · exact suffix18
  · exact suffix19
  · exact suffix20
  · exact suffix21
  · exact suffix22
  · exact suffix23
  · exact suffix24
  · exact suffix25
  · exact suffix26
  · exact suffix27
  · exact suffix28
  · exact suffix29
  · exact suffix30
  · exact suffix31
  · exact suffix32
  · exact suffix33
  · exact suffix34
  · exact suffix35
  · exact suffix36
  · exact suffix37
  · exact suffix38
  · exact suffix39
  · exact suffix40
  · exact suffix41
  · exact suffix42
  · exact suffix43
  · exact suffix44
  · exact suffix45
  · exact suffix46
  · exact suffix47
  · exact suffix48
  · exact suffix49
  · exact suffix50
  · exact suffix51
  · exact suffix52
  · exact suffix53
  · exact suffix54
  · exact suffix55
  · exact suffix56
  · exact suffix57
  · exact suffix58
  · exact suffix59
  · exact suffix60
  · exact suffix61
  · exact (hne62 rfl).elim
  · exact suffix63
  · exact suffix64
  · exact suffix65
  · exact suffix66
  · exact suffix67
  · exact suffix68
  · exact suffix69
  · exact suffix70
  · exact suffix71
  · exact suffix72
  · exact suffix73
  · exact suffix74
  · exact suffix75
  · exact suffix76
  · exact suffix77
  · exact suffix78
  · exact suffix79
  · exact suffix80
  · exact suffix81
  · exact suffix82
  · exact suffix83
  · exact suffix84
  · exact suffix85
  · exact suffix86
  · exact suffix87
  · exact suffix88
  · exact suffix89
  · exact suffix90
  · exact suffix91
  · exact suffix92
  · exact suffix93
  · exact suffix94
  · exact suffix95
  · exact suffix96
  · exact suffix97
  · exact suffix98
  · exact suffix99
  · exact suffix100
/- License for the Hex ECPP portions adapted above.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for describing the origin of the Work and
      reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may accept and charge a
      fee for acceptance of support, warranty, indemnity, or other liability
      obligations and/or rights consistent with this License. However, in
      accepting such obligations, You may act only on Your own behalf
      and on Your sole responsibility, not on behalf of any other Contributor,
      and only if You agree to indemnify, defend, and hold each Contributor
      harmless for any liability incurred by, or claims asserted against,
      such Contributor by reason of your accepting any such warranty or
      additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing permissions and
   limitations under the License.

-/
