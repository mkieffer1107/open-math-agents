import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A characteristic-two affine construction with independently chosen hubs.
The labels of the columns are embedded in the field. On a column with a
hub, the paired vertices are closed under translation by the square of its
label. On all other columns every vertex is paired. -/

namespace Erdos552.AffineHubs

open Finset SimpleGraph

variable {C F : Type*} [Field F]

abbrev Vertex (F : Type*) (H : Finset C) := (C × F) ⊕ ↥H

private def affineAdj (column : C → F) (paired : C → Finset F) (u v : C × F) : Prop :=
  u.2 + v.2 = column u.1 * column v.1 ∧
    (u.1 ≠ v.1 ∨ u.2 ≠ v.2 ∧ u.2 ∈ paired u.1 ∧ v.2 ∈ paired v.1)

private def hubAdj {H : Finset C} (paired : C → Finset F) (u : C × F) (h : ↥H) : Prop :=
  u.1 = h.val ∧ u.2 ∉ paired u.1

private def adj (column : C → F) (paired : C → Finset F) {H : Finset C} :
    Vertex F H → Vertex F H → Prop
  | .inl u, .inl v => affineAdj column paired u v
  | .inl u, .inr h => hubAdj paired u h
  | .inr h, .inl u => hubAdj paired u h
  | .inr _, .inr _ => False

def graph (column : C → F) (paired : C → Finset F) (H : Finset C) :
    SimpleGraph (Vertex F H) where
  Adj := adj column paired
  symm := ⟨by
    intro u v h
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        change affineAdj column paired u v at h
        change affineAdj column paired v u
        refine ⟨by simpa [add_comm, mul_comm] using h.1, ?_⟩
        rcases h.2 with different | ⟨different, hu, hv⟩
        · exact Or.inl (Ne.symm different)
        · exact Or.inr ⟨Ne.symm different, hv, hu⟩
      | inr v => exact h
    | inr u =>
      cases v with
      | inl v => exact h
      | inr v => exact h⟩
  loopless := ⟨by
    intro v
    cases v <;> simp [adj, affineAdj]⟩

private theorem equalAffineNeighbors (column : C → F) {u v w : C × F}
    (hv : u.2 + v.2 = column u.1 * column v.1)
    (hw : u.2 + w.2 = column u.1 * column w.1) (same : v.1 = w.1) : v = w :=
  Prod.ext same (add_left_cancel (hv.trans (by simpa only [same] using hw.symm)))

private theorem equalAffineRoots (column : C → F) {u v w : C × F}
    (hu : u.2 + w.2 = column u.1 * column w.1)
    (hv : v.2 + w.2 = column v.1 * column w.1) (same : u.1 = v.1) : u = v :=
  Prod.ext same (add_right_cancel (hu.trans (by simpa only [same] using hv.symm)))

private theorem commonAffine (column : C → F) (inj : Function.Injective column)
    {u v p w : C × F} (distinct : u ≠ v)
    (hup : u.2 + p.2 = column u.1 * column p.1)
    (hvp : v.2 + p.2 = column v.1 * column p.1)
    (huw : u.2 + w.2 = column u.1 * column w.1)
    (hvw : v.2 + w.2 = column v.1 * column w.1) : p = w := by
  have different : column u.1 - column v.1 ≠ 0 := by
    intro h
    exact distinct (equalAffineRoots column hup hvp (inj (sub_eq_zero.mp h)))
  have eq : (column u.1 - column v.1) * (column p.1 - column w.1) = 0 := by
    linear_combination -hup + hvp + huw - hvw
  have same := inj (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left different))
  exact equalAffineNeighbors column hup huw same

private theorem commonWithHub (column : C → F) (paired : C → Finset F) {H : Finset C}
    (u : C × F) (h : ↥H) {p w : Vertex F H}
    (hup : (graph column paired H).Adj (.inl u) p)
    (hhp : (graph column paired H).Adj (.inr h) p)
    (huw : (graph column paired H).Adj (.inl u) w)
    (hhw : (graph column paired H).Adj (.inr h) w) : p = w := by
  cases p with
  | inr p => exact False.elim hhp
  | inl p =>
    cases w with
    | inr w => exact False.elim hhw
    | inl w =>
      change affineAdj column paired u p at hup
      change affineAdj column paired u w at huw
      change hubAdj paired p h at hhp
      change hubAdj paired w h at hhw
      exact congrArg Sum.inl (equalAffineNeighbors column hup.1 huw.1 (hhp.1.trans hhw.1.symm))

theorem commonNeighbor (column : C → F) (inj : Function.Injective column)
    (paired : C → Finset F) {H : Finset C} {u v p w : Vertex F H} (distinct : u ≠ v)
    (hup : (graph column paired H).Adj u p) (hvp : (graph column paired H).Adj v p)
    (huw : (graph column paired H).Adj u w) (hvw : (graph column paired H).Adj v w) :
    p = w := by
  cases u with
  | inl u =>
    cases v with
    | inr v => exact commonWithHub column paired u v hup hvp huw hvw
    | inl v =>
      have different : u ≠ v := fun h => distinct (congrArg Sum.inl h)
      cases p with
      | inl p =>
        change affineAdj column paired u p at hup
        change affineAdj column paired v p at hvp
        cases w with
        | inl w =>
          change affineAdj column paired u w at huw
          change affineAdj column paired v w at hvw
          exact congrArg Sum.inl (commonAffine column inj different hup.1 hvp.1 huw.1 hvw.1)
        | inr w =>
          change hubAdj paired u w at huw
          change hubAdj paired v w at hvw
          exact False.elim (different (equalAffineRoots column hup.1 hvp.1 (huw.1.trans hvw.1.symm)))
      | inr p =>
        change hubAdj paired u p at hup
        change hubAdj paired v p at hvp
        cases w with
        | inl w =>
          change affineAdj column paired u w at huw
          change affineAdj column paired v w at hvw
          exact False.elim (different (equalAffineRoots column huw.1 hvw.1 (hup.1.trans hvp.1.symm)))
        | inr w =>
          change hubAdj paired u w at huw
          exact congrArg Sum.inr (Subtype.ext (hup.1.symm.trans huw.1))
  | inr u =>
    cases v with
    | inl v => exact commonWithHub column paired v u hvp hup hvw huw
    | inr v =>
      cases p with
      | inr p => exact False.elim hup
      | inl p =>
        change hubAdj paired p u at hup
        change hubAdj paired p v at hvp
        exact False.elim (distinct (congrArg Sum.inr (Subtype.ext (hup.1.symm.trans hvp.1))))

theorem noFourCycle (column : C → F) (inj : Function.Injective column)
    (paired : C → Finset F) (H : Finset C) :
    ¬(cycleGraph 4).IsContained (graph column paired H) := by
  rintro ⟨f⟩
  have edge (i j : Fin 4) (h : (cycleGraph 4).Adj i j) :
      (graph column paired H).Adj (f i) (f j) := f.toHom.map_adj h
  have distinct : f 0 ≠ f 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
  have same := commonNeighbor column inj paired distinct
    (edge 0 1 (by decide)) (edge 2 1 (by decide)) (edge 0 3 (by decide)) (edge 2 3 (by decide))
  exact (by decide : (1 : Fin 4) ≠ 3) (f.injective same)

def columnOf {H : Finset C} : Vertex F H → C
  | .inl z => z.1
  | .inr h => h.val

private theorem hubAndAffineOfSameColumn (column : C → F) (paired : C → Finset F)
    {H : Finset C} {u p : C × F} {h : ↥H} (hp : affineAdj column paired u p)
    (hh : hubAdj paired u h) (same : p.1 = h.val) : False := by
  rcases hp.2 with different | ⟨_, inside, _⟩
  · exact different (hh.1.trans same.symm)
  · exact hh.2 inside

private theorem neighborColumnInjective (column : C → F) (paired : C → Finset F)
    {H : Finset C} (u : C × F) {p w : Vertex F H}
    (hp : (graph column paired H).Adj (.inl u) p)
    (hw : (graph column paired H).Adj (.inl u) w) (same : columnOf p = columnOf w) :
    p = w := by
  cases p with
  | inl p =>
    cases w with
    | inl w =>
      change affineAdj column paired u p at hp
      change affineAdj column paired u w at hw
      exact congrArg Sum.inl (equalAffineNeighbors column hp.1 hw.1 same)
    | inr w => exact False.elim (hubAndAffineOfSameColumn column paired hp hw same)
  | inr p =>
    cases w with
    | inl w => exact False.elim (hubAndAffineOfSameColumn column paired hw hp same.symm)
    | inr w => exact congrArg Sum.inr (Subtype.ext same)

private theorem neighborInColumn [Fintype F] [CharP F 2] (column : C → F)
    (paired : C → Finset F) (H : Finset C)
    (whole : ∀ x ∉ H, paired x = univ)
    (closed : ∀ x y, y ∈ paired x → y + (column x)^2 ∈ paired x)
    (nonzero : ∀ x y, y ∈ paired x → column x ≠ 0)
    (u : C × F) (z : C) :
    ∃ v : Vertex F H, (graph column paired H).Adj (.inl u) v ∧ columnOf v = z := by
  classical
  by_cases different : u.1 ≠ z
  · refine ⟨.inl (z, column u.1 * column z - u.2), ?_, rfl⟩
    change affineAdj column paired u _
    exact ⟨by dsimp; ring, Or.inl different⟩
  · have same : z = u.1 := (not_ne_iff.mp different).symm
    subst z
    by_cases hp : u.2 ∈ paired u.1
    · refine ⟨.inl (u.1, u.2 + (column u.1)^2), ?_, rfl⟩
      change affineAdj column paired u _
      refine ⟨?_, Or.inr ⟨?_, hp, closed _ _ hp⟩⟩
      · dsimp
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, pow_two]
      · dsimp
        intro h
        have zero : (column u.1)^2 = 0 := by linear_combination -h
        exact pow_ne_zero 2 (nonzero _ _ hp) zero
    · have hub : u.1 ∈ H := by
        by_contra h
        exact hp (by rw [whole u.1 h]; exact mem_univ _)
      exact ⟨.inr ⟨u.1, hub⟩, ⟨rfl, hp⟩, rfl⟩

omit [Field F] in
theorem card_vertex [Fintype C] [Fintype F] (H : Finset C) :
    Fintype.card (Vertex F H) = Fintype.card C * Fintype.card F + H.card := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe]

/-- The graph has one neighbor per column at every affine vertex and exactly
the required number of unpaired vertices at each hub. -/
theorem degree_graph [Fintype C] [Fintype F] [CharP F 2] (column : C → F)
    (inj : Function.Injective column) (paired : C → Finset F) (H : Finset C)
    (whole : ∀ x ∉ H, paired x = univ)
    (size : ∀ x ∈ H, (paired x).card = Fintype.card F - Fintype.card C)
    (closed : ∀ x y, y ∈ paired x → y + (column x)^2 ∈ paired x)
    (nonzero : ∀ x y, y ∈ paired x → column x ≠ 0) :
    ∀ [DecidableRel (graph column paired H).Adj] (u : Vertex F H),
      (graph column paired H).degree u = Fintype.card C := by
  classical
  intro _ u
  rw [← card_neighborFinset_eq_degree]
  cases u with
  | inl u =>
    rw [← card_univ]
    refine card_bij (fun v _ => columnOf v) (fun _ _ => mem_univ _) ?_ ?_
    · intro p hp w hw same
      exact neighborColumnInjective column paired u
        ((graph column paired H).mem_neighborFinset _ _ |>.mp hp)
        ((graph column paired H).mem_neighborFinset _ _ |>.mp hw) same
    · intro z _
      obtain ⟨v, adj, value⟩ := neighborInColumn column paired H whole closed nonzero u z
      exact ⟨v, ((graph column paired H).mem_neighborFinset _ _).mpr adj, value⟩
  | inr h =>
    let embed (y : F) : Vertex F H := .inl (h.val, y)
    have embedInj : Function.Injective embed := fun _ _ eq =>
      congrArg Prod.snd (Sum.inl_injective eq)
    have neighbors : (graph column paired H).neighborFinset (.inr h) =
        (univ \ paired h.val).image embed := by
      ext v
      cases v with
      | inl v =>
        rw [(graph column paired H).mem_neighborFinset]
        change hubAdj paired v h ↔ _
        rcases v with ⟨x, y⟩
        constructor
        · rintro ⟨rfl, hy⟩
          exact mem_image.mpr ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩, rfl⟩
        · intro hm
          obtain ⟨z, hz, eq⟩ := mem_image.mp hm
          have point : (h.val, z) = (x, y) := Sum.inl_injective eq
          cases point
          exact ⟨rfl, (mem_sdiff.mp hz).2⟩
      | inr j =>
        rw [(graph column paired H).mem_neighborFinset]
        change False ↔ _
        constructor
        · exact False.elim
        · intro hm
          obtain ⟨y, _, eq⟩ := mem_image.mp hm
          change Sum.inl (h.val, y) = Sum.inr j at eq
          cases eq
    rw [neighbors, card_image_of_injective _ embedInj, card_sdiff_of_subset (subset_univ _),
      card_univ, size h.val h.property]
    have bound := Fintype.card_le_of_injective column inj
    omega

private theorem extendPairedSet [Fintype F] [CharP F 2] (step : F) (nonzero : step ≠ 0)
    (R : Finset F) (closed : ∀ y ∈ R, y + step ∈ R) (room : R.card < Fintype.card F) :
    ∃ R' : Finset F, R'.card = R.card + 2 ∧ ∀ y ∈ R', y + step ∈ R' := by
  classical
  rw [← card_univ] at room
  obtain ⟨y, _, outside⟩ := exists_mem_notMem_of_card_lt_card room
  have shiftedOutside : y+step ∉ R := by
    intro h
    have inside := closed _ h
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at inside
    exact outside inside
  have distinct : y+step ≠ y := by
    intro h
    have eq : step = 0 := add_left_cancel (by simpa using h : y+step = y+0)
    exact nonzero eq
  refine ⟨insert (y+step) (insert y R), ?_, ?_⟩
  · rw [card_insert_of_notMem (by simp [distinct, shiftedOutside]),
      card_insert_of_notMem outside]
  · intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · simp [add_assoc, CharTwo.add_self_eq_zero]
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem (closed _ hz))

private theorem existsPairedSet [Fintype F] [CharP F 2] (step : F) (nonzero : step ≠ 0) :
    ∀ m : ℕ, 2*m ≤ Fintype.card F →
      ∃ R : Finset F, R.card = 2*m ∧ ∀ y ∈ R, y + step ∈ R := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    intro bound
    obtain ⟨R, size, closed⟩ := ih (by omega)
    obtain ⟨R', size', closed'⟩ := extendPairedSet step nonzero R closed (by omega)
    exact ⟨R', by omega, closed'⟩

private theorem evenFieldCard [Fintype F] [CharP F 2] :
    Even (Fintype.card F) := by
  let q := Fintype.card F
  let m := q/2
  have bound : 2*m ≤ q := by dsimp [m]; omega
  obtain ⟨R, size, closed⟩ := existsPairedSet (1 : F) one_ne_zero m bound
  refine ⟨m, ?_⟩
  change q = m+m
  by_contra h
  have room : R.card < Fintype.card F := by
    change R.card < q
    omega
  obtain ⟨R', size', _⟩ := extendPairedSet (1 : F) one_ne_zero R closed room
  have upper : R'.card ≤ q := card_le_univ _
  dsimp [m] at *
  omega

private theorem witnessFin [Fintype C] [Fintype F] [CharP F 2] {k t : ℕ} (column : C → F)
    (inj : Function.Injective column) (paired : C → Finset F) (H : Finset C)
    (columns : Fintype.card C = k) (hubs : H.card = t)
    (whole : ∀ x ∉ H, paired x = univ)
    (size : ∀ x ∈ H, (paired x).card = Fintype.card F - Fintype.card C)
    (closed : ∀ x y, y ∈ paired x → y + (column x)^2 ∈ paired x)
    (nonzero : ∀ x y, y ∈ paired x → column x ≠ 0) :
    ∃ G : SimpleGraph (Fin (k * Fintype.card F + t)), ¬(cycleGraph 4).IsContained G ∧
      ∀ [DecidableRel G.Adj] (v : Fin (k * Fintype.card F + t)), G.degree v = k := by
  classical
  let G := graph column paired H
  have order : Fintype.card (Vertex F H) = k * Fintype.card F + t := by
    rw [card_vertex, columns, hubs]
  let G' := G.overFin order
  let iso : G' ≃g G := (G.overFinIso order).symm
  refine ⟨G', fun h => noFourCycle column inj paired H (h.trans iso.isContained), ?_⟩
  intro _ i
  have equalDegree : G'.degree i = G.degree (iso i) := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine card_bij (fun j _ => iso j) ?_ (fun _ _ _ _ eq => iso.injective eq) ?_
    · intro j hj
      exact (G.mem_neighborFinset _ _).mpr (iso.toHom.map_adj ((G'.mem_neighborFinset _ _).mp hj))
    · intro w hw
      refine ⟨iso.symm w, (G'.mem_neighborFinset _ _).mpr ?_, iso.toEquiv.apply_symm_apply _⟩
      have hi : iso.symm (iso i) = i := iso.toEquiv.symm_apply_apply _
      rw [← hi]
      exact iso.symm.toHom.map_adj ((G.mem_neighborFinset _ _).mp hw)
  rw [equalDegree]
  exact (degree_graph column inj paired H whole size closed nonzero (iso i)).trans columns

/-- Every intermediate graph order is realized. If all field coordinates
are used as columns, at least one hub is needed to include the zero column. -/
theorem intervalWitness [Fintype F] [CharP F 2] (k t : ℕ) (evenK : Even k)
    (fits : k ≤ Fintype.card F) (hubs : t ≤ k)
    (zeroHub : k = Fintype.card F → 0 < t) :
    ∃ G : SimpleGraph (Fin (k * Fintype.card F + t)), ¬(cycleGraph 4).IsContained G ∧
      ∀ [DecidableRel G.Adj] (v : Fin (k * Fintype.card F + t)), G.degree v = k := by
  classical
  by_cases full : k = Fintype.card F
  · have room : t-1 ≤ ((univ : Finset F).erase 0).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
      omega
    obtain ⟨S, sub, count⟩ := exists_subset_card_eq room
    have absent : (0 : F) ∉ S := fun h => (mem_erase.mp (sub h)).1 rfl
    let H := insert 0 S
    have countH : H.card = t := by
      have pos := zeroHub full
      change (insert 0 S).card = t
      rw [card_insert_of_notMem absent, count]
      omega
    let paired (x : F) : Finset F := if x ∈ H then ∅ else univ
    refine witnessFin id (fun _ _ h => h) paired H full.symm countH ?_ ?_ ?_ ?_
    · intro x hx
      simp [paired, hx]
    · intro x hx
      simp [paired, hx]
    · intro x y hy
      by_cases hx : x ∈ H <;> simp [paired, hx] at hy ⊢
    · intro x y hy eq
      change x = 0 at eq
      subst x
      have hx : (0 : F) ∈ H := mem_insert_self _ _
      simp [paired, hx] at hy
  · have room : k ≤ ((univ : Finset F).erase 0).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
      omega
    obtain ⟨U, sub, sizeU⟩ := exists_subset_card_eq room
    let C : Type _ := ↥U
    have sizeC : Fintype.card C = k := (Fintype.card_coe U).trans sizeU
    let column (x : C) : F := x.val
    have columnInj : Function.Injective column := fun _ _ h => Subtype.ext h
    have nonzero (x : C) : column x ≠ 0 := (mem_erase.mp (sub x.property)).1
    have hubRoom : t ≤ (univ : Finset C).card := by
      rw [card_univ, sizeC]
      exact hubs
    obtain ⟨H, _, sizeH⟩ := exists_subset_card_eq hubRoom
    obtain ⟨m, hm⟩ := evenK
    obtain ⟨n, hn⟩ := evenFieldCard (F := F)
    have half : Fintype.card F - k = 2*(n-m) := by omega
    have each (x : C) : ∃ R : Finset F, R.card = Fintype.card F - k ∧
        ∀ y ∈ R, y + (column x)^2 ∈ R := by
      obtain ⟨R, size, closed⟩ := existsPairedSet ((column x)^2) (pow_ne_zero 2 (nonzero x))
        (n-m) (by omega)
      exact ⟨R, size.trans half.symm, closed⟩
    choose sets sizes closures using each
    let paired (x : C) : Finset F := if x ∈ H then sets x else univ
    refine witnessFin column columnInj paired H sizeC sizeH ?_ ?_ ?_ (fun x _ _ => nonzero x)
    · intro x hx
      simp [paired, hx]
    · intro x hx
      simp [paired, hx, sizes, sizeC]
    · intro x y hy
      by_cases hx : x ∈ H
      · simpa [paired, hx] using closures x y (by simpa [paired, hx] using hy)
      · simp [paired, hx]

end Erdos552.AffineHubs
