import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The determinant construction for four-cycle-free graphs near square order. -/

namespace Erdos552.TrimmedAffine

open Finset SimpleGraph

variable {F : Type*} [Field F]

def det (u v : F × F) : F := u.1 * v.2 - u.2 * v.1

private theorem cramer {u v w : F × F} (hu : det u w = 1) (hv : det v w = 1) :
    det u v * w.1 = v.1 - u.1 ∧ det u v * w.2 = v.2 - u.2 := by
  dsimp [det] at *
  constructor
  · linear_combination v.1 * hu - u.1 * hv
  · linear_combination v.2 * hu - u.2 * hv

theorem commonNeighbor {u v w z : F × F} (huv : u ≠ v)
    (huw : det u w = 1) (hvw : det v w = 1)
    (huz : det u z = 1) (hvz : det v z = 1) : w = z := by
  obtain ⟨hw₁, hw₂⟩ := cramer huw hvw
  obtain ⟨hz₁, hz₂⟩ := cramer huz hvz
  have nonzero : det u v ≠ 0 := by
    intro h
    rw [h, zero_mul] at hw₁ hw₂
    exact huv (Prod.ext (sub_eq_zero.mp hw₁.symm).symm (sub_eq_zero.mp hw₂.symm).symm)
  exact Prod.ext (mul_left_cancel₀ nonzero (hw₁.trans hz₁.symm))
    (mul_left_cancel₀ nonzero (hw₂.trans hz₂.symm))

variable [CharP F 2]

def graph {V : Type*} (pt : V → F × F) : SimpleGraph V where
  Adj i j := det (pt i) (pt j) = 1
  symm := ⟨by
    intro i j h
    have switch : det (pt j) (pt i) = -det (pt i) (pt j) := by dsimp [det]; ring
    rw [switch, h, CharTwo.neg_eq]⟩
  loopless := ⟨by
    intro i h
    have zero : det (pt i) (pt i) = 0 := by dsimp [det]; ring
    exact zero_ne_one (zero.symm.trans h)⟩

theorem noFourCycle {V : Type*} (pt : V → F × F) (inj : Function.Injective pt) :
    ¬(cycleGraph 4).IsContained (graph pt) := by
  rintro ⟨f⟩
  have edge (i j : Fin 4) (h : (cycleGraph 4).Adj i j) : det (pt (f i)) (pt (f j)) = 1 :=
    f.toHom.map_adj h
  have distinct : pt (f 0) ≠ pt (f 2) := fun h =>
    (by decide : (0 : Fin 4) ≠ 2) (f.injective (inj h))
  have same := commonNeighbor distinct (edge 0 1 (by decide)) (edge 2 1 (by decide))
    (edge 0 3 (by decide)) (edge 2 3 (by decide))
  exact (by decide : (1 : Fin 4) ≠ 3) (f.injective (inj same))

omit [CharP F 2] in
private theorem fullNeighbors [Fintype F] [DecidableEq F] (x : F × F) (hx : x ≠ (0, 0)) :
    Fintype.card F ≤ (univ.filter (fun z : F × F => det x z = 1)).card := by
  by_cases ha : x.1 = 0
  · have hb : x.2 ≠ 0 := fun h => hx (Prod.ext ha h)
    let hit (t : F) : F × F := (-(1 / x.2), t)
    have inj : Function.Injective hit := fun _ _ h => congrArg Prod.snd h
    have sub : univ.image hit ⊆ univ.filter (fun z : F × F => det x z = 1) := by
      intro z h
      obtain ⟨t, _, rfl⟩ := mem_image.mp h
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      dsimp [hit, det]
      rw [ha]
      field_simp
      ring
    simpa [card_image_of_injective _ inj] using card_le_card sub
  · let hit (t : F) : F × F := (t, (1 + x.2 * t) / x.1)
    have inj : Function.Injective hit := fun _ _ h => congrArg Prod.fst h
    have sub : univ.image hit ⊆ univ.filter (fun z : F × F => det x z = 1) := by
      intro z h
      obtain ⟨t, _, rfl⟩ := mem_image.mp h
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      dsimp [hit, det]
      field_simp
      ring
    simpa [card_image_of_injective _ inj] using card_le_card sub

/-- Keep four paired neighbors of `(1,0)` and delete that vertex and its other
neighbors. The remaining graph has the order and minimum degree of the witness. -/
theorem witnessOfFour [Fintype F] [DecidableEq F] (K : Finset F) (sizeK : K.card = 4)
    (closed : ∀ a ∈ K, a + 1 ∈ K) (q : ℕ) (fieldSize : Fintype.card F = q) :
    ∃ G : SimpleGraph (Fin (q*q-q+2)), ¬(cycleGraph 4).IsContained G ∧
      ∀ [DecidableRel G.Adj] (v : Fin (q*q-q+2)), q-1 ≤ G.degree v := by
  classical
  let excluded := (univ \ K) ×ˢ ({1} : Finset F)
  let T₀ := (univ : Finset (F × F)) \ excluded
  let T := (T₀.erase (0,0)).erase (1,0)
  have memT (z : F × F) : z ∈ T ↔
      z ≠ (1,0) ∧ z ≠ (0,0) ∧ (z.2 = 1 → z.1 ∈ K) := by
    simp only [T, T₀, excluded, mem_erase, mem_sdiff, mem_univ, true_and,
      mem_product, mem_singleton]
    by_cases h : z.2 = 1 <;> simp [h]
  have cardE : excluded.card = q - 4 := by
    simp [excluded, card_sdiff_of_subset (subset_univ K), fieldSize, sizeK]
  have cardT₀ : T₀.card = q*q - (q-4) := by
    change ((univ : Finset (F × F)) \ excluded).card = _
    rw [card_sdiff_of_subset (subset_univ _), cardE, card_univ, Fintype.card_prod, fieldSize]
  have zeroMem : (0,0) ∈ T₀ := by simp [T₀, excluded]
  have oneMem : (1,0) ∈ T₀.erase (0,0) := by simp [T₀, excluded]
  have q4 : 4 ≤ q := by simpa [sizeK, fieldSize] using card_le_univ K
  have pos : 0 < q := by omega
  have qq : q ≤ q*q := by simpa using Nat.mul_le_mul_left q (show 1 ≤ q by omega)
  have cardT : T.card = q*q-q+2 := by
    change ((T₀.erase (0,0)).erase (1,0)).card = _
    rw [card_erase_of_mem oneMem, card_erase_of_mem zeroMem, cardT₀]
    omega
  let equiv := T.equivFinOfCardEq cardT
  let pt : Fin (q*q-q+2) → F × F := fun i => (equiv.symm i).val
  have inj : Function.Injective pt := fun _ _ h => equiv.symm.injective (Subtype.ext h)
  have onto (z : F × F) (hz : z ∈ T) : ∃ i, pt i = z := ⟨equiv ⟨z, hz⟩, by simp [pt]⟩
  refine ⟨graph pt, noFourCycle pt inj, ?_⟩
  intro _ v
  let x := pt v
  have hx : x ∈ T := (equiv.symm v).property
  obtain ⟨notCenter, notZero, keep⟩ := (memT x).mp hx
  let H := univ.filter (fun z : F × F => det x z = 1)
  have hH : q ≤ H.card := fieldSize ▸ fullNeighbors x notZero
  have lost (z : F × F) (hz : z ∈ H \ T) :
      z = (1,0) ∨ z.2 = 1 ∧ z.1 ∉ K := by
    obtain ⟨edge, out⟩ := mem_sdiff.mp hz
    have e := (mem_filter.mp edge).2
    have nz : z ≠ (0,0) := by
      rintro rfl
      simp [det] at e
    by_cases center : z = (1,0)
    · exact Or.inl center
    · by_cases second : z.2 = 1
      · exact Or.inr ⟨second, fun inside => out ((memT z).mpr ⟨center, nz, fun _ => inside⟩)⟩
      · exact False.elim (out ((memT z).mpr ⟨center, nz, fun h => False.elim (second h)⟩))
  have few : (H \ T).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro z w hz hw
    have ez := (mem_filter.mp (mem_sdiff.mp hz).1).2
    have ew := (mem_filter.mp (mem_sdiff.mp hw).1).2
    by_cases line : x.2 = 1
    · have center (u : F × F) (hu : u ∈ H \ T) : u = (1,0) := by
        rcases lost u hu with h | ⟨second, outside⟩
        · exact h
        · have edge := (mem_filter.mp (mem_sdiff.mp hu).1).2
          have eqn : x.1 - u.1 = 1 := by simpa [det, line, second] using edge
          have value : u.1 = x.1 + 1 := by
            rw [← CharTwo.sub_eq_add]
            linear_combination -eqn
          exact False.elim (outside (value ▸ closed _ (keep line)))
      exact (center z hz).trans (center w hw).symm
    · have second (u : F × F) (hu : u ∈ H \ T) : det (1,0) u = 1 := by
        rcases lost u hu with center | other
        · subst u
          have edge := (mem_filter.mp (mem_sdiff.mp hu).1).2
          exact False.elim (line (by simpa [det, CharTwo.neg_eq] using edge))
        · simpa [det] using other.1
      exact commonNeighbor notCenter ez (second z hz) ew (second w hw)
  have cover : H ∩ T ⊆ ((graph pt).neighborFinset v).image pt := by
    intro z hz
    obtain ⟨he, ht⟩ := mem_inter.mp hz
    obtain ⟨i, hi⟩ := onto z ht
    refine mem_image.mpr ⟨i, ((graph pt).mem_neighborFinset v i).mpr ?_, hi⟩
    change det (pt v) (pt i) = 1
    rw [hi]
    exact (mem_filter.mp he).2
  have bound := card_le_card cover
  rw [card_image_of_injective _ inj, card_neighborFinset_eq_degree] at bound
  have split := card_sdiff_add_card_inter H T
  omega

/-- Every finite field of characteristic two with at least four elements yields
the trimmed witness. Its vertices are labeled by the indicated finite ordinal. -/
theorem witness [Fintype F] (q : ℕ) (fieldSize : Fintype.card F = q) (q4 : 4 ≤ q) :
    ∃ G : SimpleGraph (Fin (q*q-q+2)), ¬(cycleGraph 4).IsContained G ∧
      ∀ [DecidableRel G.Adj] (v : Fin (q*q-q+2)), q-1 ≤ G.degree v := by
  classical
  have room : ({(0 : F), 1} : Finset F).card < (univ : Finset F).card := by
    rw [card_univ, fieldSize, card_pair (by exact zero_ne_one)]
    omega
  obtain ⟨h, _, outside⟩ := exists_mem_notMem_of_card_lt_card room
  have h0 : h ≠ 0 := fun e => outside (by simp [e])
  have h1 : h ≠ 1 := fun e => outside (by simp [e])
  have shift0 : h+1 ≠ 0 := fun e => h1 (CharTwo.add_eq_zero.mp e)
  have shift1 : h+1 ≠ 1 := fun e => h0 (add_right_cancel (b := (1 : F)) (by simpa using e : h+1=0+1))
  have different : h+1 ≠ h := by simp
  let K : Finset F := {h+1, h, 1, 0}
  have sizeK : K.card = 4 := by simp [K, h0, h1, shift0, shift1, different]
  have closed : ∀ a ∈ K, a+1 ∈ K := by
    intro a ha
    simp only [K, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      simp [K, CharTwo.add_cancel_right, CharTwo.add_self_eq_zero]
  exact witnessOfFour K sizeK closed q fieldSize

/-- The star-degree counting argument follows the project proof of the star
criterion by @ivillar. -/
theorem noComplementStarOfMinDegree {n d N : ℕ} (G : SimpleGraph (Fin N))
    (order : N ≤ n + d) (hdeg : ∀ [DecidableRel G.Adj] (v : Fin N), d ≤ G.degree v) :
    ¬(completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ := by
  classical
  rintro ⟨f⟩
  let v := f (Sum.inl 0)
  have sub : (univ.image (fun i : Fin n => f (Sum.inr i))) ⊆ Gᶜ.neighborFinset v := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := mem_image.mp hw
    apply (Gᶜ.mem_neighborFinset _ _).mpr
    have edge : (completeBipartiteGraph (Fin 1) (Fin n)).Adj (Sum.inl 0) (Sum.inr i) := by
      simp [completeBipartiteGraph_adj]
    exact f.toHom.map_adj edge
  have inj : Function.Injective (fun i : Fin n => f (Sum.inr i)) :=
    fun _ _ e => Sum.inr_injective (f.injective e)
  have leaves := card_le_card sub
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, card_neighborFinset_eq_degree] at leaves
  have degree := hdeg v
  have other := G.degree_compl (v := v)
  have lt := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at other lt
  omega

/-- The two-color Ramsey witness at the degree-two leave order. -/
theorem coloring [Fintype F] (q : ℕ) (fieldSize : Fintype.card F = q) (q4 : 4 ≤ q) :
    ∃ G : SimpleGraph (Fin (q*q-q+2)), ¬(cycleGraph 4).IsContained G ∧
      ¬(completeBipartiteGraph (Fin 1) (Fin ((q-1)*(q-1)+2))).IsContained Gᶜ := by
  obtain ⟨G, hc, hdeg⟩ := witness (F := F) q fieldSize q4
  have order : q*q-q+2 ≤ (q-1)*(q-1)+2 + (q-1) := by
    obtain ⟨k, hk⟩ : ∃ k, q = k+1 := ⟨q-1, by omega⟩
    simp [hk, Nat.add_mul, Nat.mul_add]
    omega
  exact ⟨G, hc, noComplementStarOfMinDegree G order hdeg⟩

/-- Deleting any prescribed set of nonzero points on the ray through `(1,0)`
costs at most one neighbor at every surviving point. -/
theorem witnessAfterRayDeletion [Fintype F] (R : Finset F) (noZero : 0 ∉ R)
    (q : ℕ) (fieldSize : Fintype.card F = q) :
    ∃ G : SimpleGraph (Fin (q*q-1-R.card)), ¬(cycleGraph 4).IsContained G ∧
      ∀ [DecidableRel G.Adj] (v : Fin (q*q-1-R.card)), q-1 ≤ G.degree v := by
  classical
  let deleted := R ×ˢ ({0} : Finset F)
  let U := (univ : Finset (F × F)).erase (0,0)
  let T := U \ deleted
  have deletedInU : deleted ⊆ U := by
    intro z hz
    apply mem_erase.mpr
    refine ⟨?_, mem_univ _⟩
    intro h
    subst z
    simp [deleted, noZero] at hz
  have cardT : T.card = q*q-1-R.card := by
    change ((univ.erase ((0,0) : F × F)) \ deleted).card = _
    rw [card_sdiff_of_subset deletedInU, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_prod, fieldSize]
    simp [deleted]
  let equiv := T.equivFinOfCardEq cardT
  let pt : Fin (q*q-1-R.card) → F × F := fun i => (equiv.symm i).val
  have inj : Function.Injective pt := fun _ _ h => equiv.symm.injective (Subtype.ext h)
  refine ⟨graph pt, noFourCycle pt inj, ?_⟩
  intro _ v
  let x := pt v
  have hx : x ∈ T := (equiv.symm v).property
  have notZero : x ≠ (0,0) := (mem_erase.mp (mem_sdiff.mp hx).1).1
  let H := univ.filter (fun z : F × F => det x z = 1)
  have hH : q ≤ H.card := fieldSize ▸ fullNeighbors x notZero
  have lost (z : F × F) (hz : z ∈ H \ T) : z.2 = 0 ∧ -x.2 * z.1 = 1 := by
    obtain ⟨edge, out⟩ := mem_sdiff.mp hz
    have eq := (mem_filter.mp edge).2
    have notOrigin : z ≠ (0,0) := by
      rintro rfl
      simp [det] at eq
    have cut : z ∈ deleted := by
      by_contra h
      exact out (mem_sdiff.mpr ⟨mem_erase.mpr ⟨notOrigin, mem_univ _⟩, h⟩)
    have second : z.2 = 0 := mem_singleton.mp (mem_product.mp cut).2
    exact ⟨second, by simpa [det, second] using eq⟩
  have few : (H \ T).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro z w hz hw
    obtain ⟨hz₂, ez⟩ := lost z hz
    obtain ⟨hw₂, ew⟩ := lost w hw
    have nonzero : -x.2 ≠ 0 := by
      intro h
      rw [h, zero_mul] at ez
      exact zero_ne_one ez
    exact Prod.ext (mul_left_cancel₀ nonzero (ez.trans ew.symm)) (hz₂.trans hw₂.symm)
  have cover : H ∩ T ⊆ ((graph pt).neighborFinset v).image pt := by
    intro z hz
    obtain ⟨he, ht⟩ := mem_inter.mp hz
    let i := equiv ⟨z, ht⟩
    have hi : pt i = z := by simp [pt, i]
    refine mem_image.mpr ⟨i, ((graph pt).mem_neighborFinset v i).mpr ?_, hi⟩
    change det (pt v) (pt i) = 1
    rw [hi]
    exact (mem_filter.mp he).2
  have bound := card_le_card cover
  rw [card_image_of_injective _ inj, card_neighborFinset_eq_degree] at bound
  have split := card_sdiff_add_card_inter H T
  omega

/-- The lower coloring after an arbitrary deletion of ray points. -/
theorem coloringAfterRayDeletion [Fintype F] (R : Finset F) (noZero : 0 ∉ R)
    (q n : ℕ) (fieldSize : Fintype.card F = q) (order : q*q-1-R.card ≤ n+(q-1)) :
    ∃ G : SimpleGraph (Fin (q*q-1-R.card)), ¬(cycleGraph 4).IsContained G ∧
      ¬(completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ := by
  obtain ⟨G, hc, hdeg⟩ := witnessAfterRayDeletion R noZero q fieldSize
  exact ⟨G, hc, noComplementStarOfMinDegree G order hdeg⟩

/-- Delete `q-4` ray points to obtain the lower coloring at the cubic-leave
star size. -/
theorem cubicColoring [Fintype F] (q : ℕ) (fieldSize : Fintype.card F = q) (q4 : 4 ≤ q) :
    ∃ G : SimpleGraph (Fin (q*q-q+3)), ¬(cycleGraph 4).IsContained G ∧
      ¬(completeBipartiteGraph (Fin 1) (Fin ((q-1)*(q-1)+3))).IsContained Gᶜ := by
  classical
  have room : q-4 ≤ ((univ : Finset F).erase 0).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, fieldSize]
    omega
  obtain ⟨R, inside, size⟩ := exists_subset_card_eq room
  have noZero : 0 ∉ R := fun h => (mem_erase.mp (inside h)).1 rfl
  have cardOrder : q*q-1-R.card = q*q-q+3 := by
    rw [size]
    have qq : q ≤ q*q := by simpa using Nat.mul_le_mul_left q (show 1 ≤ q by omega)
    omega
  have leavesOrder : q*q-1-R.card ≤ (q-1)*(q-1)+3+(q-1) := by
    rw [cardOrder]
    obtain ⟨k, hk⟩ : ∃ k, q = k+1 := ⟨q-1, by omega⟩
    simp [hk, Nat.add_mul, Nat.mul_add]
    omega
  have coloring := coloringAfterRayDeletion R noZero q ((q-1)*(q-1)+3) fieldSize leavesOrder
  rw [cardOrder] at coloring
  exact coloring

/-- The cubic-leave lower coloring over a field of power-of-two order. -/
theorem cubicColoringPowTwo [Fintype F] (e : ℕ) (fieldSize : Fintype.card F = 2^e)
    (he : 2 ≤ e) :
    let q := 2^e
    ∃ G : SimpleGraph (Fin (q*q-q+3)), ¬(cycleGraph 4).IsContained G ∧
      ¬(completeBipartiteGraph (Fin 1) (Fin ((q-1)*(q-1)+3))).IsContained Gᶜ := by
  exact cubicColoring (F := F) (2^e) fieldSize
    (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he)

end Erdos552.TrimmedAffine
