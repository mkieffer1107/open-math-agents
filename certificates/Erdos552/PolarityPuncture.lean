import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin

namespace Erdos552.PolarityPuncture

open Finset SimpleGraph

/-- A polarity of a finite linear configuration gives a graph on one fewer
point. The absolute points are pairwise nonadjacent, so a neighbor of a
deleted absolute point can afford the lost edge. -/
theorem witness {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (block : V → Finset V) (k : ℕ) (size : ∀ x, (block x).card = k)
    (symmetry : ∀ x y, y ∈ block x ↔ x ∈ block y)
    (linearity : ∀ {x y a b}, x ≠ y → a ∈ block x → a ∈ block y →
      b ∈ block x → b ∈ block y → a = b) :
    ∃ p : V, ∃ G : SimpleGraph {x : V // x ≠ p},
      ¬(cycleGraph 4).IsContained G ∧
      ∀ [DecidableRel G.Adj] (x : {v : V // v ≠ p}), k - 1 ≤ G.degree x := by
  classical
  obtain ⟨p, safe⟩ : ∃ p : V, ∀ x : V, x ≠ p → x ∈ block x → p ∉ block x := by
    by_cases h : ∃ a, a ∈ block a
    · obtain ⟨p, hp⟩ := h
      refine ⟨p, ?_⟩
      intro x hxp hx hab
      exact hxp (linearity hxp hx ((symmetry x p).mp hab) hab hp)
    · exact ⟨Classical.choice inferInstance, fun x _ hx => False.elim (h ⟨x, hx⟩)⟩
  let W := {v : V // v ≠ p}
  let G : SimpleGraph W := {
    Adj := fun x y => x.val ≠ y.val ∧ y.val ∈ block x.val
    symm := ⟨fun x y h => ⟨h.1.symm, (symmetry x.val y.val).mp h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨p, G, ?_, ?_⟩
  · rintro ⟨f⟩
    have edge (i j : Fin 4) (h : (cycleGraph 4).Adj i j) :
        (f j).val ∈ block (f i).val := (f.toHom.map_adj h).2
    have ne : (f 0).val ≠ (f 2).val := fun h =>
      (by decide : (0 : Fin 4) ≠ 2) (f.injective (Subtype.ext h))
    have same := linearity ne (edge 0 1 (by decide)) (edge 2 1 (by decide))
      (edge 0 3 (by decide)) (edge 2 3 (by decide))
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective (Subtype.ext same))
  · intro _ x
    let removed : V := if x.val ∈ block x.val then x.val else p
    have cover : (block x.val).erase removed ⊆ (G.neighborFinset x).image Subtype.val := by
      intro y hy
      obtain ⟨hyr, hyb⟩ := mem_erase.mp hy
      have eligible : y ≠ x.val ∧ y ≠ p := by
        by_cases hx : x.val ∈ block x.val
        · constructor
          · simpa [removed, hx] using hyr
          · rintro rfl
            exact safe x.val x.property hx hyb
        · constructor
          · rintro rfl
            exact hx hyb
          · simpa [removed, hx] using hyr
      exact mem_image.mpr ⟨⟨y, eligible.2⟩, (G.mem_neighborFinset _ _).mpr ⟨eligible.1.symm, hyb⟩, rfl⟩
    have bound := card_le_card cover
    rw [card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree] at bound
    by_cases h : removed ∈ block x.val
    · rwa [card_erase_of_mem h, size] at bound
    · rw [erase_eq_of_notMem h, size] at bound
      omega

end Erdos552.PolarityPuncture
