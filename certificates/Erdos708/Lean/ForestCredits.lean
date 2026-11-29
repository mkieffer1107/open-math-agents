import Mathlib

/-!
Accounting for common multiples allocated to the edges of a rooted forest.
Every edge has a distinct child and points toward a parent of smaller rank.
Any nonempty family of such edges meets at least one more vertex than it
has edges. This property continues to hold on each fibre of the assignment
from forest edges to actual interval sites.
-/
namespace OMA.SemiprimeCover
open Finset

private def vertices (E : Finset ℕ) (child parent : ℕ → ℕ) : Finset ℕ :=
  E.image child ∪ E.image parent

private theorem vertices_bound (E : Finset ℕ) (child parent rank : ℕ → ℕ)
    (hne : E.Nonempty) (hc : Set.InjOn child E)
    (hr : ∀ e ∈ E, rank (parent e) < rank (child e)) :
    E.card+1 ≤ (vertices E child parent).card := by
  obtain ⟨e,he,hmin⟩ := E.exists_min_image (fun i => rank (child i)) hne
  have hp : parent e ∉ E.image child := by
    intro mem
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp mem
    have ha := hmin f hf
    rw [eq] at ha
    exact (hr e he).not_ge ha
  have inc : insert (parent e) (E.image child) ⊆ vertices E child parent := by
    exact Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)) Finset.subset_union_left
  simpa only [Finset.card_insert_of_notMem hp,Finset.card_image_of_injOn hc] using Finset.card_le_card inc

/-- Every occupied site counts one credit for each incident prime present there. -/
def siteCredits (E : Finset ℕ) (child parent site : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  (E.image site).filter (fun b => p ∈ vertices (E.filter (fun e => site e=b)) child parent)

/-- The initial sites in an arbitrary assignment of a forest's edges earn at
least the number of forest edges in savings over paying for each prime separately. -/
theorem forest_savings (P E : Finset ℕ) (child parent rank site : ℕ → ℕ)
    (hinj : Set.InjOn child E) (hr : ∀ e ∈ E, rank (parent e) < rank (child e))
    (hP : ∀ e ∈ E, child e ∈ P ∧ parent e ∈ P) :
    (P.biUnion (siteCredits E child parent site)).card + E.card ≤
      ∑ p ∈ P, (siteCredits E child parent site p).card := by
  classical
  let T := E.image site
  let fibre (b : ℕ) := E.filter (fun e => site e=b)
  let verts (b : ℕ) := vertices (fibre b) child parent
  have hV (b) : verts b ⊆ P := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact (hP _ (Finset.mem_filter.mp he).1).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact (hP _ (Finset.mem_filter.mp he).1).2
  have hsum : ∑ p ∈ P, (siteCredits E child parent site p).card = ∑ b ∈ T, (verts b).card := by
    calc
      _ = ∑ p ∈ P, ∑ b ∈ T, if p ∈ verts b then 1 else 0 := by simp [T,verts,fibre,siteCredits]
      _ = ∑ b ∈ T, ∑ p ∈ P, if p ∈ verts b then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b hb
        simp [Finset.inter_eq_right.mpr (hV b)]
  have uf : P.biUnion (siteCredits E child parent site) ⊆ T := by
    intro b hb
    obtain ⟨p,hp,hbp⟩ := Finset.mem_biUnion.mp hb
    exact (Finset.mem_filter.mp hbp).1
  have ef : E.card = ∑ b ∈ T, (fibre b).card :=
    Finset.card_eq_sum_card_fiberwise (fun e he => Finset.mem_image_of_mem site he)
  rw [hsum]
  calc
    _ ≤ T.card + E.card := Nat.add_le_add_right (Finset.card_le_card uf) _
    _ = ∑ b ∈ T, ((fibre b).card+1) := by rw [ef,Finset.sum_add_distrib]; simp [Nat.add_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨e,he,eq⟩ := Finset.mem_image.mp hb
      have nonempty : (fibre b).Nonempty := ⟨e,Finset.mem_filter.mpr ⟨he,eq⟩⟩
      apply vertices_bound _ _ _ rank nonempty (hinj.mono (Finset.filter_subset _ _))
      exact fun i hi => hr i (Finset.mem_filter.mp hi).1

theorem siteCredits_eq_image (E : Finset ℕ) (child parent site : ℕ → ℕ) (p : ℕ) :
    siteCredits E child parent site p = (E.filter (fun e => child e=p ∨ parent e=p)).image site := by
  classical
  ext b
  constructor
  · intro hb
    have h := (Finset.mem_filter.mp hb).2
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨e,he,hc⟩ := Finset.mem_image.mp h
      obtain ⟨he,hs⟩ := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,Or.inl hc⟩,hs⟩
    · obtain ⟨e,he,hc⟩ := Finset.mem_image.mp h
      obtain ⟨he,hs⟩ := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,Or.inr hc⟩,hs⟩
  · intro hb
    obtain ⟨e,he,hs⟩ := Finset.mem_image.mp hb
    obtain ⟨he,hu⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,he,hs⟩,?_⟩
    have hf : e ∈ E.filter (fun i => site i=b) := Finset.mem_filter.mpr ⟨he,hs⟩
    rcases hu with hc|hp
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,hf,hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,hf,hp⟩)

end OMA.SemiprimeCover
#print axioms OMA.SemiprimeCover.forest_savings
