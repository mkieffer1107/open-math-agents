
namespace OMA.R_oeis_a373348_R1
open OMA.S_oeis_a373348

/-- All squarefree semiprime terms whose smaller prime factor is at most 1000. -/
theorem bounded_classification {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hbound : p ≤ 1000) :
    IsTerm (p*q) ↔ (p=2 ∧ q=103) ∨ (p=5 ∧ q=100003) := by
  rw [term_iff_window hp hq hpq]
  constructor
  · intro h
    by_cases hsmall : p < 13
    · rcases small_prime_list hp hsmall with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl,(window_two hq).mp h⟩
      · exact False.elim (no_three hq h)
      · exact Or.inr ⟨rfl,(window_five hq).mp h⟩
      · exact False.elim (no_seven hq h)
      · exact False.elim (no_eleven hq hpq h)
    · exact False.elim (SemiprimeBounds.excluded_range_13_1000 hp hq hpq (by omega) hbound h)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact hit_two
    · exact hit_five

#print axioms bounded_classification
end OMA.R_oeis_a373348_R1
