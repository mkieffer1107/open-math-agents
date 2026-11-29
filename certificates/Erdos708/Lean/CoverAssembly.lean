import PrimeSiteCover
import ForestCredits

namespace OMA.SemiprimeCover
open Finset

/-- An interval of M positive consecutive sites contains at least M / d
multiples of every positive d. -/
theorem consecutive_supply (start M d : ℕ) (hd : 0 < d) :
    M/d ≤ ((Finset.Icc (start+1) (start+M)).filter (d ∣ ·)).card := by
  let f (i : ℕ) := d*(start/d+(i+1))
  have hmap : Set.MapsTo f (Finset.range (M/d) : Set ℕ)
      ((Finset.Icc (start+1) (start+M)).filter (d ∣ ·)) := by
    intro i hi
    have hi' : i < M/d := Finset.mem_range.mp hi
    have lo := Nat.lt_mul_div_succ start hd
    have low : d*(start/d+1) ≤ f i := Nat.mul_le_mul_left _ (by omega)
    have up : d*(i+1) ≤ M :=
      (Nat.mul_le_mul_left _ (by omega : i+1 ≤ M/d)).trans (Nat.mul_div_le M d)
    have off := Nat.mul_div_le start d
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by dsimp [f]; rw [Nat.mul_add]; omega⟩,
      dvd_mul_right d _⟩
  have inj : Set.InjOn f (Finset.range (M/d) : Set ℕ) := by
    intro i _ j _ eq
    have eq' := Nat.eq_of_mul_eq_mul_left hd eq
    omega
  simpa using Finset.card_le_card_of_injOn f hmap inj

/-- Assigning a forest of pair products to common multiples saves one site per
edge. Each eligible square saves one more, with independent completion for
pairwise coprime bases. `d` is the total demand on each base. -/
theorem cover_from_forest (I P E H : Finset ℕ) (child parent rank site d : ℕ → ℕ)
    (bases : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Nat.Coprime p q) (hH : H ⊆ P)
    (hinj : Set.InjOn child E) (hr : ∀ e ∈ E, rank (parent e) < rank (child e))
    (hP : ∀ e ∈ E, child e ∈ P ∧ parent e ∈ P)
    (assigned : ∀ e ∈ E, site e ∈ I ∧ child e * parent e ∣ site e)
    (room : ∀ p ∈ P, (E.filter (fun e => child e=p ∨ parent e=p)).card +
        (if p ∈ H then 2 else 0) ≤ d p)
    (supply : ∀ p ∈ P, d p - (if p ∈ H then 1 else 0) ≤ (I.filter (p ∣ ·)).card)
    (squares : ∀ p ∈ P, p ∈ H → ∃ w ∈ I, p^2 ∣ w) :
    ∃ B : Finset ℕ, B ⊆ I ∧ (∏ p ∈ P, p^(d p)) ∣ (∏ z ∈ B,z) ∧
      B.card + E.card + H.card ≤ ∑ p ∈ P,d p := by
  classical
  let K := siteCredits E child parent site
  have contained (p) (_hp : p ∈ P) : K p ⊆ I.filter (p ∣ ·) := by
    intro b hb
    rw [show K p = _ from siteCredits_eq_image E child parent site p] at hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨he,hu⟩ := Finset.mem_filter.mp he
    obtain ⟨incl,div⟩ := assigned e he
    refine Finset.mem_filter.mpr ⟨incl,?_⟩
    rcases hu with rfl|rfl
    · exact (dvd_mul_right _ _).trans div
    · exact (dvd_mul_left _ _).trans div
  have space (p) (hp : p ∈ P) : (K p).card+(if p ∈ H then 2 else 0) ≤ d p := by
    rw [show K p = _ from siteCredits_eq_image E child parent site p]
    exact (Nat.add_le_add_right Finset.card_image_le _).trans (room p hp)
  obtain ⟨B,sub,div,card⟩ := cover_of_credits I P H d K bases contained space supply squares
  have initial := forest_savings P E child parent rank site hinj hr hP
  change (P.biUnion K).card + E.card ≤ ∑ p ∈ P,(K p).card at initial
  rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hH] at card
  simp only [Nat.cast_id] at card
  exact ⟨B,sub,div,by omega⟩

/-- Every source multiple in [1,M] can be counted against a multiple in a
shifted interval of length M. -/
theorem source_supply (A : Finset ℕ) (start M p : ℕ) (hp : 0 < p)
    (source : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    (A.filter (p ∣ ·)).card ≤ ((Finset.Icc (start+1) (start+M)).filter (p ∣ ·)).card := by
  have sub : A.filter (p ∣ ·) ⊆ (Finset.range (M+1)).filter (fun a => a≠0 ∧ p∣a) := by
    intro a ha
    obtain ⟨ha,hd⟩ := Finset.mem_filter.mp ha
    obtain ⟨pos,le⟩ := source a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pos.ne',hd⟩
  exact (Finset.card_le_card sub).trans ((Nat.card_multiples' M p).le.trans (consecutive_supply start M p hp))

private theorem find_multiple {d : ℕ} (start M : ℕ) (hd : 0 < d) (le : d ≤ M) :
    ∃ w ∈ Finset.Icc (start+1) (start+M), d ∣ w := by
  have pos := (Nat.div_pos le hd).trans_le (consecutive_supply start M d hd)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp pos
  exact ⟨w,(Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2⟩

/-- A forest of pair products no larger than M, together with the source
counts of the bases, supplies an actual product-cover in every shifted
interval of length M. -/
theorem cover_interval (A P E H : Finset ℕ) (start M : ℕ) (child parent rank d : ℕ → ℕ)
    (source : ∀ a ∈ A, 0 < a ∧ a ≤ M) (positive : ∀ p ∈ P, 0 < p)
    (coprime : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Nat.Coprime p q)
    (factors : (∏ a ∈ A,a) = ∏ p ∈ P,p^(d p))
    (hinj : Set.InjOn child E) (hr : ∀ e ∈ E, rank (parent e) < rank (child e))
    (hP : ∀ e ∈ E, child e ∈ P ∧ parent e ∈ P)
    (pairs : ∀ e ∈ E, child e * parent e ≤ M) (hH : H ⊆ P)
    (room : ∀ p ∈ P, (E.filter (fun e => child e=p ∨ parent e=p)).card +
        (if p ∈ H then 2 else 0) ≤ d p)
    (demand : ∀ p ∈ P, d p - (if p ∈ H then 1 else 0) ≤ (A.filter (p ∣ ·)).card)
    (small : ∀ p ∈ H, p^2 ≤ M) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc (start+1) (start+M) ∧ (∏ a ∈ A,a) ∣ (∏ z ∈ B,z) ∧
      B.card + E.card + H.card ≤ ∑ p ∈ P,d p := by
  classical
  have edge (e) (he : e ∈ E) := find_multiple start M
    (Nat.mul_pos (positive _ (hP e he).1) (positive _ (hP e he).2)) (pairs e he)
  choose atEdge inside divides using edge
  let site e := if he : e ∈ E then atEdge e he else 0
  have chosen (e) (he : e ∈ E) : site e ∈ Finset.Icc (start+1) (start+M) ∧
      child e * parent e ∣ site e := by simpa [site,he] using And.intro (inside e he) (divides e he)
  rw [factors]
  apply cover_from_forest _ P E H child parent rank site d coprime hH hinj hr hP chosen room
  · exact fun p hp => (demand p hp).trans (source_supply A start M p (positive p hp) source)
  · exact fun p hp h => find_multiple start M (pow_pos (positive p hp) 2) (small p h)

end OMA.SemiprimeCover
#print axioms OMA.SemiprimeCover.consecutive_supply
#print axioms OMA.SemiprimeCover.cover_from_forest

#print axioms OMA.SemiprimeCover.cover_interval
