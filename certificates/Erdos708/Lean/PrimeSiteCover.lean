import Mathlib

/-!
Completion of an interval product-cover for pairwise coprime integer bases. A site that serves two
different primes can be reused. At a chosen square divisor a single site
serves two copies of the same prime. Forest or star-forest assignments can
supply the initial site sets in `cover_of_credits`.
-/
namespace OMA.SemiprimeCover
open Finset

private theorem ordinary {p : ℕ} {b : Finset ℕ} (h : ∀ z ∈ b, p ∣ z) :
    p^b.card ∣ ∏ z ∈ b,z := by
  simpa using (Finset.prod_dvd_prod_of_dvd (s:=b) (fun _ => p) id h)

private theorem with_square {p w : ℕ} {b : Finset ℕ} (hw : w ∈ b)
    (hs : p^2 ∣ w) (h : ∀ z ∈ b, p ∣ z) : p^(b.card+1) ∣ ∏ z ∈ b,z := by
  have he : (b.erase w).card + 2 = b.card+1 := by
    have := Finset.card_erase_add_one hw
    omega
  rw [←he, pow_add, ←Finset.prod_erase_mul b (fun z => z) hw]
  exact Nat.mul_dvd_mul (ordinary fun z hz => h z (Finset.mem_of_mem_erase hz)) hs

private theorem for_one_prime (I K : Finset ℕ) (p d : ℕ) (save : Prop) [Decidable save]
    (hk : K ⊆ I.filter (p ∣ ·))
    (hspace : K.card + (if save then 2 else 0) ≤ d)
    (hcount : d - (if save then 1 else 0) ≤ (I.filter (p ∣ ·)).card)
    (hsquare : save → ∃ w ∈ I, p^2 ∣ w) :
    ∃ W : Finset ℕ, K ⊆ W ∧ W ⊆ I ∧ W.card + (if save then 1 else 0) = d ∧
      p^d ∣ ∏ z ∈ W,z := by
  classical
  by_cases hs : save
  · simp only [if_pos hs] at *
    obtain ⟨w,hw,hp⟩ := hsquare hs
    have hd : p ∣ w := (dvd_pow_self p (by decide : 2≠0)).trans hp
    have incl : insert w K ⊆ I.filter (p ∣ ·) := Finset.insert_subset (Finset.mem_filter.mpr ⟨hw,hd⟩) hk
    have hl : (insert w K).card ≤ d-1 := by have := Finset.card_insert_le w K; omega
    obtain ⟨W,hKW,hWI,hn⟩ := Finset.exists_subsuperset_card_eq incl hl hcount
    have he : W.card+1=d := by omega
    refine ⟨W,(Finset.subset_insert _ _).trans hKW,hWI.trans (Finset.filter_subset _ _),he,?_⟩
    rw [←he]
    exact with_square (hKW (Finset.mem_insert_self _ _)) hp (fun z hz => (Finset.mem_filter.mp (hWI hz)).2)
  · simp only [if_neg hs,Nat.add_zero,Nat.sub_zero] at *
    obtain ⟨W,hKW,hWI,hn⟩ := Finset.exists_subsuperset_card_eq hk hspace hcount
    refine ⟨W,hKW,hWI.trans (Finset.filter_subset _ _),hn,?_⟩
    rw [←hn]
    exact ordinary fun z hz => (Finset.mem_filter.mp (hWI hz)).2

private theorem coprime_product_dvd {P : Finset ℕ} {d : ℕ → ℕ} {z : ℕ}
    (cop : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Nat.Coprime p q) (h : ∀ p ∈ P, p^(d p) ∣ z) :
    (∏ p ∈ P, p^(d p)) ∣ z := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hP ih =>
    rw [Finset.prod_insert hP]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (h p (Finset.mem_insert_self _ _))
      (ih (fun r hr q hq => cop r (Finset.mem_insert_of_mem hr) q (Finset.mem_insert_of_mem hq))
        (fun q hq => h q (Finset.mem_insert_of_mem hq)))
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (cop p (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq) (fun eq => hP (eq ▸ hq))).pow _ _

/-- Complete partially assigned pairwise coprime bases with ordinary and square multiples.
`K p` lists the initially credited sites for `p`. `H` lists primes for which
one square site is guaranteed. The union of the initial sites may be much
smaller than the sum of their individual cardinalities.
-/
theorem cover_of_credits (I P H : Finset ℕ) (d : ℕ → ℕ) (K : ℕ → Finset ℕ)
    (coprime : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Nat.Coprime p q)
    (contained : ∀ p ∈ P, K p ⊆ I.filter (p ∣ ·))
    (space : ∀ p ∈ P, (K p).card + (if p ∈ H then 2 else 0) ≤ d p)
    (supply : ∀ p ∈ P, d p - (if p ∈ H then 1 else 0) ≤ (I.filter (p ∣ ·)).card)
    (squares : ∀ p ∈ P, p ∈ H → ∃ w ∈ I, p^2 ∣ w) :
    ∃ B : Finset ℕ, B ⊆ I ∧ (∏ p ∈ P, p^(d p)) ∣ (∏ z ∈ B,z) ∧
      B.card + (∑ p ∈ P, ((K p).card + (if p ∈ H then 1 else 0))) ≤
        (P.biUnion K).card + ∑ p ∈ P,d p := by
  classical
  have ex (p) (hp : p ∈ P) := for_one_prime I (K p) p (d p) (p ∈ H)
    (contained p hp) (space p hp) (supply p hp) (squares p hp)
  choose W hKW hWI hcard hpay using ex
  let V (p : ℕ) := if hp : p ∈ P then W p hp else ∅
  have hV (p) (hp : p ∈ P) : V p = W p hp := by simp [V,hp]
  let B := P.biUnion V
  have sub (p) (hp : p ∈ P) : V p ⊆ B := Finset.subset_biUnion_of_mem V hp
  have size (p) (hp : p ∈ P) :
      (V p \ K p).card + ((K p).card + (if p ∈ H then 1 else 0)) = d p := by
    rw [hV p hp, ←Nat.add_assoc,Finset.card_sdiff_add_card_eq_card (hKW p hp),hcard p hp]
  have left : B ⊆ (P.biUnion K) ∪ (P.biUnion (fun p => V p \ K p)) := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp hz
    by_cases hk : z ∈ K p
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hp,hk⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_sdiff.mpr ⟨hz,hk⟩⟩)
  refine ⟨B,?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp hz
    rw [hV p hp] at hz
    exact hWI p hp hz
  · apply coprime_product_dvd coprime
    intro p hp
    apply (hpay p hp).trans
    have inc := sub p hp
    rw [hV p hp] at inc
    exact Finset.prod_dvd_prod_of_subset _ _ id inc
  · have bound := (Finset.card_le_card left).trans (Finset.card_union_le _ _)
    have b' := bound.trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    calc
      _ ≤ ((P.biUnion K).card + ∑ p ∈ P, (V p \ K p).card) +
          ∑ p ∈ P, ((K p).card + if p ∈ H then 1 else 0) := Nat.add_le_add_right b' _
      _ = _ := by
        rw [Nat.add_assoc, ←Finset.sum_add_distrib]
        exact congrArg (fun t => (P.biUnion K).card + t) (Finset.sum_congr rfl size)

end OMA.SemiprimeCover
#print axioms OMA.SemiprimeCover.cover_of_credits
