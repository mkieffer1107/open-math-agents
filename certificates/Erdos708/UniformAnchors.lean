import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! Layer credits for simultaneous anchors in an interval product cover. -/

namespace OMA.UniformAnchors

open Finset

section FreshLayers

variable {α β γ : Type*} [LinearOrder α] [DecidableEq β] [DecidableEq γ]

/-- An ordered family with a fresh layer at each anchor gains one layer per anchor
after the first. The bound holds on every nonempty subfamily. -/
theorem layer_union_bound (E : Finset α) (layers : α → Finset β) (fresh : α → β)
    (k : ℕ) (hsize : ∀ e ∈ E, k ≤ (layers e).card)
    (hmem : ∀ e ∈ E, fresh e ∈ layers e)
    (hnew : ∀ e ∈ E, ∀ f ∈ E, e < f → fresh f ∉ layers e)
    {F : Finset α} (hF : F ⊆ E) (hn : F.Nonempty) :
    F.card + (k - 1) ≤ (F.biUnion layers).card := by
  obtain ⟨e, he, hmin⟩ := F.exists_min_image id hn
  let R := F.erase e
  have subR : R ⊆ F := Finset.erase_subset _ _
  have inj : Set.InjOn fresh R := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hnew a (hF (subR ha)) b (hF (subR hb)) h
        (hab ▸ hmem a (hF (subR ha)))
    · exact hnew b (hF (subR hb)) a (hF (subR ha)) h
        (hab.symm ▸ hmem b (hF (subR hb)))
  have disjoint : Disjoint (layers e) (R.image fresh) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hne, hmemF⟩ := Finset.mem_erase.mp hf
    exact hnew e (hF he) f (hF hmemF) (lt_of_le_of_ne (hmin f hmemF) hne.symm) hx
  have inc : layers e ∪ R.image fresh ⊆ F.biUnion layers := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_biUnion.mpr ⟨e, he, hx⟩
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨f, subR hf, hmem f (hF (subR hf))⟩
  have count := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint disjoint, Finset.card_image_of_injOn inj] at count
  have remaining : R.card + 1 = F.card := Finset.card_erase_add_one he
  have first := hsize e (hF he)
  have first_nonempty : 0 < (layers e).card := Finset.card_pos.mpr ⟨fresh e, hmem e (hF he)⟩
  omega

/-- The credited layers at a site are the union of the layers of its anchors. -/
def layersAt (E : Finset α) (layers : α → Finset β) (site : α → γ) (b : γ) : Finset β :=
  (E.filter fun e => site e = b).biUnion layers

/-- If anchors have fresh layers, their credits exceed the ordinary per-site
capacity `k - 1` by at least the number of anchors. No restriction on collisions
between anchor sites is required. -/
theorem anchor_savings (E : Finset α) (layers : α → Finset β) (fresh : α → β)
    (site : α → γ) (k : ℕ) (hsize : ∀ e ∈ E, k ≤ (layers e).card)
    (hmem : ∀ e ∈ E, fresh e ∈ layers e)
    (hnew : ∀ e ∈ E, ∀ f ∈ E, e < f → fresh f ∉ layers e) :
    E.card + (E.image site).card * (k - 1) ≤
      ∑ b ∈ E.image site, (layersAt E layers site b).card := by
  have partition : E.card = ∑ b ∈ E.image site, (E.filter fun e => site e = b).card :=
    Finset.card_eq_sum_card_fiberwise (fun e he => Finset.mem_image_of_mem site he)
  calc
    _ = ∑ b ∈ E.image site, ((E.filter fun e => site e = b).card + (k - 1)) := by
      rw [Finset.sum_add_distrib, ← partition]
      simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨e, he, hs⟩ := Finset.mem_image.mp hb
      have hf := Finset.filter_subset (fun e => site e = b) E
      exact layer_union_bound E layers fresh k hsize hmem hnew hf
        ⟨e, Finset.mem_filter.mpr ⟨he, hs⟩⟩

end FreshLayers

section PairPlacement

/-- `pool` lists `n` distinct multiples of `d` in the `m` consecutive positive
integers immediately after `a`, provided `d * n ≤ m`. -/
private def pool (a d n : ℕ) : Finset ℕ :=
  (Finset.range n).image fun i => d * (a / d + 1 + i)

private theorem pool_card (a d n : ℕ) (hd : 0 < d) : (pool a d n).card = n := by
  unfold pool
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro x _ y _ h
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have lt : a / d + 1 + x < a / d + 1 + y := by omega
    exact ((Nat.mul_lt_mul_left hd).mpr lt).ne.elim h
  · exact hxy
  · have lt : a / d + 1 + y < a / d + 1 + x := by omega
    exact ((Nat.mul_lt_mul_left hd).mpr lt).ne.elim h.symm

private theorem pool_spec {a d n m x : ℕ} (hd : 0 < d) (hn : d * n ≤ m)
    (hx : x ∈ pool a d n) : x ∈ Finset.Ico (a + 1) (a + m + 1) ∧ d ∣ x := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' := Finset.mem_range.mp hi
  have low : d * (a / d + 1) ≤ d * (a / d + 1 + i) :=
    Nat.mul_le_mul_left d (by omega)
  have high : d * (a / d + 1 + i) ≤ d * (a / d) + d * n := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left d (by omega)
  have split := Nat.mod_add_div a d
  have rem := Nat.mod_lt a hd
  rw [Nat.mul_add, Nat.mul_one] at low
  exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, dvd_mul_right _ _⟩

private theorem choose_free {I T : Finset ℕ} {d N : ℕ}
    (supply : N ≤ (I.filter (d ∣ ·)).card) (space : T.card < N) :
    ∃ b ∈ I, b ∉ T ∧ d ∣ b := by
  by_contra h
  have inc : I.filter (d ∣ ·) ⊆ T := by
    intro b hb
    by_contra ht
    exact h ⟨b, (Finset.mem_filter.mp hb).1, ht, (Finset.mem_filter.mp hb).2⟩
  exact (not_lt_of_ge (supply.trans (Finset.card_le_card inc))) space

/-- Once an interval supplies `N` sites for every pair of support primes,
at most `2 * (N - T.card)` unpaid occurrences can be packed into new sites.
The sites already occupied by anchors are `T`. -/
theorem place_pairs (I T P : Finset ℕ) (N : ℕ) (atoms : List ℕ)
    (supported : ∀ p ∈ atoms, p ∈ P)
    (supply : ∀ p ∈ P, ∀ q ∈ P, N ≤ (I.filter (p * q ∣ ·)).card)
    (occupied : T.card ≤ N) (space : atoms.length ≤ 2 * (N - T.card)) :
    ∃ S : Finset ℕ, S ⊆ I ∧ Disjoint S T ∧ S.card + T.card ≤ N ∧
      atoms.prod ∣ ∏ b ∈ S, b := by
  match atoms with
  | [] => exact ⟨∅, Finset.empty_subset _, by simp, by simpa using occupied, by simp⟩
  | [p] =>
    have hp := supported p (by simp)
    have lt : T.card < N := by simp at space; omega
    obtain ⟨b, hb, hnew, hdiv⟩ := choose_free (T := T) (supply p hp p hp) lt
    refine ⟨{b}, Finset.singleton_subset_iff.mpr hb, by simpa using hnew, ?_, ?_⟩
    · simp only [Finset.card_singleton]
      omega
    · simpa using (dvd_mul_right p p).trans hdiv
  | p :: q :: rest =>
    have hp := supported p (by simp)
    have hq := supported q (by simp)
    have lt : T.card < N := by simp at space; omega
    obtain ⟨b, hb, hnew, hdiv⟩ := choose_free (T := T) (supply p hp q hq) lt
    have tsize : (insert b T).card = T.card + 1 := Finset.card_insert_of_notMem hnew
    obtain ⟨S, hSI, hST, hsize, hpay⟩ :=
      place_pairs I (insert b T) P N rest (fun p hp => supported p (by simp [hp])) supply
        (by rw [tsize]; omega) (by simp at space; rw [tsize]; omega)
    have hbS : b ∉ S := fun hs => Finset.disjoint_left.mp hST hs (Finset.mem_insert_self _ _)
    refine ⟨insert b S, Finset.insert_subset hb hSI, ?_, ?_, ?_⟩
    · refine Finset.disjoint_left.mpr ?_
      intro c hc ht
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hnew ht
      · exact Finset.disjoint_left.mp hST hc (Finset.mem_insert_of_mem ht)
    · rw [Finset.card_insert_of_notMem hbS]
      omega
    · rw [Finset.prod_insert hbS]
      simpa [List.prod_cons, mul_assoc] using Nat.mul_dvd_mul hdiv hpay
termination_by atoms.length

end PairPlacement

section Completion

private theorem atoms_of_demands (P : Finset ℕ) (d : ℕ → ℕ) :
    ∃ atoms : List ℕ, (∀ p ∈ atoms, p ∈ P) ∧ atoms.length = ∑ p ∈ P, d p ∧
      atoms.prod = ∏ p ∈ P, p ^ d p := by
  induction P using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | @insert p P hp ih =>
    obtain ⟨atoms, hs, hl, hd⟩ := ih
    refine ⟨List.replicate (d p) p ++ atoms, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with fresh | old
      · have eq := List.eq_of_mem_replicate fresh
        simp [eq]
      · exact Finset.mem_insert_of_mem (hs q old)
    · simp [Finset.sum_insert hp, hl]
    · simp [Finset.prod_insert hp, hd]

private theorem powers_dvd {P : Finset ℕ} {d : ℕ → ℕ} {m : ℕ}
    (coprime : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Nat.Coprime p q)
    (pay : ∀ p ∈ P, p ^ d p ∣ m) : (∏ p ∈ P, p ^ d p) ∣ m := by
  have coprime_prod (n : ℕ) (U : Finset ℕ) (h : ∀ q ∈ U, Nat.Coprime n (q ^ d q)) :
      Nat.Coprime n (∏ q ∈ U, q ^ d q) := by
    rw [Nat.coprime_comm]
    induction U using Finset.induction_on with
    | empty => simp
    | @insert p U hp ih =>
      rw [Finset.prod_insert hp, Nat.coprime_mul_iff_left]
      exact ⟨(h p (Finset.mem_insert_self _ _)).symm,
        ih (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp]
    have co : Nat.Coprime (p ^ d p) (∏ q ∈ P, q ^ d q) := by
      apply coprime_prod
      intro q hq
      exact (coprime p (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq)
        (fun eq => hp (eq ▸ hq))).pow _ _
    exact co.mul_dvd_of_dvd_of_dvd (pay p (Finset.mem_insert_self _ _))
      (ih (fun r hr q hq => coprime r (Finset.mem_insert_of_mem hr) q (Finset.mem_insert_of_mem hq))
        (fun q hq => pay q (Finset.mem_insert_of_mem hq)))

/-- Integrate anchor credits and pair packets. An anchor site earns `v b p`
occurrences of `p`; each pair packet earns two further occurrences. -/
theorem cover_with_pair_packets (I T P : Finset ℕ) (N : ℕ) (d : ℕ → ℕ) (v : ℕ → ℕ → ℕ)
    (hT : T ⊆ I) (occupied : T.card ≤ N)
    (coprime : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Nat.Coprime p q)
    (credit : ∀ p ∈ P, (∑ b ∈ T, v b p) ≤ d p)
    (pay : ∀ b ∈ T, ∀ p ∈ P, p ^ v b p ∣ b)
    (supply : ∀ p ∈ P, ∀ q ∈ P, N ≤ (I.filter (p * q ∣ ·)).card)
    (budget : (∑ p ∈ P, d p) ≤ (∑ p ∈ P, ∑ b ∈ T, v b p) + 2 * (N - T.card)) :
    ∃ B : Finset ℕ, B ⊆ I ∧ B.card ≤ N ∧ (∏ p ∈ P, p ^ d p) ∣ ∏ b ∈ B, b := by
  let c (p : ℕ) := ∑ b ∈ T, v b p
  let rem (p : ℕ) := d p - c p
  have tally (p) (hp : p ∈ P) : d p = c p + rem p := by
    exact (Nat.add_sub_of_le (credit p hp)).symm
  have total : (∑ p ∈ P, d p) = (∑ p ∈ P, c p) + (∑ p ∈ P, rem p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl tally
  obtain ⟨atoms, hats, hlen, hprod⟩ := atoms_of_demands P rem
  have capacity : atoms.length ≤ 2 * (N - T.card) := by
    rw [hlen]
    change (∑ p ∈ P, d p) ≤ (∑ p ∈ P, c p) + 2 * (N - T.card) at budget
    omega
  obtain ⟨S, hSI, hST, hcap, hS⟩ := place_pairs I T P N atoms hats supply occupied capacity
  have hPay : (∏ p ∈ P, p ^ c p) ∣ ∏ b ∈ T, b := by
    apply powers_dvd coprime
    intro p hp
    have expand : ∀ U : Finset ℕ, p ^ (∑ b ∈ U, v b p) = ∏ b ∈ U, p ^ v b p := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | @insert b U hb ih => simp [Finset.sum_insert hb, Finset.prod_insert hb, pow_add, ih]
    change p ^ (∑ b ∈ T, v b p) ∣ ∏ b ∈ T, b
    rw [expand T]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun b hb => pay b hb p hp)
  have target : (∏ p ∈ P, p ^ d p) = (∏ p ∈ P, p ^ c p) * (∏ p ∈ P, p ^ rem p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => by rw [tally p hp, pow_add])
  refine ⟨T ∪ S, Finset.union_subset hT hSI, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hST.symm]
    omega
  · rw [target, Finset.prod_union hST.symm, ← hprod]
    exact Nat.mul_dvd_mul hPay hS

end Completion

section PrimeLayers

private def countLayers (L : Finset (ℕ × ℕ)) (p : ℕ) : ℕ :=
  (L.filter fun t => t.1 = p).card

private theorem sum_credits (P T : Finset ℕ) (C : ℕ → Finset (ℕ × ℕ))
    (hs : ∀ b ∈ T, ∀ t ∈ C b, t.1 ∈ P) :
    (∑ b ∈ T, (C b).card) = ∑ p ∈ P, ∑ b ∈ T, countLayers (C b) p := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b hb =>
    Finset.card_eq_sum_card_fiberwise (hs b hb)

private theorem total_credits_le {α : Type*} [LinearOrder α] (E : Finset α)
    (layers : α → Finset (ℕ × ℕ)) (site : α → ℕ) (p : ℕ) :
    (∑ b ∈ E.image site, countLayers (layersAt E layers site b) p) ≤
      ∑ e ∈ E, countLayers (layers e) p := by
  have filter_union (b : ℕ) :
      ((layersAt E layers site b).filter fun t => t.1 = p) =
        (E.filter fun e => site e = b).biUnion fun e => (layers e).filter fun t => t.1 = p := by
    ext t
    simp only [layersAt, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨e, he, ht⟩, hp⟩
      exact ⟨e, he, ht, hp⟩
    · rintro ⟨e, he, ht, hp⟩
      exact ⟨⟨e, he, ht⟩, hp⟩
  calc
    _ ≤ ∑ b ∈ E.image site, ∑ e ∈ E.filter (fun e => site e = b), countLayers (layers e) p := by
      apply Finset.sum_le_sum
      intro b _
      rw [countLayers, filter_union]
      exact Finset.card_biUnion_le
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_image_of_mem site he) _

private theorem credit_divides (L : Finset (ℕ × ℕ)) {b p : ℕ} (hb : b ≠ 0) (hp : p.Prime)
    (hdvd : ∀ t ∈ L, t.1 = p → p ^ (t.2 + 1) ∣ b) : p ^ countLayers L p ∣ b := by
  let F := L.filter fun t => t.1 = p
  have inj : Set.InjOn (fun t : ℕ × ℕ => t.2) (F : Set (ℕ × ℕ)) := by
    intro t ht u hu h
    have a := (Finset.mem_filter.mp ht).2
    have c := (Finset.mem_filter.mp hu).2
    exact Prod.ext (a.trans c.symm) h
  have sub : F.image Prod.snd ⊆ Finset.range (b.factorization p) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ht, heq⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_range.mpr ((hp.pow_dvd_iff_le_factorization hb).mp (hdvd t ht heq))
  apply (hp.pow_dvd_iff_le_factorization hb).mpr
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj, Finset.card_range] at h
  exact h

end PrimeLayers

section SquarefreeTriples

def lower : Finset ℕ := {1009, 1013, 1019, 1021, 1031}
def upper : Finset ℕ := {1091, 1093, 1097, 1103}
def support := lower ∪ upper
def source : Finset ℕ := support.biUnion fun p => support.biUnion fun q =>
  ((support.filter fun r => p ∈ lower ∧ p < q ∧ q < r).image fun r => p * q * r)
def length : ℕ := 1247500721

private def demand (p : ℕ) : ℕ := if p ∈ lower then 28 else 25
private def E : Finset (Fin 21) := Finset.univ

private def anchorData : Array (ℕ × ℕ) := #[
  (1009, 3), (1013, 1), (1013, 2), (1013, 3), (1019, 1), (1019, 2), (1019, 3),
  (1021, 1), (1021, 2), (1021, 3), (1031, 1), (1031, 2), (1031, 3),
  (1091, 1), (1091, 2), (1093, 1), (1093, 2), (1097, 1), (1097, 2), (1103, 1), (1103, 2)]

private def data (e : Fin 21) : ℕ × ℕ := anchorData[e.val]!

private def value (e : Fin 21) : ℕ := 1009 ^ (3 - (data e).2) * (data e).1 ^ (data e).2

private def layer (e : Fin 21) : Finset (ℕ × ℕ) :=
  ((Finset.range (3 - (data e).2)).image fun i => (1009, i)) ∪
    ((Finset.range (data e).2).image fun i => ((data e).1, i))

private def fresh (e : Fin 21) : ℕ × ℕ := ((data e).1, (data e).2 - 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_spec : source.card = 80 ∧ source.max' (by decide) = length := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem data_checks :
    (∀ e ∈ E, 3 ≤ (layer e).card ∧ fresh e ∈ layer e ∧ 0 < value e ∧ value e ≤ length ∧
      ∀ t ∈ layer e, t.1 ∈ support ∧ t.1 ^ (t.2 + 1) ∣ value e) ∧
    (∀ e ∈ E, ∀ f ∈ E, e < f → fresh f ∉ layer e) ∧
    (∀ p ∈ support, p.Prime ∧ (∑ e ∈ E, countLayers (layer e) p) ≤ demand p ∧
      ∀ q ∈ support, (p * q) * 110 ≤ length) ∧
    (∑ p ∈ support, demand p) = 240 ∧
    (∏ a ∈ source, a) = ∏ p ∈ support, p ^ demand p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- All positive shifts of the interval in the 80-input squarefree example
admit a cover with at most 110 sites. -/
theorem squarefree_upper_all_positive (a : ℕ) :
    ∃ B : Finset ℕ, B ⊆ Finset.Ico (a + 1) (a + length + 1) ∧ B.card ≤ 110 ∧
      (∏ x ∈ source, x) ∣ ∏ b ∈ B, b := by
  classical
  obtain ⟨each, hfresh, primes, hmass, heq⟩ := data_checks
  let I := Finset.Ico (a + 1) (a + length + 1)
  have ex (e : Fin 21) (he : e ∈ E) : ∃ b ∈ I, value e ∣ b := by
    obtain ⟨_, _, hp, hb, _⟩ := each e he
    have hc := pool_card a (value e) 1 hp
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < (pool a (value e) 1).card)
    exact ⟨b, pool_spec hp (by simpa using hb) hb'⟩
  choose g hg hdiv using ex
  let site (e : Fin 21) := if he : e ∈ E then g e he else 0
  let T := E.image site
  let C := layersAt E layer site
  have at_site (e : Fin 21) (he : e ∈ E) : site e ∈ I ∧ value e ∣ site e := by
    simpa [site, he] using And.intro (hg e he) (hdiv e he)
  have hT : T ⊆ I := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
    exact (at_site e he).1
  have from_layer {b : ℕ} {t : ℕ × ℕ} (ht : t ∈ C b) :
      t.1 ∈ support ∧ t.1 ^ (t.2 + 1) ∣ b := by
    change t ∈ (E.filter fun e => site e = b).biUnion layer at ht
    obtain ⟨e, he, hs⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨he, hb⟩ := Finset.mem_filter.mp he
    have prop := (each e he).2.2.2.2 t hs
    exact ⟨prop.1, prop.2.trans (hb ▸ (at_site e he).2)⟩
  have occupied : T.card ≤ 110 := by
    have ht : T.card ≤ E.card := Finset.card_image_le
    have hE : E.card = 21 := by decide +kernel
    omega
  have budget : 240 ≤ (∑ p ∈ support, ∑ b ∈ T, countLayers (C b) p) + 2 * (110 - T.card) := by
    have h := anchor_savings E layer fresh site 3 (fun e he => (each e he).1)
      (fun e he => (each e he).2.1) hfresh
    change E.card + T.card * 2 ≤ ∑ b ∈ T, (C b).card at h
    have hE : E.card = 21 := by decide +kernel
    rw [sum_credits support T C (fun b _ _ ht => (from_layer ht).1)] at h
    omega
  rw [heq]
  apply cover_with_pair_packets I T support 110 demand (fun b p => countLayers (C b) p)
    hT occupied
  · intro p hp q hq hne
    exact (primes p hp).1.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq
      (primes p hp).1 (primes q hq).1).mp hd))
  · intro p hp
    exact (total_credits_le E layer site p).trans (primes p hp).2.1
  · intro b hb p hp
    have bnz : b ≠ 0 := by
      have low := (Finset.mem_Ico.mp (hT hb)).1
      omega
    apply credit_divides (C b) bnz (primes p hp).1
    intro t ht eq
    rw [← eq]
    exact (from_layer ht).2
  · intro p hp q hq
    have pos := Nat.mul_pos (primes p hp).1.pos (primes q hq).1.pos
    have cap := (primes p hp).2.2 q hq
    have inc : pool a (p * q) 110 ⊆ I.filter (p * q ∣ ·) :=
      fun _ h => Finset.mem_filter.mpr (pool_spec pos cap h)
    rw [← pool_card a (p * q) 110 pos]
    exact Finset.card_le_card inc
  · rw [hmass]
    exact budget

/-- All shifts of the interval, including those containing negative integers,
admit a cover of the 80 squarefree triple products using at most 110 sites. -/
theorem squarefree_upper_all_shifts (a : ℤ) :
    ∃ B : Finset ℤ, (∀ b ∈ B, a ≤ b ∧ b < a + (length : ℤ)) ∧ B.card ≤ 110 ∧
      ((∏ x ∈ source, x : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  have lift_cover (u : ℕ) (f : ℕ → ℤ) (inj : Function.Injective f)
      (inside : ∀ b ∈ Finset.Ico (u + 1) (u + length + 1), a ≤ f b ∧ f b < a + (length : ℤ))
      (divides : ∀ b : ℕ, (b : ℤ) ∣ f b) :
      ∃ B : Finset ℤ, (∀ b ∈ B, a ≤ b ∧ b < a + (length : ℤ)) ∧ B.card ≤ 110 ∧
        ((∏ x ∈ source, x : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
    obtain ⟨B, hB, hcard, hdiv⟩ := squarefree_upper_all_positive u
    refine ⟨B.image f, ?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
      exact inside c (hB hc)
    · exact Finset.card_image_le.trans hcard
    · rw [Finset.prod_image inj.injOn]
      have hc : ((∏ x ∈ source, x : ℕ) : ℤ) ∣ ((∏ b ∈ B, b : ℕ) : ℤ) := by
        obtain ⟨q, hq⟩ := hdiv
        refine ⟨(q : ℤ), ?_⟩
        rw [← Nat.cast_mul, ← hq]
      have eq : ((∏ b ∈ B, b : ℕ) : ℤ) = ∏ b ∈ B, (b : ℤ) := by simp only [Nat.cast_prod]
      rw [eq] at hc
      exact hc.trans (Finset.prod_dvd_prod_of_dvd _ _ (fun b _ => divides b))
  by_cases ha : 0 < a
  · let u := (a - 1).toNat
    have ueq : (u : ℤ) = a - 1 := Int.toNat_of_nonneg (by omega)
    apply lift_cover u (fun b => (b : ℤ)) (fun _ _ h => Int.ofNat.inj h) _ (fun b => dvd_rfl)
    intro b hb
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hb
    have low : (u : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast h₁
    have high : (b : ℤ) < (u : ℤ) + (length : ℤ) + 1 := by exact_mod_cast h₂
    exact ⟨by omega, by omega⟩
  · by_cases hend : 0 < a + (length : ℤ)
    · refine ⟨{0}, ?_, by simp, by simp⟩
      intro b hb
      have eq : b = 0 := Finset.mem_singleton.mp hb
      subst b
      exact ⟨by omega, hend⟩
    · let u := (-a - (length : ℤ)).toNat
      have ueq : (u : ℤ) = -a - (length : ℤ) := Int.toNat_of_nonneg (by omega)
      apply lift_cover u (fun b => -(b : ℤ)) (fun _ _ h => Int.ofNat.inj (neg_injective h)) _
        (fun b => dvd_neg.mpr dvd_rfl)
      intro b hb
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hb
      have low : (u : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast h₁
      have high : (b : ℤ) < (u : ℤ) + (length : ℤ) + 1 := by exact_mod_cast h₂
      exact ⟨by omega, by omega⟩

end SquarefreeTriples

end OMA.UniformAnchors

#print axioms OMA.UniformAnchors.anchor_savings
#print axioms OMA.UniformAnchors.place_pairs
#print axioms OMA.UniformAnchors.cover_with_pair_packets
#print axioms OMA.UniformAnchors.squarefree_upper_all_positive
#print axioms OMA.UniformAnchors.squarefree_upper_all_shifts
