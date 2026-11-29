import Mathlib

/-! The combinatorial interpretation proposed by Geoffrey Critzer in OEIS
A117414 on April 26, 2023. The binomial-moment hypothesis below is precisely
the cardinality identity given by the marked-component bijection. -/

namespace A117414

open Finset Polynomial

abbrev Perm (n : ℕ) := Equiv.Perm (Fin (2 * n))

/-- Positions are zero-based; at even positions the next comparison is an ascent. -/
def UpDown {n : ℕ} (w : Perm n) : Prop :=
  ∀ i j : Fin (2 * n), i.val + 1 = j.val →
    if i.val % 2 = 0 then w i < w j else w j < w i

def pairs {n : ℕ} (w : Perm n) : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin n =>
    ((w ⟨2 * i.val, by omega⟩).val, (w ⟨2 * i.val + 1, by omega⟩).val)

abbrev Stroke := ℕ × ℕ
def ValidWord (w : List Stroke) : Prop :=
  (∀ p ∈ w, p.1 < p.2) ∧ w.IsChain (fun a b => b.1 < a.2)
def letters : List Stroke → Multiset ℕ
  | [] => 0
  | a :: d => {a.1} + {a.2} + letters d
end A117414
namespace A117414

open Finset

/-- Alternating stroke words supported on exactly the specified labels. -/
def WordOn (S : Finset ℕ) := {w : List Stroke // ValidWord w ∧ letters w = S.val}

def strokeLabels : List Stroke → List ℕ
  | [] => []
  | p :: ps => p.1 :: p.2 :: strokeLabels ps

theorem coe_strokeLabels (w : List Stroke) : (strokeLabels w : Multiset ℕ) = letters w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change p.1 ::ₘ p.2 ::ₘ (strokeLabels w:Multiset ℕ) = ({p.1}+{p.2})+letters w
    rw [ih,add_assoc,Multiset.singleton_add,Multiset.singleton_add]

theorem length_strokeLabels (w : List Stroke) : (strokeLabels w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons p w ih => simp [strokeLabels,ih]; omega

theorem strokeLabels_injective : Function.Injective strokeLabels := by
  intro u
  induction u with
  | nil => intro v h; cases v <;> simp_all [strokeLabels]
  | cons p u ih =>
    intro v h
    cases v with
    | nil => simp [strokeLabels] at h
    | cons q v =>
      simp only [strokeLabels,List.cons.injEq] at h
      rw [Prod.ext h.1 h.2.1,ih h.2.2]

private theorem stroke_even (w : List Stroke) (i : ℕ) (hi : i<w.length) :
    (strokeLabels w)[2*i]'(by rw [length_strokeLabels]; omega) = w[i].1 := by
  induction w generalizing i with
  | nil => simp at hi
  | cons p w ih =>
    cases i with
    | zero => rfl
    | succ i => simpa only [strokeLabels,Nat.mul_succ,List.getElem_cons_succ] using ih i (by simpa using hi)

private theorem stroke_odd (w : List Stroke) (i : ℕ) (hi : i<w.length) :
    (strokeLabels w)[2*i+1]'(by rw [length_strokeLabels]; omega) = w[i].2 := by
  induction w generalizing i with
  | nil => simp at hi
  | cons p w ih =>
    cases i with
    | zero => rfl
    | succ i => simpa only [strokeLabels,Nat.mul_succ,List.getElem_cons_succ] using ih i (by simpa using hi)

private def pairedFn {n : ℕ} (f : Fin (2*n)→ℕ) : List Stroke :=
  List.ofFn fun i : Fin n => (f ⟨2*i,by omega⟩, f ⟨2*i+1,by omega⟩)

private theorem strokeLabels_pairedFn {n : ℕ} (f : Fin (2*n)→ℕ) :
    strokeLabels (pairedFn f) = List.ofFn f := by
  apply List.ext_getElem
  · simp [length_strokeLabels,pairedFn]
  · intro i hi hj
    have ib : i<2*n := by simpa using hj
    let j := i/2
    have jb : j<n := by dsimp [j]; omega
    have jlen : j < (pairedFn f).length := by simpa [pairedFn] using jb
    rcases (show i = 2*j ∨ i = 2*j+1 by dsimp [j]; omega) with ev|od
    · have h := stroke_even (pairedFn f) j jlen
      simpa [ev,pairedFn] using h
    · have h := stroke_odd (pairedFn f) j jlen
      simpa [od,pairedFn] using h

private def alternates {n : ℕ} (f : Fin (2*n)→ℕ) : Prop :=
  ∀ i j : Fin (2*n), i.val+1=j.val → if i.val%2=0 then f i < f j else f j < f i

private theorem valid_pairedFn {n : ℕ} (f : Fin (2*n)→ℕ) : ValidWord (pairedFn f) ↔ alternates f := by
  unfold ValidWord pairedFn
  rw [List.isChain_ofFn]
  constructor
  · rintro ⟨asc,desc⟩ i j adj
    let t := i.val/2
    have tb : t<n := by dsimp [t]; omega
    split_ifs with even
    · have ec : i=⟨2*t,by omega⟩ := Fin.ext (by dsimp [t]; omega)
      have jc : j=⟨2*t+1,by omega⟩ := Fin.ext (by dsimp [t]; omega)
      rw [ec,jc]
      exact asc _ (List.mem_ofFn.mpr ⟨⟨t,tb⟩,rfl⟩)
    · have ti : t+1<n := by dsimp [t]; omega
      have ic : i=⟨2*t+1,by omega⟩ := Fin.ext (by dsimp [t]; omega)
      have jc : j=⟨2*(t+1),by omega⟩ := Fin.ext (by dsimp [t]; omega)
      rw [ic,jc]
      exact desc t ti
  · intro h
    constructor
    · intro p hp
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      have z := h ⟨2*i,by omega⟩ ⟨2*i+1,by omega⟩ rfl
      simpa using z
    · intro i hi
      have z := h ⟨2*i+1,by omega⟩ ⟨2*(i+1),by omega⟩ (by simp; omega)
      simpa using z

private def wordOfPerm {n : ℕ} (S : Finset ℕ) (hs : S.card=2*n) (p : Perm n) :=
  pairedFn fun i => S.orderEmbOfFin hs (p i)

private theorem valid_wordOfPerm {n : ℕ} (S : Finset ℕ) (hs : S.card=2*n) (p : Perm n) :
    ValidWord (wordOfPerm S hs p) ↔ UpDown p := by
  unfold wordOfPerm
  rw [valid_pairedFn]
  unfold alternates UpDown
  simp only [(S.orderEmbOfFin hs).lt_iff_lt]

private theorem ofFn_all_labels {m : ℕ} (S : Finset ℕ) (e : Fin m ≃ S) :
    (List.ofFn (fun i => (e i:ℕ)) : Multiset ℕ) = S.val := by
  have hn : (List.ofFn fun i => (e i:ℕ)).Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro i j h
    rw [List.get_ofFn,List.get_ofFn] at h
    exact Fin.cast_injective _ (e.injective (Subtype.ext h))
  apply (Multiset.Nodup.ext (show ((List.ofFn fun i => (e i:ℕ)):Multiset ℕ).Nodup from hn) S.nodup).mpr
  intro x
  change x∈List.ofFn (fun i => (e i:ℕ)) ↔ x∈S
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact (e i).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩

private theorem letters_wordOfPerm {n : ℕ} (S : Finset ℕ) (hs : S.card=2*n) (p : Perm n) :
    letters (wordOfPerm S hs p) = S.val := by
  rw [←coe_strokeLabels,wordOfPerm,strokeLabels_pairedFn]
  exact ofFn_all_labels S (p.trans (S.orderIsoOfFin hs).toEquiv)

private def permToWord {n : ℕ} (S : Finset ℕ) (hs : S.card=2*n) (p : {p : Perm n // UpDown p}) : WordOn S :=
  ⟨wordOfPerm S hs p.val,(valid_wordOfPerm S hs p.val).mpr p.property,letters_wordOfPerm S hs p.val⟩

private theorem permToWord_bijective {n : ℕ} (S : Finset ℕ) (hs : S.card=2*n) :
    Function.Bijective (permToWord S hs) := by
  constructor
  · intro p q e
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have h := congrArg (fun z : WordOn S => strokeLabels z.val) e
    change strokeLabels (pairedFn (fun i => S.orderEmbOfFin hs (p.val i))) =
      strokeLabels (pairedFn (fun i => S.orderEmbOfFin hs (q.val i))) at h
    rw [strokeLabels_pairedFn,strokeLabels_pairedFn] at h
    exact (S.orderEmbOfFin hs).injective (congrFun (List.ofFn_injective h) i)
  · intro w
    let l := strokeLabels w.val
    have lettersEq : (l:Multiset ℕ)=S.val := (coe_strokeLabels _).trans w.property.2
    have len : l.length=2*n := (congrArg Multiset.card lettersEq).trans hs
    have nodup : l.Nodup := (show (l:Multiset ℕ).Nodup from lettersEq.symm ▸ S.nodup)
    let v : Fin (2*n) → S := fun i => ⟨l.get (i.cast len.symm),by
      have hm : l.get (i.cast len.symm) ∈ (l:Multiset ℕ) := List.get_mem l _
      rwa [lettersEq] at hm⟩
    have inj : Function.Injective v := by
      intro i j e
      have same := nodup.injective_get (congrArg Subtype.val e)
      exact Fin.cast_injective _ same
    let e := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp [hs]⟩)
    let p : Perm n := e.trans (S.orderIsoOfFin hs).symm.toEquiv
    have vEq (i : Fin (2*n)) : S.orderEmbOfFin hs (p i) = l.get (i.cast len.symm) :=
      congrArg Subtype.val ((S.orderIsoOfFin hs).apply_symm_apply (e i))
    have recover : wordOfPerm S hs p=w.val := by
      apply strokeLabels_injective
      rw [wordOfPerm,strokeLabels_pairedFn]
      change List.ofFn _ = l
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using len.symm
      · intro i hi hj
        rw [List.getElem_ofFn]
        exact vEq _
    have ok := (valid_wordOfPerm S hs p).mp (recover ▸ w.property.1)
    exact ⟨⟨p,ok⟩,Subtype.ext recover⟩

/-- Increasingly relabel a permutation by the elements of S and read its successive pairs. -/
noncomputable def permEquivWordOn {n : ℕ} (S : Finset ℕ) (hs : S.card=2*n) :
    {p : Perm n // UpDown p} ≃ WordOn S := Equiv.ofBijective _ (permToWord_bijective S hs)

/-- On the canonical range no relabeling occurs; the forward map is exactly Critzer's `pairs`. -/
theorem permEquivWordOn_range {n : ℕ} (p : {p : Perm n // UpDown p}) :
    (permEquivWordOn (range (2*n)) (card_range _) p).val = pairs p.val := by
  have ident : (fun i : Fin (2*n) => i.val) = (range (2*n)).orderEmbOfFin (card_range _) :=
    Finset.orderEmbOfFin_unique (card_range _) (fun i => mem_range.mpr i.isLt) Fin.val_strictMono
  change pairedFn (fun i => (range (2*n)).orderEmbOfFin _ (p.val i)) = _
  rw [←ident]
  rfl

end A117414

#print axioms A117414.permEquivWordOn
#print axioms A117414.permEquivWordOn_range
