import Mathlib

/-! Verified component operations for Geoffrey Critzer's OEIS A117414 conjecture.
The two cuts recover the greedy components uniquely. Removing and restoring
a marked block are inverse, with explicit conditions for alternation and an
identity for the entire multiset of labels. -/

namespace A117414

variable {α : Type*}

/-- The maximal suffix all of whose entries satisfy a test. -/
def lastBelow (test : α → Bool) (w : List α) : List α :=
  (w.reverse.takeWhile test).reverse

/-- The front remaining when the maximal suffix is removed. -/
def beforeLastBelow (test : α → Bool) (w : List α) : List α :=
  (w.reverse.dropWhile test).reverse

private theorem takeWhile_prefix (test : α → Bool) {front suffix : List α}
    (hpre : ∀ a ∈ front, test a = true)
    (hstop : suffix = [] ∨ ∃ x xs, suffix = x :: xs ∧ test x = false) :
    (front ++ suffix).takeWhile test = front := by
  induction front with
  | nil =>
    rcases hstop with rfl | ⟨x, xs, rfl, h⟩ <;> simp_all
  | cons a as ih =>
    have ha : test a = true := hpre a (by simp)
    have has : ∀ z ∈ as, test z = true := fun z hz => hpre z (by simp [hz])
    simp [ha, ih has]

private theorem dropWhile_prefix (test : α → Bool) {front suffix : List α}
    (hpre : ∀ a ∈ front, test a = true)
    (hstop : suffix = [] ∨ ∃ x xs, suffix = x :: xs ∧ test x = false) :
    (front ++ suffix).dropWhile test = suffix := by
  induction front with
  | nil =>
    rcases hstop with rfl | ⟨x, xs, rfl, h⟩ <;> simp_all
  | cons a as ih =>
    have ha : test a = true := hpre a (by simp)
    have has : ∀ z ∈ as, test z = true := fun z hz => hpre z (by simp [hz])
    simp [ha, ih has]

/-- A marked peak uniquely determines the right-hand cut, including the
empty-front case. -/
theorem right_cut {test : α → Bool} {head tail : List α}
    (ht : ∀ a ∈ tail, test a = true)
    (hh : head = [] ∨ ∃ xs x, head = xs ++ [x] ∧ test x = false) :
    beforeLastBelow test (head ++ tail) = head ∧ lastBelow test (head ++ tail) = tail := by
  have ht' : ∀ a ∈ tail.reverse, test a = true := by simpa using ht
  have hh' : head.reverse = [] ∨
      ∃ x xs, head.reverse = x :: xs ∧ test x = false := by
    rcases hh with rfl | ⟨xs, x, rfl, hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x,xs.reverse,by simp,hx⟩
  simp [beforeLastBelow, lastBelow, List.reverse_append,
    dropWhile_prefix test ht' hh', takeWhile_prefix test ht' hh']

/-- The initial valleys similarly determine the left-hand cut. -/
theorem left_cut {test : α → Bool} {head tail : List α}
    (hh : ∀ a ∈ head, test a = true)
    (ht : tail = [] ∨ ∃ x xs, tail = x :: xs ∧ test x = false) :
    (head ++ tail).takeWhile test = head ∧ (head ++ tail).dropWhile test = tail :=
  ⟨takeWhile_prefix test hh ht, dropWhile_prefix test hh ht⟩

/-- Characterization of a list of greedy components. The final peak of each
block exceeds its own initial valley, and all subsequent peaks lie below or
at that valley. For a permutation all labels differ. -/
def Canonical : List (List (ℕ × ℕ)) → Prop
  | [] => True
  | b :: bs => ∃ a as z zs, b = a :: as ∧ b = zs ++ [z] ∧
      a.1 < z.2 ∧ (∀ p ∈ bs.flatten, p.2 ≤ a.1) ∧ Canonical bs

def greedyBlocks : ℕ → List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | 0, _ => []
  | _+1, [] => []
  | f+1, a :: rest =>
    let test := fun (p : ℕ × ℕ) => decide (p.2 ≤ a.1)
    beforeLastBelow test (a :: rest) :: greedyBlocks f (lastBelow test (a :: rest))

/-- The terminal-peak and later-label conditions determine the entire greedy
decomposition uniquely, including the case of singleton pairs. -/
theorem canonical_recovers {bs : List (List (ℕ × ℕ))} (hc : Canonical bs)
    {f : ℕ} (hf : bs.length ≤ f) : greedyBlocks f bs.flatten = bs := by
  induction bs generalizing f with
  | nil => cases f <;> rfl
  | cons b bs ih =>
    obtain ⟨a, as, z, zs, ha, hz, hpeak, htail, hrest⟩ := hc
    cases f with
    | zero => simp at hf
    | succ f =>
      have hright := right_cut (test := fun p : ℕ × ℕ => decide (p.2 ≤ a.1))
        (head := b) (tail := bs.flatten)
        (fun p hp => by simp [htail p hp]) (Or.inr ⟨zs,z,hz,by simp [not_le.mpr hpeak]⟩)
      have hf' : bs.length ≤ f := by simpa using hf
      rw [ha] at hright ⊢
      simp only [List.flatten_cons, List.cons_append, greedyBlocks,
        List.cons.injEq] at hright ⊢
      exact ⟨hright.1, by rw [hright.2, ih hrest hf']⟩

theorem canonical_unique {a b : List (List (ℕ × ℕ))} (ha : Canonical a)
    (hb : Canonical b) (h : a.flatten = b.flatten) : a = b := by
  let n := max a.length b.length
  rw [← canonical_recovers ha (show a.length ≤ n from le_max_left _ _),
    ← canonical_recovers hb (show b.length ≤ n from le_max_right _ _), h]

/-- Existence uses only the inequality within each valley-peak pair. -/
theorem exists_canonical (f : ℕ) {w : List (ℕ × ℕ)} (hf : w.length ≤ f)
    (hup : ∀ p ∈ w, p.1 < p.2) :
    ∃ bs, Canonical bs ∧ bs.flatten = w := by
  induction f generalizing w with
  | zero =>
    have hw : w = [] := by simpa using hf
    exact ⟨[], trivial, hw.symm⟩
  | succ f ih =>
    cases w with
    | nil => exact ⟨[], trivial, rfl⟩
    | cons a as =>
      let w := a :: as
      let t := fun p : ℕ × ℕ => decide (p.2 ≤ a.1)
      let b := w.rdropWhile t
      let s := w.rtakeWhile t
      have hab : b ++ s = w := List.rdropWhile_append_rtakeWhile
      have hb : b ≠ [] := by
        intro he
        have hall := List.rdropWhile_eq_nil_iff.mp he
        have ha := hall a (by simp [w])
        have ha' := hup a (by simp)
        simp [t, not_le.mpr ha'] at ha
      obtain ⟨v, vs, hvs⟩ := List.exists_cons_of_ne_nil hb
      have hva : v = a := by
        rw [hvs] at hab
        exact (List.cons.inj hab).1
      subst v
      have hlen := congrArg List.length hab
      have hsle : s.length ≤ f := by
        have hl : 0 < b.length := List.length_pos_iff.mpr hb
        simp [w] at hlen hf
        omega
      obtain ⟨bs,hbs,hes⟩ := ih hsle (by
        intro p hp
        apply hup
        change p ∈ w
        rw [← hab]
        exact List.mem_append_right b hp)
      refine ⟨b :: bs, ?_, by simpa [hes] using hab⟩
      refine ⟨a,vs,b.getLast hb,b.dropLast,hvs,(List.dropLast_append_getLast hb).symm,?_,?_,hbs⟩
      · have hl := List.rdropWhile_last_not t w hb
        simpa [t,b] using hl
      · intro p hp
        rw [hes] at hp
        have hh := List.mem_rtakeWhile_imp hp
        simpa [t] using hh

end A117414


namespace A117414

abbrev Stroke := ℕ × ℕ

/-- Move the peaks one place to the left, appending the endpoint y. -/
def threadPeaks (y : ℕ) : List Stroke → ℕ × List Stroke
  | [] => (y, [])
  | a :: rest =>
    let t := threadPeaks y rest
    (a.2, (a.1, t.1) :: t.2)

/-- Undo the peak shift. -/
def unthreadPeaks (p : ℕ) : List Stroke → List Stroke × ℕ
  | [] => ([], p)
  | a :: rest =>
    let t := unthreadPeaks a.2 rest
    ((a.1, p) :: t.1, t.2)

theorem unthread_thread (d : List Stroke) (y : ℕ) :
    unthreadPeaks (threadPeaks y d).1 (threadPeaks y d).2 = (d, y) := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    simp only [threadPeaks, unthreadPeaks, ih, Prod.mk.eta]

theorem thread_unthread (r : List Stroke) (p : ℕ) :
    threadPeaks (unthreadPeaks p r).2 (unthreadPeaks p r).1 = (p,r) := by
  induction r generalizing p with
  | nil => rfl
  | cons a r ih =>
    simp only [threadPeaks, unthreadPeaks, ih, Prod.mk.eta]

/-- Restore the endpoints and reverse the interior. -/
def insertBlock (x y : ℕ) (d : List Stroke) : List Stroke :=
  let t := threadPeaks y d.reverse
  (x,t.1) :: t.2

/-- Remove the endpoints and reverse the interior. -/
def removeBlock : List Stroke → Option (ℕ × ℕ × List Stroke)
  | [] => none
  | a :: rest =>
    let t := unthreadPeaks a.2 rest
    some (a.1,t.2,t.1.reverse)

theorem remove_insert_block (x y : ℕ) (d : List Stroke) :
    removeBlock (insertBlock x y d) = some (x,y,d) := by
  simp [removeBlock, insertBlock, unthread_thread]

theorem insert_remove_block {b : List Stroke} {x y : ℕ} {d : List Stroke}
    (h : removeBlock b = some (x,y,d)) : insertBlock x y d = b := by
  cases b with
  | nil => simp [removeBlock] at h
  | cons a b =>
    simp only [removeBlock, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [insertBlock, thread_unthread]

/-- Usual up-down alternation, expressed on valley-peak pairs. -/
def ValidWord (w : List Stroke) : Prop :=
  (∀ p ∈ w, p.1 < p.2) ∧ w.IsChain (fun a b => b.1 < a.2)

private def build (x y : ℕ) (d : List Stroke) : List Stroke :=
  let t := threadPeaks y d
  (x,t.1) :: t.2

private theorem build_cons (x y : ℕ) (a : Stroke) (d : List Stroke) :
    build x y (a :: d) = (x,a.2) :: build a.1 y d := rfl

private theorem valid_cons (x y : ℕ) (a : Stroke) (d : List Stroke) :
    ValidWord (build x y (a :: d)) ↔
      x < a.2 ∧ a.1 < a.2 ∧ ValidWord (build a.1 y d) := by
  rw [build_cons]
  simp [build, ValidWord, List.isChain_cons_cons, and_assoc, and_left_comm, and_comm]

/-- The inequalities at the exposed ends, in source order. -/
private def Fits (x y : ℕ) : List Stroke → Prop
  | [] => x < y
  | a :: rest => x < a.2 ∧ a.1 < a.2 ∧ Fits a.1 y rest

private theorem build_iff_fits (x y : ℕ) (d : List Stroke) :
    ValidWord (build x y d) ↔ Fits x y d := by
  induction d generalizing x with
  | nil => simp [build,threadPeaks,ValidWord,Fits]
  | cons a d ih => rw [valid_cons, ih]; rfl

/-- After reversing the interior, the exposed last peak must exceed x. -/
def startOK (x y : ℕ) : List Stroke → Prop
  | [] => x < y
  | a :: _ => x < a.2

/-- After reversing the interior, the exposed first valley must lie below y. -/
def endOK (y : ℕ) : List Stroke → Prop
  | [] => True
  | [a] => a.1 < y
  | _ :: b :: t => endOK y (b :: t)

private theorem valid_reverse_cons (a b : Stroke) (d : List Stroke) :
    ValidWord ((a::b::d).reverse) ↔
      a.1 < a.2 ∧ a.1 < b.2 ∧ ValidWord ((b::d).reverse) := by
  simp only [ValidWord, List.mem_reverse, List.isChain_reverse,
    List.isChain_cons_cons, List.forall_mem_cons]
  tauto

private theorem fits_iff (x y : ℕ) (d : List Stroke) :
    Fits x y d ↔ ValidWord d.reverse ∧ startOK x y d ∧ endOK y d := by
  induction d generalizing x with
  | nil => simp [Fits,ValidWord,startOK,endOK]
  | cons a d ih =>
    cases d with
    | nil => simp [Fits,ValidWord,startOK,endOK,and_assoc,and_comm]
    | cons b d =>
      rw [Fits, ih, valid_reverse_cons]
      simp only [startOK,endOK]
      tauto

/-- Reversing the interior preserves alternation, with the exact endpoint
comparisons needed to restore a block. -/
theorem insertBlock_valid (x y : ℕ) (d : List Stroke) :
    ValidWord (insertBlock x y d) ↔
      ValidWord d ∧ startOK x y d.reverse ∧ endOK y d.reverse := by
  change ValidWord (build x y d.reverse) ↔ _
  rw [build_iff_fits, fits_iff, List.reverse_reverse]

/-- Multiset of all labels, counting every endpoint once. -/
def letters : List Stroke → Multiset ℕ
  | [] => 0
  | a :: d => {a.1} + {a.2} + letters d

private theorem letters_append (a b : List Stroke) : letters (a++b) = letters a + letters b := by
  induction a with
  | nil => simp [letters]
  | cons x a ih => simp [letters,ih]

private theorem letters_reverse (d : List Stroke) : letters d.reverse = letters d := by
  induction d with
  | nil => rfl
  | cons a d ih => simp [letters,letters_append,ih,add_comm]

private theorem letters_build (x y : ℕ) (d : List Stroke) :
    letters (build x y d) = {x}+{y}+letters d := by
  induction d generalizing x with
  | nil => rfl
  | cons a d ih =>
    rw [build_cons, letters, ih, letters]
    change {x}+{a.2}+({a.1}+{y}+letters d) = {x}+{y}+({a.1}+{a.2}+letters d)
    ac_rfl

theorem letters_insertBlock (x y : ℕ) (d : List Stroke) :
    letters (insertBlock x y d) = {x}+{y}+letters d := by
  change letters (build x y d.reverse) = _
  rw [letters_build, letters_reverse]

end A117414


namespace A117414

private theorem length_components {bs : List (List Stroke)} (h : Canonical bs) :
    bs.length ≤ bs.flatten.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨a, as, z, zs, rfl, _, _, _, hc⟩ := h
    have := ih hc
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

def components (w : List Stroke) := greedyBlocks w.length w

theorem components_spec {w : List Stroke} (h : ValidWord w) :
    Canonical (components w) ∧ (components w).flatten = w := by
  obtain ⟨bs, hc, hflat⟩ := exists_canonical w.length le_rfl h.1
  have hlen := length_components hc
  rw [hflat] at hlen
  have he := canonical_recovers hc hlen
  rw [hflat] at he
  change Canonical (greedyBlocks w.length w) ∧ (greedyBlocks w.length w).flatten = w
  rw [he]
  exact ⟨hc,hflat⟩

private def bounded (v : ℕ) (w : List Stroke) : Prop := ∀ p ∈ w, p.2 ≤ v

/-- A change to the tail preserves earlier greedy components when it cannot
increase a previous bound on the tail's peaks. -/
private theorem replace_tail (pre s u : List (List Stroke)) (hs : Canonical (pre++s))
    (hu : Canonical u) (hm : ∀v, bounded v s.flatten → bounded v u.flatten) :
    Canonical (pre++u) := by
  induction pre with
  | nil => simpa using hu
  | cons b pre ih =>
    obtain ⟨a, as, z, zs, ha, hz, hp, hb, hc⟩ := hs
    refine ⟨a,as,z,zs,ha,hz,hp,?_,ih hc⟩
    have hbu : bounded a.1 u.flatten := hm a.1 (by
      intro p hz
      exact hb p (by simp [hz]))
    intro p hm'
    change p ∈ (pre++u).flatten at hm'
    simp only [List.flatten_append, List.mem_append] at hm'
    rcases hm' with hpre|hnew
    · exact hb p (by simp [hpre])
    · exact hbu p hnew

def startsAbove (y : ℕ) : List Stroke → Bool
  | [] => false
  | a::_ => decide (y < a.1)

/-- Compute both cuts of the reinsertion algorithm, then restore the block.
The returned index records which component was inserted. -/
def insertMarked (w : List Stroke) (x y : ℕ) : List Stroke × ℕ :=
  let bs := components w
  let pre := bs.takeWhile (startsAbove y)
  let rest := (bs.dropWhile (startsAbove y)).flatten
  let test := fun (p : Stroke) => decide (p.2 ≤ x)
  let d := beforeLastBelow test rest
  let s := lastBelow test rest
  (pre.flatten ++ insertBlock x y d ++ s, pre.length)

/-- A canonical suffix starting below y is the first one not retained in the
left-hand cut. -/
private theorem left_boundary {rest : List (List Stroke)} (hc : Canonical rest)
    {y : ℕ} (hw : ∀ p r, rest.flatten = p :: r → p.1 ≤ y) :
    rest = [] ∨ ∃ b bs, rest = b::bs ∧ startsAbove y b = false := by
  cases rest with
  | nil => exact Or.inl rfl
  | cons b bs =>
    obtain ⟨a, as, z, zs, ha, _, _, _, _⟩ := hc
    have h := hw a (as ++ bs.flatten) (by simp [ha])
    exact Or.inr ⟨b,bs,rfl,by simp [ha,startsAbove,not_lt.mpr h]⟩

/-- Exact reconstruction of one marked block once its two canonical cuts
are identified. This statement permits either cut to be empty. -/
theorem insert_recovers_cuts (pre rest : List (List Stroke))
    (d s : List Stroke) (x y : ℕ)
    (hc : Canonical (pre++rest)) (hrest : Canonical rest)
    (hpre : ∀b∈pre, startsAbove y b = true)
    (hstart : ∀p r, rest.flatten = p::r → p.1 ≤ y)
    (hregion : rest.flatten = d++s)
    (hs : ∀p∈s, p.2 ≤ x)
    (hd : d=[] ∨ ∃ zs z, d=zs++[z] ∧ x<z.2) :
    insertMarked (pre.flatten ++ d ++ s) x y =
      (pre.flatten ++ insertBlock x y d ++ s, pre.length) := by
  have hword : (pre++rest).flatten = pre.flatten ++ d ++ s := by
    simp [hregion, List.append_assoc]
  have hlen := length_components hc
  have hcomponents : components (pre.flatten++d++s) = pre++rest := by
    unfold components
    rw [← hword]
    exact canonical_recovers hc hlen
  have hleft := left_cut hpre (left_boundary hrest hstart)
  have hright := right_cut (test := fun p : Stroke => decide (p.2 ≤ x))
    (head := d) (tail := s) (fun p hp => by simp [hs p hp]) (by
      rcases hd with he|⟨zs,z,hz,hp⟩
      · exact Or.inl he
      · exact Or.inr ⟨zs,z,hz,by simp [not_le.mpr hp]⟩)
  simp only [insertMarked,hcomponents,hleft.1,hleft.2,hregion,hright.1,hright.2]

end A117414

#print axioms A117414.insert_recovers_cuts
namespace A117414

private theorem valid_append_iff (a b : List Stroke) :
    ValidWord (a++b) ↔ ValidWord a ∧ ValidWord b ∧
      ∀ z ∈ a.getLast?, ∀ p ∈ b.head?, p.1 < z.2 := by
  simp only [ValidWord, List.forall_mem_append, List.isChain_append]
  tauto

private theorem head_mem_word {p : Stroke} {w : List Stroke} (hp : p ∈ w.head?) : p ∈ w := by
  cases w <;> simp_all

private theorem valid_prefix_blocks {pre bs : List (List Stroke)}
    (h : ValidWord (pre++bs).flatten) : ∀b∈pre, ValidWord b := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    simp only [List.cons_append, List.flatten_cons, valid_append_iff] at h
    exact List.forall_mem_cons.mpr ⟨h.1,ih h.2.1⟩

/-- Each canonical component can be checked for alternation independently.
Its last peak exceeds its first valley, which bounds the remaining peaks. -/
theorem canonical_valid_iff {bs : List (List Stroke)} (hc : Canonical bs) :
    ValidWord bs.flatten ↔ ∀b∈bs, ValidWord b := by
  induction bs with
  | nil => simp [ValidWord]
  | cons b bs ih =>
    obtain ⟨a, as, z, zs, ha,hz,hp,hb,ht⟩ := hc
    simp only [List.flatten_cons, valid_append_iff, List.forall_mem_cons]
    refine ⟨fun h => ⟨h.1,(ih ht).mp h.2.1⟩, ?_⟩
    rintro ⟨hvb,hvt⟩
    have hv := (ih ht).mpr hvt
    refine ⟨hvb,hv,?_⟩
    intro e he p hp'
    rw [hz] at he
    have he' : e=z := by simpa using he.symm
    subst e
    have hm := head_mem_word hp'
    exact lt_trans (hv.1 p hm) (lt_of_le_of_lt (hb p hm) hp)

private theorem letters_mem_iff (v : ℕ) (w : List Stroke) :
    v ∈ letters w ↔ ∃p∈w, v=p.1 ∨ v=p.2 := by
  induction w with
  | nil => simp [letters]
  | cons p w ih => simp [letters,ih,or_assoc]

private theorem bound_of_mem_letters {w : List Stroke} {a v : ℕ}
    (hw : ValidWord w) (hb : bounded a w) (hv : v∈letters w) : v ≤ a := by
  obtain ⟨p,hp,rfl|rfl⟩ := (letters_mem_iff v w).mp hv
  · exact (hw.1 p hp).le.trans (hb p hp)
  · exact hb p hp

private theorem lift_bound {x y a : ℕ} {b d s : List Stroke}
    (hword : b=insertBlock x y d) (hv : ValidWord (b++s))
    (hb : bounded a (b++s)) : bounded a (d++s) := by
  intro p hp
  apply bound_of_mem_letters hv hb
  rw [letters_append,hword,letters_insertBlock]
  have hm := (letters_mem_iff p.2 (d++s)).mpr ⟨p,hp,Or.inr rfl⟩
  simp only [letters_append,Multiset.mem_add] at hm ⊢
  tauto

private theorem build_ends (x y : ℕ) (d : List Stroke) :
    ∃ a as z zs, build x y d = a :: as ∧ build x y d = zs ++ [z] ∧ a.1=x ∧ z.2=y := by
  induction d generalizing x with
  | nil => exact ⟨(x,y),[],(x,y),[],rfl,rfl,rfl,rfl⟩
  | cons p d ih =>
    obtain ⟨a,as,z,zs,_,hz,_,hy⟩ := ih p.1
    exact ⟨(x,p.2),build p.1 y d,z,(x,p.2)::zs,rfl,by rw [build_cons,hz]; rfl,rfl,hy⟩

private theorem endOK_append (v : ℕ) (p : Stroke) (rs : List Stroke) :
    endOK v (rs++[p]) ↔ p.1<v := by
  induction rs with
  | nil => rfl
  | cons a rs ih => cases rs <;> exact ih

private theorem backup_end {v : ℕ} {d : List Stroke} (h : endOK v d.reverse)
    (p : Stroke) (ps : List Stroke) (hp : d = p::ps) : p.1 < v := by
  subst d
  rw [List.reverse_cons] at h
  exact (endOK_append v p ps.reverse).mp h

private theorem backup_start {x y : ℕ} {d : List Stroke} (h : startOK x y d.reverse) :
    d=[] ∨ ∃zs z, d=zs++[z] ∧ x<z.2 := by
  by_cases he : d=[]
  · exact Or.inl he
  · have hd := (List.dropLast_append_getLast he).symm
    refine Or.inr ⟨d.dropLast,d.getLast he,hd,?_⟩
    have hr := congrArg List.reverse hd
    rw [hr] at h
    simpa [List.reverse_append,startOK] using h

private theorem prefix_above {x y : ℕ} {b d : List Stroke} {s : List (List Stroke)}
    (hb : b=insertBlock x y d) (pre : List (List Stroke))
    (hc : Canonical (pre++b::s)) (hf : y ∉ letters pre.flatten) :
    ∀ c∈pre, startsAbove y c = true := by
  obtain ⟨a,as,z,zs,_,hz,_,hy⟩ := build_ends x y d.reverse
  have he : b=zs++[z] := hb.trans hz
  induction pre with
  | nil => simp
  | cons c pre ih =>
    obtain ⟨u,us,q,qs,hu,_,_,hbound,ht⟩ := hc
    have hle := hbound z (by simp [he])
    have hne : u.1 ≠ y := by
      intro heq
      apply hf
      apply (letters_mem_iff y _).mpr
      exact ⟨u,by simp [hu],Or.inl heq.symm⟩
    have hlt : y < u.1 := by omega
    refine List.forall_mem_cons.mpr ⟨by simp [hu,startsAbove,hlt],ih ht ?_⟩
    intro hm
    exact hf (by simp [letters_append,hm])

end A117414
namespace A117414

private theorem canonical_suffix (pre bs : List (List Stroke))
    (hc : Canonical (pre++bs)) : Canonical bs := by
  induction pre with
  | nil => exact hc
  | cons c pre ih =>
    obtain ⟨_,_,_,_,_,_,_,_,ht⟩ := hc
    exact ih ht

/-- Delete the endpoints of an arbitrary distinguished greedy component.
The shorter word is alternating, every preceding component is retained,
and `insertMarked` recovers both the original word and its marked index.
The freshness assumption follows from distinctness of the original labels. -/
theorem remove_marked_recovers (pre s : List (List Stroke)) (b : List Stroke) (x y : ℕ)
    (d : List Stroke) (hc : Canonical (pre++b::s))
    (hv : ValidWord (pre++b::s).flatten) (hb : removeBlock b = some (x,y,d))
    (hf : y ∉ letters pre.flatten) :
    ValidWord (pre.flatten ++ d ++ s.flatten) ∧
    components (pre.flatten ++ d ++ s.flatten) = pre ++ components (d++s.flatten) ∧
    insertMarked (pre.flatten ++ d ++ s.flatten) x y = ((pre++b::s).flatten, pre.length) := by
  have he := (insert_remove_block hb).symm
  obtain ⟨a,as,z,zs,ha,hz,hax,hzy⟩ := build_ends x y d.reverse
  have hba : b=a::as := he.trans ha
  have hbz : b=zs++[z] := he.trans hz
  obtain ⟨a',as',z',zs',ha',hz',hxy',hbound,hcs⟩ := canonical_suffix pre (b::s) hc
  have haa : a=a' := (List.cons.inj (hba.symm.trans ha')).1
  have hzz : z=z' := by
    have he' := congrArg List.getLast? (hbz.symm.trans hz')
    simpa using he'
  have hxy : x<y := by simpa [← haa,← hzz,hax,hzy] using hxy'
  have hsbound : bounded x s.flatten := by simpa [← haa,hax,bounded] using hbound
  simp only [List.flatten_append,List.flatten_cons] at hv
  have hvsuf := ((valid_append_iff _ _).mp hv).2.1
  have hvb := ((valid_append_iff _ _).mp hvsuf).1
  have hvs := ((valid_append_iff _ _).mp hvsuf).2.1
  rw [he] at hvb
  obtain ⟨hvd,hstart,hend⟩ := (insertBlock_valid x y d).mp hvb
  have hd := backup_start hstart
  have hvds : ValidWord (d++s.flatten) := by
    apply (valid_append_iff _ _).mpr ⟨hvd,hvs,?_⟩
    intro e he' u hu
    rcases hd with rfl|⟨vs,v,hzv,hv'⟩
    · simp at he'
    · rw [hzv] at he'
      have hev : e=v := by simpa using he'.symm
      subst e
      have hum := head_mem_word hu
      exact lt_trans (hvs.1 u hum) (lt_of_le_of_lt (hsbound u hum) hv')
  obtain ⟨hcr,hflat⟩ := components_spec hvds
  let r := components (d++s.flatten)
  have hnew : Canonical (pre++r) := replace_tail pre (b::s) r hc hcr (by
    intro v hv'
    change bounded v (components (d++s.flatten)).flatten
    rw [hflat]
    exact lift_bound he hvsuf hv')
  have hfull : (pre++r).flatten = pre.flatten++d++s.flatten := by
    simp [r,hflat,List.append_assoc]
  have hed : components (pre.flatten++d++s.flatten) = pre++r := by
    unfold components
    rw [← hfull]
    exact canonical_recovers hnew (length_components hnew)
  have hvfull : ValidWord (pre.flatten++d++s.flatten) := by
    rw [←hfull,canonical_valid_iff hnew]
    intro c hm
    rcases List.mem_append.mp hm with hpre|hr
    · apply valid_prefix_blocks (bs:=b::s) (pre:=pre) _ c hpre
      simpa using hv
    · exact (canonical_valid_iff hcr).mp (by rwa [hflat]) c hr
  refine ⟨hvfull, hed,?_⟩
  have hcut := insert_recovers_cuts pre r d s.flatten x y hnew hcr
    (prefix_above he pre hc hf) (by
      intro p ps hy
      change (components (d++s.flatten)).flatten = _ at hy
      rw [hflat] at hy
      cases d with
      | nil =>
        have hm : p∈s.flatten := by simp at hy; simp [hy]
        exact (hvs.1 p hm).le.trans ((hsbound p hm).trans hxy.le)
      | cons a d =>
        have hep : a=p := (List.cons.inj hy).1
        subst p
        exact (backup_end hend a d rfl).le) hflat hsbound hd
  simpa [←he,List.append_assoc] using hcut

end A117414

#print axioms A117414.remove_marked_recovers
namespace A117414

private theorem replace_tail_below {y : ℕ} (pre s u : List (List Stroke))
    (hs : Canonical (pre++s)) (hu : Canonical u)
    (hp : ∀b∈pre, startsAbove y b=true)
    (hm : ∀v, y < v → bounded v s.flatten → bounded v u.flatten) :
    Canonical (pre++u) := by
  induction pre with
  | nil => simpa using hu
  | cons b pre ih =>
    obtain ⟨a,as,z,zs,ha,hz,haz,hb,hc⟩ := hs
    have hy := hp b (by simp)
    have hya : y<a.1 := by simpa [ha,startsAbove] using hy
    refine ⟨a,as,z,zs,ha,hz,haz,?_,ih hc (fun c hv => hp c (by simp [hv]))⟩
    have hbu : bounded a.1 u.flatten := hm a.1 hya (by
      intro p hz
      exact hb p (by simp [hz]))
    intro p hmem
    change p∈(pre++u).flatten at hmem
    simp only [List.flatten_append,List.mem_append] at hmem
    rcases hmem with hpre|hnew
    · exact hb p (by simp [hpre])
    · exact hbu p hnew

private theorem bound_insert {x y v : ℕ} {d s : List Stroke}
    (hv : ValidWord (d++s)) (hlt : x<y) (hyv : y<v) (hb : bounded v (d++s)) :
    bounded v (insertBlock x y d ++ s) := by
  intro p hp
  have hm := (letters_mem_iff p.2 _).mpr ⟨p,hp,Or.inr rfl⟩
  simp only [letters_append,letters_insertBlock,Multiset.mem_add,Multiset.mem_singleton] at hm
  rcases hm with (((hx|hy)|hd)|hs)
  · omega
  · omega
  · exact bound_of_mem_letters hv hb (by simp [letters_append,hd])
  · exact bound_of_mem_letters hv hb (by simp [letters_append,hs])

private theorem start_iff {x y : ℕ} (d : List Stroke) (hxy : x < y) :
    startOK x y d.reverse ↔ d=[] ∨ ∃ zs z, d=zs++[z] ∧ x<z.2 := by
  refine ⟨backup_start,?_⟩
  rintro (rfl|⟨zs,z,rfl,hz⟩)
  · exact hxy
  · simpa [List.reverse_append,startOK] using hz

private theorem end_iff {y : ℕ} (d : List Stroke) :
    endOK y d.reverse ↔ ∀p ps, d=p::ps → p.1 < y := by
  refine ⟨fun h p ps hp => backup_end h p ps hp,?_⟩
  intro h
  cases d with
  | nil => trivial
  | cons a d =>
    rw [List.reverse_cons]
    exact (endOK_append y a d.reverse).mpr (h a d rfl)

private theorem head_fails_drop (test : α → Bool) (w : List α) (b : α) (s : List α)
    (h : w.dropWhile test = b::s) : test b=false := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    cases ha : test a with
    | false => simp [ha] at h; obtain ⟨rfl,rfl⟩ := h; exact ha
    | true => apply ih; simpa [ha] using h

/-- Inserting two fresh ordered labels into any alternating word produces
an alternating word with a canonical marked component. Removing this
component exposes exactly the original word, with its prefix intact. -/
private theorem insert_marked_details (w : List Stroke) (x y : ℕ) (hxy : x<y)
    (hv : ValidWord w) (hf : y ∉ letters w) :
    ∃pre d s, w=pre.flatten++d++s ∧
      (∀b∈pre, startsAbove y b=true) ∧
      insertMarked w x y = (pre.flatten++insertBlock x y d++s,pre.length) ∧
      components (pre.flatten++insertBlock x y d++s) =
        pre++insertBlock x y d::components s ∧
      ValidWord (pre.flatten++insertBlock x y d++s) ∧
      removeBlock (insertBlock x y d) = some (x,y,d) ∧
      pre=(components w).takeWhile (startsAbove y) := by
  let bs := components w
  let pre := bs.takeWhile (startsAbove y)
  let rest := bs.dropWhile (startsAbove y)
  let test := fun (p : Stroke) => decide (p.2 ≤ x)
  let d := rest.flatten.rdropWhile test
  let s := rest.flatten.rtakeWhile test
  let b := insertBlock x y d
  have hpr : pre++rest=bs := List.takeWhile_append_dropWhile ..
  obtain ⟨hc,hflat⟩ := components_spec hv
  have hcpr : Canonical (pre++rest) := by rw [hpr]; exact hc
  have hrest := canonical_suffix pre rest hcpr
  have hdr : d++s=rest.flatten := List.rdropWhile_append_rtakeWhile
  have hword : pre.flatten++d++s=w := by
    rw [List.append_assoc,hdr,←List.flatten_append,hpr]; exact hflat
  have hall : ValidWord (pre.flatten++(d++s)) := by rw [←List.append_assoc,hword]; exact hv
  have hvr := ((valid_append_iff pre.flatten (d++s)).mp hall).2.1
  obtain ⟨hvd,hvs,_⟩ := (valid_append_iff _ _).mp hvr
  have hpre : ∀c∈pre, startsAbove y c=true := fun _ hm => List.mem_takeWhile_imp hm
  have hfrest : y ∉ letters (d++s) := by
    intro hm
    apply hf
    rw [← hword,List.append_assoc,letters_append]
    simp [hm]
  have hs : bounded x s := fun p hp => by
    have := List.mem_rtakeWhile_imp hp
    simpa [test] using this
  have hd : d=[] ∨ ∃zs z,d=zs++[z] ∧ x<z.2 := by
    by_cases he : d=[]
    · exact Or.inl he
    · exact Or.inr ⟨d.dropLast,d.getLast he,(List.dropLast_append_getLast he).symm,by
        have := List.rdropWhile_last_not test rest.flatten he
        simpa [test,d] using this⟩
  have hleft : ∀p ps, rest.flatten=p::ps → p.1<y := by
    intro p ps he
    have hm : p∈d++s := by rw [hdr,he]; simp
    have hne : p.1 ≠ y := fun eq => hfrest ((letters_mem_iff y _).mpr ⟨p,hm,Or.inl eq.symm⟩)
    cases hre : rest with
    | nil => simp [hre] at he
    | cons c cs =>
      have hstop := head_fails_drop (startsAbove y) bs c cs hre
      rw [hre] at hrest
      obtain ⟨a,as,z,zs,ha,_,_,_,_⟩ := hrest
      rw [hre, List.flatten_cons,ha,List.cons_append] at he
      have hap := (List.cons.inj he).1
      subst p
      have : ¬y<a.1 := by simpa [ha,startsAbove] using hstop
      omega
  have hbv : ValidWord b := (insertBlock_valid x y d).mpr ⟨hvd,(start_iff d hxy).mpr hd,
    (end_iff d).mpr (by
      intro p ps he
      apply hleft p (ps++s)
      rw [←hdr,he,List.cons_append])⟩
  obtain ⟨hcs,hfs⟩ := components_spec hvs
  have hcb : Canonical (b::components s) := by
    obtain ⟨a,as,z,zs,ha,hz,hax,hzy⟩ := build_ends x y d.reverse
    refine ⟨a,as,z,zs,ha,hz,by simpa [hax,hzy] using hxy,?_,hcs⟩
    simpa [hfs,hax,bounded] using hs
  have hcnew := replace_tail_below pre rest (b::components s) hcpr hcb hpre (by
    intro v hy hb
    simp only [List.flatten_cons,hfs]
    apply bound_insert hvr hxy hy
    rwa [hdr])
  have hnflat : (pre++b::components s).flatten = pre.flatten++b++s := by
    simp [hfs,List.append_assoc]
  have hncomp : components (pre.flatten++b++s) = pre++b::components s := by
    unfold components
    rw [←hnflat]
    exact canonical_recovers hcnew (length_components hcnew)
  have hnv : ValidWord (pre.flatten++b++s) := by
    rw [←hnflat,canonical_valid_iff hcnew]
    intro c hm
    rcases List.mem_append.mp hm with hp|hb
    · exact valid_prefix_blocks (bs:=rest) (by rw [hpr]; rwa [hflat]) c hp
    · rcases List.mem_cons.mp hb with rfl|hs'
      · exact hbv
      · exact (canonical_valid_iff hcs).mp (by rwa [hfs]) c hs'
  have hres := insert_recovers_cuts pre rest d s x y hcpr hrest hpre
    (fun p ps h => (hleft p ps h).le) hdr.symm hs hd
  rw [hword] at hres
  exact ⟨pre,d,s,hword.symm,hpre,hres,hncomp,hnv,remove_insert_block x y d,rfl⟩

theorem insert_marked_removes (w : List Stroke) (x y : ℕ) (hxy : x<y)
    (hv : ValidWord w) (hf : y ∉ letters w) :
    ∃pre d s, w=pre.flatten++d++s ∧
      (∀b∈pre, startsAbove y b=true) ∧
      insertMarked w x y = (pre.flatten++insertBlock x y d++s,pre.length) ∧
      components (pre.flatten++insertBlock x y d++s) =
        pre++insertBlock x y d::components s ∧
      ValidWord (pre.flatten++insertBlock x y d++s) ∧
      removeBlock (insertBlock x y d) = some (x,y,d) := by
  obtain ⟨pre,d,s,hw,hp,hi,hc,hv',hr,_⟩ := insert_marked_details w x y hxy hv hf
  exact ⟨pre,d,s,hw,hp,hi,hc,hv',hr⟩

end A117414

#print axioms A117414.insert_marked_removes
namespace A117414

/-- Initial valley of a nonempty component; all canonical components are nonempty. -/
def initial : List Stroke → ℕ
  | [] => 0
  | a::_ => a.1

/-- A mark is identified by the label of its component's initial valley. -/
def markPresent (w : List Stroke) (x : ℕ) : Prop :=
  ∃b∈components w, initial b=x

/-- Erase the marked component whose initial valley is x, reporting its
terminal peak and the shorter word. -/
def deleteMarked (w : List Stroke) (x : ℕ) : Option (ℕ × List Stroke) :=
  let bs := components w
  let pre := bs.takeWhile (startsAbove x)
  match bs.dropWhile (startsAbove x) with
  | [] => none
  | b::s => do
    let (_,y,d) ← removeBlock b
    pure (y,pre.flatten++d++s.flatten)

private theorem erased_at {w : List Stroke} {pre s : List (List Stroke)} {x y : ℕ}
    {d : List Stroke} (hw : components w = pre++insertBlock x y d::s)
    (hxy : x<y) (hp : ∀c∈pre,startsAbove y c=true) :
    deleteMarked w x = some (y,pre.flatten++d++s.flatten) := by
  obtain ⟨a,as,z,zs,ha,_,hax,_⟩ := build_ends x y d.reverse
  have he : insertBlock x y d=a::as := ha
  have hleft := left_cut (test:=startsAbove x) (head:=pre)
    (tail:=insertBlock x y d::s) (by
      intro c hc
      have hcy := hp c hc
      cases c with
      | nil => simp [startsAbove] at hcy
      | cons q c =>
        have : y<q.1 := by simpa [startsAbove] using hcy
        simp [startsAbove,hxy.trans this])
    (Or.inr ⟨_,_,rfl,by simp [he,startsAbove,hax]⟩)
  simp [deleteMarked,hw,hleft.1,hleft.2,remove_insert_block]

theorem delete_after_insert (w : List Stroke) (x y : ℕ) (hxy : x<y)
    (hv : ValidWord w) (hf : y ∉ letters w) :
    deleteMarked (insertMarked w x y).1 x = some (y,w) := by
  obtain ⟨pre,d,s,hw,hpre,hins,hc,_,_⟩ := insert_marked_removes w x y hxy hv hf
  rw [hins]
  change deleteMarked (pre.flatten++insertBlock x y d++s) x=some (y,w)
  rw [erased_at hc hxy hpre]
  have hs : (components s).flatten=s := by
    have hv' : ValidWord s := by
      have hv'' : ValidWord ((pre.flatten++d)++s) := hw ▸ hv
      exact ((valid_append_iff _ _).mp hv'').2.1
    exact (components_spec hv').2
  rw [hs,←hw]

private theorem canonical_nonempty {bs : List (List Stroke)} (hc : Canonical bs) :
    ∀b∈bs, b≠[] := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨a,as,z,zs,ha,_,_,_,ht⟩ := hc
    exact List.forall_mem_cons.mpr ⟨by simp [ha],ih ht⟩

private theorem no_new_marks_before {x y : ℕ} {s : List Stroke}
    (hx : x<y) (hs : bounded x s) (hv : ValidWord s) :
    ∀t∈components s, initial t < y := by
  obtain ⟨hc,hf⟩ := components_spec hv
  intro t ht
  have hm := canonical_nonempty hc t ht
  obtain ⟨a,as,ha⟩ := List.exists_cons_of_ne_nil hm
  have hem : a∈s := by
    rw [←hf]; exact List.mem_flatten.mpr ⟨t,ht,by simp [ha]⟩
  simpa [ha,initial] using ((hv.1 a hem).trans_le (hs a hem)).trans hx

end A117414

namespace A117414

private theorem component_witness {bs : List (List Stroke)} (hc : Canonical bs) :
    ∀ c∈bs, ∃ z∈c, initial c < z.2 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨a,as,z,zs,ha,hz,hp,_,ht⟩ := hc
    refine List.forall_mem_cons.mpr ⟨⟨z,by simp [hz],by simpa [ha,initial] using hp⟩, ih ht⟩

theorem starts_decrease {bs : List (List Stroke)} (hc : Canonical bs) :
    bs.Pairwise (fun b c => initial c < initial b) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨a,as,z,zs,ha,_,_,hb,ht⟩ := hc
    refine List.pairwise_cons.mpr ⟨?_,ih ht⟩
    intro c hm
    obtain ⟨q,hq,hv⟩ := component_witness ht c hm
    simpa [ha,initial] using hv.trans_le (hb q (List.mem_flatten.mpr ⟨c,hm,hq⟩))

private theorem retains_larger {bs : List (List Stroke)} (hc : Canonical bs)
    {c : List Stroke} {y : ℕ} (hm : c∈bs) (hy : y < initial c) :
    c∈bs.takeWhile (startsAbove y) := by
  induction bs with
  | nil => simp at hm
  | cons b bs ih =>
    have hdesc := (List.pairwise_cons.mp (starts_decrease hc)).1
    obtain ⟨a,as,z,zs,ha,_,_,_,ht⟩ := hc
    have hpos : y < initial b := by
      rcases List.mem_cons.mp hm with rfl|hr
      · exact hy
      · exact hy.trans (hdesc c hr)
    have htest : startsAbove y b=true := by simpa [ha,initial,startsAbove] using hpos
    simp only [List.takeWhile_cons_of_pos htest,List.mem_cons]
    rcases List.mem_cons.mp hm with hh|hr
    · exact Or.inl hh
    · exact Or.inr (ih ht hr)

/-- Deleting a component preserves every mark to its left. Its two erased
labels are both smaller than the initial valley of each such mark. -/
theorem erase_smallest (w : List Stroke) (x : ℕ) (hv : ValidWord w)
    (hn : (letters w).Nodup) (hx : markPresent w x) :
    ∃ y u, x<y ∧ ValidWord u ∧ letters w={x}+{y}+letters u ∧
      deleteMarked w x=some (y,u) ∧ (insertMarked u x y).1=w ∧
      ∀ t, x<t → markPresent w t → y<t ∧ markPresent u t := by
  obtain ⟨b,hm,hbx⟩ := hx
  obtain ⟨pre,s,hblocks⟩ := List.mem_iff_append.mp hm
  obtain ⟨hc,hflat⟩ := components_spec hv
  rw [hblocks] at hc hflat
  have hfront := canonical_suffix pre (b::s) hc
  obtain ⟨a,as,z,zs,ha,hz,hpeak,hbound,hcs⟩ := hfront
  have hax : a.1=x := by simpa [ha,initial] using hbx
  let t := unthreadPeaks a.2 as
  let y := t.2
  let d := t.1.reverse
  let u := pre.flatten++d++s.flatten
  have hr : removeBlock b = some (x,y,d) := by simp [ha,removeBlock,←hax,y,d,t]
  have hborn := (insert_remove_block hr).symm
  obtain ⟨a',as',z',zs',_,hz',_,hzy⟩ := build_ends x y d.reverse
  have hlast := congrArg List.getLast? (hz.symm.trans (hborn.trans hz'))
  have hzz : z=z' := by simpa using hlast
  have hxy : x<y := by simpa [hax,hzz,hzy] using hpeak
  have hwletters : letters w = {x}+{y}+letters u := by
    rw [←hflat,List.flatten_append,List.flatten_cons,letters_append,letters_append,hborn,letters_insertBlock]
    simp only [u,letters_append]
    ac_rfl
  have hn' := hn
  rw [hwletters,Multiset.nodup_add] at hn'
  have hnf : y ∉ letters u := by
    intro hy
    exact (Multiset.disjoint_left.mp hn'.2.2) (by simp) hy
  have hf : y∉letters pre.flatten := fun he => hnf (by simp [u,letters_append,he])
  have hp := prefix_above hborn pre hc hf
  have ⟨hvu,hcu,hins⟩ := remove_marked_recovers pre s b x y d hc (by rwa [hflat]) hr hf
  have hd : deleteMarked w x=some (y,u) := by
    apply erased_at _ hxy hp
    rwa [←hborn]
  refine ⟨y,u,hxy,hvu,hwletters,hd,by simpa [u,hflat] using congrArg Prod.fst hins,?_⟩
  intro q hq hmark
  obtain ⟨c,hcm,hiq⟩ := hmark
  rw [hblocks] at hcm
  have hcpre : c∈pre := by
    rcases List.mem_append.mp hcm with hpre|hrest
    · exact hpre
    · rcases List.mem_cons.mp hrest with hcb|hs
      · subst c; omega
      · have hlt := (List.pairwise_cons.mp (starts_decrease (canonical_suffix pre _ hc))).1 c hs
        omega
  have hyq : y<q := by
    have hcy := hp c hcpre
    cases c with
    | nil => simp [startsAbove] at hcy
    | cons e es => simpa [startsAbove,initial,←hiq] using hcy
  exact ⟨hyq,c,by rw [show u=pre.flatten++d++s.flatten from rfl,hcu]; simp [hcpre],hiq⟩

end A117414

#print axioms A117414.delete_after_insert
#print axioms A117414.erase_smallest
namespace A117414

/-- The endpoints are paired in increasing label order. -/
def RisingPairs : List Stroke → Prop
  | [] => True
  | p::ps => p.1 < p.2 ∧ (∀q∈ps, p.2 < q.1) ∧ RisingPairs ps

/-- An alternating word and a sorted selection of its component starts. -/
def MarkedObjects (S : Finset ℕ) (j : ℕ) :=
  { m : List Stroke × List ℕ // ValidWord m.1 ∧ letters m.1 = S.val ∧
    m.2.Pairwise (· < ·) ∧ (∀ x∈m.2, markPresent m.1 x) ∧ m.2.length = j }

/-- An alternating word and the sorted adjacent pairs of deleted labels. -/
def CodedObjects (S : Finset ℕ) (j : ℕ) :=
  { m : List Stroke × List Stroke // ValidWord m.1 ∧ letters m.2 + letters m.1 = S.val ∧
    RisingPairs m.2 ∧ m.2.length = j }

/-- Erase the marks in increasing order of their initial valleys. -/
def eraseAll (w : List Stroke) : List ℕ → Option (List Stroke × List Stroke)
  | [] => some (w,[])
  | x::xs => do
    let (y,u) ← deleteMarked w x
    let (v,es) ← eraseAll u xs
    pure (v,(x,y)::es)

/-- Restore the adjacent endpoint pairs, beginning with the largest. -/
def restoreAll (w : List Stroke) : List Stroke → List Stroke
  | [] => w
  | p::ps => (insertMarked (restoreAll w ps) p.1 p.2).1

private theorem encode_all (w : List Stroke) (xs : List ℕ) (hv : ValidWord w)
    (hn : (letters w).Nodup) (hs : xs.Pairwise (· < ·)) (hm : ∀x∈xs,markPresent w x) :
    ∃v es, eraseAll w xs=some (v,es) ∧ restoreAll v es=w ∧ es.map Prod.fst=xs ∧
      RisingPairs es ∧ ValidWord v ∧ letters w=letters es+letters v := by
  induction xs generalizing w with
  | nil => exact ⟨w,[],rfl,rfl,rfl,trivial,hv,by simp [letters]⟩
  | cons x xs ih =>
    obtain ⟨hxs,hss⟩ := List.pairwise_cons.mp hs
    obtain ⟨y,u,hxy,hvu,hlu,hdel,hins,hprev⟩ := erase_smallest w x hv hn (hm x (by simp))
    have hnn := hn
    rw [hlu,Multiset.nodup_add] at hnn
    have hretain (q) (hq : q∈xs) := hprev q (hxs q hq) (hm q (by simp [hq]))
    obtain ⟨v,es,he,hr,hmx,hsr,hvv,hlv⟩ := ih u hvu hnn.2.1 hss (fun q hq => (hretain q hq).2)
    refine ⟨v,(x,y)::es,by simp [eraseAll,hdel,he],by simpa [restoreAll,hr] using hins,
      by simp [hmx],⟨hxy,?_,hsr⟩,hvv,?_⟩
    · intro p hp
      exact (hretain p.1 (hmx ▸ List.mem_map_of_mem hp)).1
    · rw [hlu,hlv,letters]
      ac_rfl

private theorem insert_larger_marks (w : List Stroke) (x y : ℕ) (hv : ValidWord w)
    (hxy : x<y) (hf : y ∉ letters w) :
    ValidWord (insertMarked w x y).1 ∧
      letters (insertMarked w x y).1 = {x}+{y}+letters w ∧
      markPresent (insertMarked w x y).1 x ∧
      ∀q, y<q → markPresent w q → markPresent (insertMarked w x y).1 q := by
  obtain ⟨pre,d,s,hw,hp,hi,hc,hv',_,hpre⟩ := insert_marked_details w x y hxy hv hf
  rw [hi]
  change ValidWord _ ∧ letters (pre.flatten++insertBlock x y d++s)=_ ∧ markPresent _ _ ∧ _
  refine ⟨hv',?_,?_,?_⟩
  · rw [hw]; simp only [letters_append,letters_insertBlock]; ac_rfl
  · obtain ⟨a,as,z,zs,ha,_,hx,_⟩ := build_ends x y d.reverse
    have he : insertBlock x y d = a::as := ha
    exact ⟨insertBlock x y d,by rw [hc]; simp,by simp [he,initial,hx]⟩
  · intro q hy hq
    obtain ⟨b,hb,he⟩ := hq
    have hpr : b∈pre := by rw [hpre]; exact retains_larger (components_spec hv).1 hb (by rwa [he])
    exact ⟨b,by rw [hc]; simp [hpr],he⟩

private theorem decode_all (w : List Stroke) (es : List Stroke) (hv : ValidWord w)
    (hn : (letters es+letters w).Nodup) (hs : RisingPairs es) :
    ValidWord (restoreAll w es) ∧ letters (restoreAll w es)=letters es+letters w ∧
      (es.map Prod.fst).Pairwise (· < ·) ∧ (∀x∈es.map Prod.fst, markPresent (restoreAll w es) x) ∧
      eraseAll (restoreAll w es) (es.map Prod.fst)=some (w,es) := by
  induction es with
  | nil => simp [restoreAll,letters,eraseAll,hv]
  | cons p ps ih =>
    obtain ⟨hxy,hprev,hps⟩ := hs
    let u := restoreAll w ps
    have hnn : (({p.1}+{p.2})+(letters ps+letters w)).Nodup := by
      simpa [letters,add_assoc] using hn
    obtain ⟨_,ht,hd⟩ := Multiset.nodup_add.mp hnn
    obtain ⟨hvu,hlu,hsu,hmu,heu⟩ := ih ht hps
    have hf : p.2∉letters u := by
      rw [show u=restoreAll w ps from rfl,hlu]
      exact Multiset.disjoint_left.mp hd (by simp)
    obtain ⟨hvv,hlv,hmark,hretain⟩ := insert_larger_marks u p.1 p.2 hvu hxy hf
    have hlt (q : ℕ) (hq : q∈ps.map Prod.fst) : p.2<q := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact hprev r hr
    have hdel := delete_after_insert u p.1 p.2 hxy hvu hf
    refine ⟨hvv,?_,?_,?_,?_⟩
    · change letters (insertMarked u p.1 p.2).1 = _
      rw [hlv,show letters u=letters ps+letters w from hlu,letters]; ac_rfl
    · exact List.pairwise_cons.mpr ⟨fun q hq => hxy.trans (hlt q hq),hsu⟩
    · exact List.forall_mem_cons.mpr ⟨hmark,fun q hq => hretain q (hlt q hq) (hmu q hq)⟩
    · change eraseAll (insertMarked u p.1 p.2).1 (p.1::ps.map Prod.fst) = _
      simp [eraseAll,hdel,show eraseAll u (ps.map Prod.fst)=_ from heu]

end A117414

namespace A117414

private def markedToCode (S : Finset ℕ) (j : ℕ) (m : MarkedObjects S j) : CodedObjects S j := by
  let out := (eraseAll m.1.1 m.1.2).getD ([],[])
  refine ⟨out,?_⟩
  obtain ⟨hv,hl,hs,hm,hlen⟩ := m.2
  obtain ⟨v,es,he,_,hxs,hr,hvv,hls⟩ := encode_all _ _ hv (by rw [hl]; exact S.nodup) hs hm
  have ho : out=(v,es) := by simp [out,he]
  rw [ho]
  exact ⟨hvv,hls.symm.trans hl,hr,by simpa [←hxs] using hlen⟩

private def codeToMarked (S : Finset ℕ) (j : ℕ) (c : CodedObjects S j) : MarkedObjects S j := by
  refine ⟨(restoreAll c.1.1 c.1.2,c.1.2.map Prod.fst),?_⟩
  obtain ⟨hv,hl,hr,hlen⟩ := c.2
  obtain ⟨hvu,hlu,hs,hm,_⟩ := decode_all _ _ hv (by rw [hl]; exact S.nodup) hr
  exact ⟨hvu,hlu.trans hl,hs,hm,by simpa using hlen⟩

/-- The marked-component bijection for any finite set of labels and any
number of marks. The unrestricted empty and full marking cases are included. -/
def arbitrary_mark_bijection (S : Finset ℕ) (j : ℕ) : MarkedObjects S j ≃ CodedObjects S j where
  toFun := markedToCode S j
  invFun := codeToMarked S j
  left_inv m := by
    obtain ⟨hv,hl,hs,hm,_⟩ := m.2
    obtain ⟨v,es,he,hr,hxs,_,_,_⟩ := encode_all _ _ hv (by rw [hl]; exact S.nodup) hs hm
    apply Subtype.ext
    change (restoreAll ((eraseAll m.1.1 m.1.2).getD ([],[])).1
      ((eraseAll m.1.1 m.1.2).getD ([],[])).2,
      ((eraseAll m.1.1 m.1.2).getD ([],[])).2.map Prod.fst)=m.1
    simp [he,hr,hxs]
  right_inv c := by
    obtain ⟨hv,hl,hr,_⟩ := c.2
    obtain ⟨_,_,_,_,he⟩ := decode_all _ _ hv (by rw [hl]; exact S.nodup) hr
    apply Subtype.ext
    change (eraseAll (restoreAll c.1.1 c.1.2) (c.1.2.map Prod.fst)).getD ([],[])=c.1
    simp [he]

end A117414

#print axioms A117414.arbitrary_mark_bijection
