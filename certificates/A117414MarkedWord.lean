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
theorem insert_marked_removes (w : List Stroke) (x y : ℕ) (hxy : x<y)
    (hv : ValidWord w) (hf : y ∉ letters w) :
    ∃pre d s, w=pre.flatten++d++s ∧
      (∀b∈pre, startsAbove y b=true) ∧
      insertMarked w x y = (pre.flatten++insertBlock x y d++s,pre.length) ∧
      components (pre.flatten++insertBlock x y d++s) =
        pre++insertBlock x y d::components s ∧
      ValidWord (pre.flatten++insertBlock x y d++s) ∧
      removeBlock (insertBlock x y d) = some (x,y,d) := by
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
  exact ⟨pre,d,s,hword.symm,hpre,hres,hncomp,hnv,remove_insert_block x y d⟩

end A117414

#print axioms A117414.insert_marked_removes
