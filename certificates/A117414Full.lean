import Mathlib

/-!
# The alternating-permutation interpretation of OEIS A117414

Geoffrey Critzer proposed that the entry in row n and column k counts
up-down permutations of 2n labels with k greedy cyclically alternating
components. The proof below establishes every row and column using a bijection
between words with j marked components and shorter words with 2j deleted
labels. It derives the defining bivariate formal power series from the resulting
binomial moments. Source: https://oeis.org/A117414
-/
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

/-- Delete the prefix ending at the last peak above the initial valley, then
repeat on the leftover suffix. The fuel is the number of available pairs. -/
def greedyCount : ℕ → List (ℕ × ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | fuel + 1, a :: rest =>
    1 + greedyCount fuel (((a :: rest).reverse.takeWhile (fun p => p.2 ≤ a.1)).reverse)

noncomputable def upDownPerms (n : ℕ) : Finset (Perm n) := by
  classical exact univ.filter UpDown

noncomputable def count (n k : ℕ) : ℕ :=
  ((upDownPerms n).filter (fun w => greedyCount n (pairs w) = k)).card

noncomputable def euler (n : ℕ) : ℕ := (upDownPerms n).card

def B (n : ℕ) : ℚ := (2 * n).factorial / 2 ^ n

noncomputable def Fneg : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1) ^ n / B n

noncomputable def numerator : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => C (1 / B n) * (X - 1) ^ n

/-- The OEIS row polynomial from its bivariate generating function. -/
noncomputable def triangle (n : ℕ) : Polynomial ℚ :=
  C (B n) * PowerSeries.coeff n (numerator * PowerSeries.map C Fneg⁻¹)

/-- Exact statement of Critzer's component-count conjecture. -/
def CritzerConjecture : Prop :=
  ∀ n k : ℕ, k ≤ n → (count n k : ℚ) = (triangle n).coeff k

/-- Both sides count alternating permutations with j marked components. -/
def MarkedMoments : Prop :=
  ∀ n j : ℕ, j ≤ n →
    ∑ k ∈ range (n + 1), count n k * k.choose j = (2*n).choose (2*j) * euler (n-j)

private theorem shifted_basis {n k : ℕ} (hk : k ≤ n) :
    (X : Polynomial ℚ) ^ k =
      ∑ j ∈ range (n + 1), (X - 1) ^ j * (k.choose j : Polynomial ℚ) := by
  have h := add_pow (X - 1 : Polynomial ℚ) 1 k
  simp only [sub_add_cancel, one_pow, mul_one] at h
  rw [h]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

noncomputable def countedRow (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (n+1), (X ^ k : Polynomial ℚ) * (count n k : Polynomial ℚ)

noncomputable def momentRow (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range (n+1), (X - 1) ^ j *
    (((2*n).choose (2*j) * euler (n-j) : ℕ) : Polynomial ℚ)

/-- The marked-component cardinality identity determines every row. -/
theorem row_from_moments (h : MarkedMoments) (n : ℕ) : countedRow n = momentRow n := by
  unfold countedRow momentRow
  calc
    _ = ∑ k ∈ range (n+1), ∑ j ∈ range (n+1),
        (X - 1) ^ j * ((count n k * k.choose j : ℕ) : Polynomial ℚ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [shifted_basis (show k ≤ n by simpa using hk), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum, ← Nat.cast_sum, h n j (by simpa using hj)]

private theorem count_zero_succ (n : ℕ) : count (n+1) 0 = 0 := by
  unfold count
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have h := (Finset.mem_filter.mp hw).2
  cases hpair : pairs w with
  | nil =>
    have hl := congrArg List.length hpair
    simp [pairs] at hl
  | cons a tl => simp [hpair, greedyCount] at h

private theorem count_zero_zero : count 0 0 = 1 := by
  classical
  have hU : upDownPerms 0 = univ := by
    apply Finset.filter_true_of_mem
    intro w _ i
    exact Fin.elim0 i
  simp [count, hU, greedyCount, Perm]

private theorem countedRow_coeff {n k : ℕ} (hk : k ≤ n) :
    (countedRow n).coeff k = (count n k : ℚ) := by
  unfold countedRow
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [show (count n k : Polynomial ℚ) = C (count n k : ℚ) by simp]
    simp
  · intro j _ hj
    rw [show (count n j : Polynomial ℚ) = C (count n j : ℚ) by simp]
    simp [Polynomial.coeff_X_pow, Ne.symm hj]
  · intro h
    exact False.elim <| h (Finset.mem_range.mpr (by omega))

private theorem B_ne_zero (n : ℕ) : B n ≠ 0 := by unfold B; positivity

private theorem B_factor (a b : ℕ) :
    B (a+b) = ((2*(a+b)).choose (2*b) : ℚ) * B a * B b := by
  have hc : ((2*a+2*b).factorial : ℚ) =
      ((2*a+2*b).choose (2*b) : ℚ) * (2*a).factorial * (2*b).factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial (2*a) (2*b)).symm
  unfold B
  rw [Nat.mul_add, hc, pow_add]
  field_simp

noncomputable def eulerSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (euler n : ℚ) / B n

private theorem moment_series (n : ℕ) :
    momentRow n = C (B n) *
      PowerSeries.coeff n (numerator * PowerSeries.map C eulerSeries) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa using hj
  have h := B_factor (n-j) j
  rw [Nat.sub_add_cancel hj'] at h
  simp only [numerator, eulerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  have hs : B n * (1/B j) * (euler (n-j) / B (n-j)) =
      (((2*n).choose (2*j) * euler (n-j) : ℕ) : ℚ) := by
    rw [h]
    push_cast
    field_simp [B_ne_zero]
  have hC : (((2*n).choose (2*j) * euler (n-j) : ℕ) : Polynomial ℚ) =
      C (B n) * C (1/B j) * C (euler (n-j) / B (n-j)) := by
    rw [← map_mul, ← map_mul, hs]
    simp
  rw [hC]
  ring

def evalZero : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0

private theorem eval_numerator : PowerSeries.map evalZero numerator = Fneg := by
  ext n
  simp [evalZero, numerator, Fneg, div_eq_inv_mul, mul_comm]

private theorem eval_countedRow (n : ℕ) :
    evalZero (countedRow n) = if n = 0 then 1 else 0 := by
  have h : evalZero (countedRow n) = (countedRow n).coeff 0 :=
    (Polynomial.coeff_zero_eq_eval_zero _).symm
  rw [h, countedRow_coeff (Nat.zero_le n)]
  cases n with
  | zero => simp [count_zero_zero]
  | succ n => simp [count_zero_succ]

private theorem eulerSeries_eq_inv (h : MarkedMoments) : eulerSeries = Fneg⁻¹ := by
  have hmap : PowerSeries.map evalZero (PowerSeries.map C eulerSeries) = eulerSeries := by
    ext n
    simp [evalZero]
  have hprod : Fneg * eulerSeries = 1 := by
    rw [← eval_numerator, ← hmap, ← map_mul]
    ext n
    have hh := congrArg evalZero ((row_from_moments h n).trans (moment_series n))
    rw [eval_countedRow, map_mul] at hh
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_one]
    have hC : evalZero (C (B n)) = B n := by simp [evalZero]
    rw [hC] at hh
    by_cases hn : n = 0
    · subst n
      simpa [B] using hh.symm
    · simp [hn] at hh ⊢
      exact hh.resolve_left (B_ne_zero n)
  have hc : PowerSeries.constantCoeff Fneg ≠ 0 := by simp [Fneg, B]
  calc
    eulerSeries = (Fneg⁻¹ * Fneg) * eulerSeries := by
      rw [PowerSeries.inv_mul_cancel _ hc, one_mul]
    _ = Fneg⁻¹ := by rw [mul_assoc, hprod, mul_one]

/-- The marked-component bijection alone implies the exact generating-function
conjecture, including its secant-number normalization. -/
theorem of_marked_moments (h : MarkedMoments) : CritzerConjecture := by
  intro n k hk
  rw [← countedRow_coeff hk, row_from_moments h, moment_series, eulerSeries_eq_inv h]
  rfl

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

namespace A117414

open Finset

private theorem greedy_length (f : ℕ) (w : List Stroke) :
    (greedyBlocks f w).length = greedyCount f w := by
  induction f generalizing w with
  | zero => rfl
  | succ f ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      simp only [greedyBlocks,greedyCount,List.length_cons,ih,lastBelow,Nat.add_comm]

private theorem greedy_le (f : ℕ) (w : List Stroke) : greedyCount f w ≤ f := by
  induction f generalizing w with
  | zero => rfl
  | succ f ih =>
    cases w with
    | nil => exact Nat.zero_le _
    | cons a w =>
      simp only [greedyCount]
      rw [Nat.add_comm]
      exact Nat.succ_le_succ (ih _)

def componentStarts (w : List Stroke) : Finset ℕ :=
  ((components w).map initial).toFinset

private theorem mem_componentStarts (w : List Stroke) (x : ℕ) :
    x ∈ componentStarts w ↔ markPresent w x := by
  simp [componentStarts,markPresent]

theorem card_componentStarts {w : List Stroke} (hw : ValidWord w) :
    (componentStarts w).card = greedyCount w.length w := by
  have desc : ((components w).map initial).Pairwise (· > ·) :=
    List.pairwise_map.mpr (starts_decrease (components_spec hw).1)
  rw [componentStarts,List.toFinset_card_of_nodup (desc.imp (fun h => ne_of_gt h)),List.length_map]
  exact greedy_length _ _

/-- Choose the marked components by their distinct initial labels. -/
noncomputable def marksEquivSubsets (S : Finset ℕ) (j : ℕ) :
    MarkedObjects S j ≃ (Σ w : WordOn S, ↥((componentStarts w.val).powersetCard j)) where
  toFun m := by
    refine ⟨⟨m.val.1,m.property.1,m.property.2.1⟩,m.val.2.toFinset,?_⟩
    obtain ⟨_,_,hxs,hm,hj⟩ := m.property
    apply Finset.mem_powersetCard.mpr
    refine ⟨fun x hx => (mem_componentStarts _ _).mpr (hm x (List.mem_toFinset.mp hx)),?_⟩
    rw [List.toFinset_card_of_nodup (hxs.imp (fun h => ne_of_lt h)),hj]
  invFun m := by
    refine ⟨(m.1.val,m.2.val.sort (· ≤ ·)),m.1.property.1,m.1.property.2,m.2.val.sortedLT_sort.pairwise,?_⟩
    obtain ⟨hsub,hlen⟩ := Finset.mem_powersetCard.mp m.2.property
    refine ⟨?_,by simpa using hlen⟩
    intro x hx
    exact (mem_componentStarts _ x).mp (hsub (by simpa using hx))
  left_inv m := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    have hxs := m.property.2.2.1
    exact (List.toFinset_sort (· ≤ ·) (hxs.imp (fun h => ne_of_lt h))).mpr (hxs.imp (fun h => le_of_lt h))
  right_inv m := by
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    exact Finset.sort_toFinset _ _

/-- Group permutations by the number of components, recovering the binomial moment. -/
theorem moment_as_sum (n j : ℕ) :
    (∑ k ∈ range (n+1), count n k * k.choose j) =
      ∑ p ∈ upDownPerms n, (greedyCount n (pairs p)).choose j := by
  classical
  let g : Perm n → ℕ := fun p => greedyCount n (pairs p)
  have hm : ∀ p ∈ upDownPerms n, g p ∈ range (n+1) := fun p _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (greedy_le n _))
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun p => (g p).choose j)]
  apply Finset.sum_congr rfl
  intro k _
  change ((upDownPerms n).filter (fun p => g p = k)).card * k.choose j = _
  rw [← Finset.sum_const_nat (s := (upDownPerms n).filter (fun p => g p = k)) (m := k.choose j)]
  intro p hp
  rw [(Finset.mem_filter.mp hp).2]

end A117414

namespace A117414

open Finset

/-- List all labels in the order used by the sorted adjacent pairs. -/
private def endpoints : List Stroke → List ℕ
  | [] => []
  | p::ps => p.1 :: p.2 :: endpoints ps

private def adjacentPairs : List ℕ → List Stroke
  | a::b::l => (a,b)::adjacentPairs l
  | _ => []

private theorem endpoints_length (u : List Stroke) : (endpoints u).length = 2*u.length := by
  induction u with
  | nil => rfl
  | cons p u ih => simp [endpoints,ih]; omega

private theorem endpoints_letters (u : List Stroke) : (endpoints u : Multiset ℕ) = letters u := by
  induction u with
  | nil => rfl
  | cons p u ih => simp only [endpoints,letters,← Multiset.cons_coe,ih,Multiset.cons_add,Multiset.singleton_add]

private theorem adjacent_endpoints (u : List Stroke) : adjacentPairs (endpoints u) = u := by
  induction u with
  | nil => rfl
  | cons p u ih => simp [endpoints,adjacentPairs,ih]

private theorem endpoints_adjacent : ∀ l : List ℕ, ∀ j : ℕ, l.length = 2*j →
    endpoints (adjacentPairs l) = l
  | [], _, _ => rfl
  | [_], j, h => by simp at h; omega
  | a::b::l, j, h => by
    have len : l.length=2*(j-1) := by simp at h; omega
    simp [endpoints,adjacentPairs,endpoints_adjacent l (j-1) len]

private theorem mem_endpoints (x : ℕ) (u : List Stroke) :
    x ∈ endpoints u ↔ ∃ p ∈ u, x=p.1 ∨ x=p.2 := by
  induction u with
  | nil => simp [endpoints]
  | cons p u ih => simp [endpoints,ih,or_assoc]

private theorem pair_ascends {u : List Stroke} (hr : RisingPairs u) : ∀ q∈u, q.1<q.2 := by
  induction u with
  | nil => simp
  | cons a u ih => exact List.forall_mem_cons.mpr ⟨hr.1,ih hr.2.2⟩

private theorem rising_sorted (u : List Stroke) :
    RisingPairs u ↔ (endpoints u).Pairwise (· < ·) := by
  induction u with
  | nil => simp [RisingPairs,endpoints]
  | cons p u ih =>
    simp only [RisingPairs,endpoints,List.pairwise_cons,List.forall_mem_cons,←ih]
    constructor
    · rintro ⟨hp,hl,hr⟩
      have second : ∀ x∈endpoints u, p.2<x := by
        intro x hx
        obtain ⟨q,hq,rfl|rfl⟩ := (mem_endpoints x u).mp hx
        · exact hl q hq
        · exact (hl q hq).trans (pair_ascends hr q hq)
      exact ⟨⟨hp,fun x hx => hp.trans (second x hx)⟩,second,hr⟩
    · rintro ⟨⟨hp,_⟩,hs,hr⟩
      exact ⟨hp,fun q hq => hs _ ((mem_endpoints _ _).mpr ⟨q,hq,Or.inl rfl⟩),hr⟩

private def unusedParts (S : Finset ℕ) (j : ℕ) :=
  Σ d : ↥(S.powersetCard (2*j)), WordOn (S \ d.val)

private theorem parts_ext {S : Finset ℕ} {j : ℕ} {a b : unusedParts S j}
    (h : a.1.val=b.1.val) (hu : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨a,u⟩
  rcases b with ⟨b,v⟩
  have he : a=b := Subtype.ext h
  subst b
  exact congrArg (Sigma.mk a) (Subtype.ext hu)

private theorem sorted_val {u : List Stroke} (hr : RisingPairs u) :
    (endpoints u).toFinset.val = letters u := by
  have nd : (endpoints u).Nodup := ((rising_sorted u).mp hr).imp (fun h => ne_of_lt h)
  rw [← List.toFinset_eq nd]
  exact endpoints_letters u

private def codedParts (S : Finset ℕ) (j : ℕ) (m : CodedObjects S j) : unusedParts S j := by
  let w := m.val.1
  let u := m.val.2
  have hw : ValidWord w := m.property.1
  have hs : letters u+letters w=S.val := m.property.2.1
  have hr : RisingPairs u := m.property.2.2.1
  have hj : u.length=j := m.property.2.2.2
  let t := (endpoints u).toFinset
  have hval : t.val = letters u := sorted_val hr
  have hle : t.val ≤ S.val := by rw [hval,←hs]; exact Multiset.le_add_right _ _
  have hlen : t.card=2*j := by
    rw [show t.card=(endpoints u).length from
      List.toFinset_card_of_nodup (((rising_sorted u).mp hr).imp (fun h => ne_of_lt h)),
      endpoints_length,hj]
  refine ⟨⟨t,Finset.mem_powersetCard.mpr ⟨Finset.val_le_iff.mp hle,hlen⟩⟩,w,hw,?_⟩
  change letters w=(S \ t).val
  rw [Finset.sdiff_val,←hs,hval,add_tsub_cancel_left]

private theorem codedParts_injective (S : Finset ℕ) (j : ℕ) : Function.Injective (codedParts S j) := by
  rintro ⟨⟨w,u⟩,hw,hs,hr,hj⟩ ⟨⟨w',u'⟩,hw',hs',hr',hj'⟩ he
  have hset : (endpoints u).toFinset=(endpoints u').toFinset := congrArg (fun t => t.1.val) he
  have hword : w=w' := congrArg (fun t => t.2.val) he
  have hae : endpoints u = endpoints u' := by
    apply List.SortedLT.eq_of_mem_iff ((rising_sorted u).mp hr).sortedLT ((rising_sorted u').mp hr').sortedLT
    intro x
    simpa using (show x∈(endpoints u).toFinset ↔ x∈(endpoints u').toFinset from hset ▸ Iff.rfl)
  apply Subtype.ext
  exact Prod.ext hword (by simpa only [adjacent_endpoints] using congrArg adjacentPairs hae)

private theorem codedParts_surjective (S : Finset ℕ) (j : ℕ) : Function.Surjective (codedParts S j) := by
  rintro ⟨⟨d,hd⟩,⟨w,hw,hwv⟩⟩
  obtain ⟨hsub,hlen⟩ := Finset.mem_powersetCard.mp hd
  let u := adjacentPairs d.sort
  have he : endpoints u=d.sort := endpoints_adjacent d.sort j (by simpa using hlen)
  have hv : letters u=d.val := by rw [← endpoints_letters,he,Finset.sort_eq]
  have hr : RisingPairs u := (rising_sorted u).mpr (he ▸ d.sortedLT_sort.pairwise)
  have hj : u.length=j := by
    have h := congrArg List.length he
    rw [endpoints_length,Finset.length_sort,hlen] at h
    omega
  have hall : letters u + letters w = S.val := by
    rw [hv,hwv,Finset.sdiff_val,add_comm,tsub_add_cancel_of_le (Finset.val_le_iff.mpr hsub)]
  refine ⟨⟨(w,u),hw,hall,hr,hj⟩,parts_ext ?_ rfl⟩
  change (endpoints u).toFinset=d
  rw [he,Finset.sort_toFinset]

/-- The removed labels form a subset of cardinality 2j, whose increasing
order uniquely reconstructs every deleted adjacent pair. -/
noncomputable def codedEquivSubsets (S : Finset ℕ) (j : ℕ) :
    CodedObjects S j ≃ (Σ d : ↥(S.powersetCard (2*j)), WordOn (S \ d.val)) :=
  Equiv.ofBijective (codedParts S j) ⟨codedParts_injective S j,codedParts_surjective S j⟩

end A117414

namespace A117414

open Finset

private noncomputable def permMembership (n : ℕ) :
    ↥(upDownPerms n) ≃ {p : Perm n // UpDown p} := by
  classical
  exact Equiv.subtypeEquivRight (fun p => by simp [upDownPerms])

private theorem cardinalMoments
    (pe : ∀ {n : ℕ} (S : Finset ℕ), S.card=2*n → {p : Perm n // UpDown p} ≃ WordOn S)
    (pre : ∀ {n : ℕ} (p : {p : Perm n // UpDown p}),
      (pe (range (2*n)) (card_range _) p).val = pairs p.val)
    (cs : List Stroke → Finset ℕ)
    (hcs : ∀ {w : List Stroke}, ValidWord w → (cs w).card=greedyCount w.length w)
    (me : ∀(S : Finset ℕ) (j : ℕ),
      MarkedObjects S j ≃ (Σ w : WordOn S, ↥((cs w.val).powersetCard j)))
    (ce : ∀(S : Finset ℕ) (j : ℕ),
      CodedObjects S j ≃ (Σ d : ↥(S.powersetCard (2*j)), WordOn (S \ d.val)))
    (mom : ∀ n j : ℕ, (∑ k ∈ range (n+1), count n k * k.choose j) =
      ∑ p ∈ upDownPerms n, (greedyCount n (pairs p)).choose j) : MarkedMoments := by
  classical
  intro n j hj
  let S := range (2*n)
  have hs : S.card=2*n := card_range _
  let e := (permMembership n).trans (pe S hs)
  let _ : Fintype (WordOn S) := Fintype.ofEquiv ↥(upDownPerms n) e
  have hlhs : Nat.card (MarkedObjects S j) =
      ∑ p ∈ upDownPerms n, (greedyCount n (pairs p)).choose j := by
    rw [Nat.card_congr (me S j),Nat.card_sigma]
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard]
    rw [←Equiv.sum_comp e]
    rw [←Finset.sum_attach (upDownPerms n)]
    apply Finset.sum_congr (by simp)
    intro p _
    have hpair : (e p).val = pairs p.val := pre (permMembership n p)
    have h := hcs (e p).property.1
    rw [h,hpair]
    simp [pairs]
  let D := ↥(S.powersetCard (2*j))
  have hdsize (d : D) : (S \ d.val).card=2*(n-j) := by
    obtain ⟨hsub,hd⟩ := mem_powersetCard.mp d.property
    rw [card_sdiff_of_subset hsub,hs,hd]; omega
  let e' (d : D) := (permMembership (n-j)).trans (pe (S \ d.val) (hdsize d))
  let _ (d : D) : Fintype (WordOn (S \ d.val)) := Fintype.ofEquiv ↥(upDownPerms (n-j)) (e' d)
  have hrhs : Nat.card (CodedObjects S j) = (2*n).choose (2*j) * euler (n-j) := by
    rw [Nat.card_congr (ce S j),Nat.card_sigma]
    have hf (d : D) : Nat.card (WordOn (S \ d.val)) = euler (n-j) := by
      rw [Nat.card_congr (e' d).symm]; simp [euler,Nat.card_eq_fintype_card]
    simp only [hf,Finset.sum_const,Finset.card_univ,Fintype.card_coe,Finset.card_powersetCard,
      hs,nsmul_eq_mul]
    rfl
  rw [mom,←hlhs,Nat.card_congr (arbitrary_mark_bijection S j),hrhs]

end A117414

namespace A117414

/-- Every entry of A117414 counts alternating permutations with the specified
number of greedy cyclically alternating components. -/
theorem critzer_all : CritzerConjecture :=
  of_marked_moments (cardinalMoments @permEquivWordOn @permEquivWordOn_range componentStarts
    @card_componentStarts marksEquivSubsets codedEquivSubsets moment_as_sum)

end A117414

#print axioms A117414.arbitrary_mark_bijection
#print axioms A117414.critzer_all
