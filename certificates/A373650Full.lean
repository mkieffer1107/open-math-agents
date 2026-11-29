import Mathlib

/-!
# A373650 counterexample at 72 and 37

The group classifications for orders 73, 74, 75 and 76 are from the Smallgroups
contributors, commit ac10670581519957a3e3a7c8e1eae0ec44406954. Its original
modules carry Apache 2.0 notices. This certificate adapts their proofs to
Lean 4.33.1 and supplies the quotient-count comparison for OEIS A373650.
Exact group-count statement originally formalized by @Trlstanc in PR #112175.
https://github.com/lixiang90/smallgroups/tree/ac10670581519957a3e3a7c8e1eae0ec44406954
-/

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/-!
# OEIS A373650: modular residue conjecture for consecutive group counts

Source: https://oeis.org/A373650

OEIS A373650 consists of integers `k` such that there are exactly `i` groups
of order `k + i` up to isomorphism for `i = 1, 2, 3, 4`.

In a May 2025 comment on A373650, Robin Jones conjectured that for every prime
`p > 3`, no term of A373650 is congruent to `p - 2` modulo `p`.
-/

namespace OMA.S_oeis_a373650

/-- Two group structures on `Fin n` are isomorphic if there is a `MulEquiv` between them. -/
def groupIsoSetoid (n : ℕ) : Setoid (Group (Fin n)) where
  r g₁ g₂ := Nonempty (@MulEquiv (Fin n) (Fin n) g₁.toMul g₂.toMul)
  iseqv :=
    { refl := fun g => ⟨@MulEquiv.refl (Fin n) g.toMul⟩
      symm := fun {g₁ g₂} ⟨e⟩ => ⟨@MulEquiv.symm (Fin n) (Fin n) g₁.toMul g₂.toMul e⟩
      trans := fun {g₁ g₂ g₃} ⟨e₁⟩ ⟨e₂⟩ =>
        ⟨@MulEquiv.trans (Fin n) (Fin n) (Fin n) g₁.toMul g₂.toMul g₃.toMul e₁ e₂⟩ }

/-- The number of groups of order `n` up to isomorphism (OEIS A000001). -/
noncomputable def numGroups (n : ℕ) : ℕ :=
  Nat.card (Quotient (groupIsoSetoid n))

/-- Membership in OEIS A373650: there are `i` groups of order `k + i` up to isomorphism
for `i = 1, 2, 3, 4`. -/
def isTerm (k : ℕ) : Prop :=
  numGroups (k + 1) = 1 ∧
  numGroups (k + 2) = 2 ∧
  numGroups (k + 3) = 3 ∧
  numGroups (k + 4) = 4

end OMA.S_oeis_a373650

section

/- Original module Smallgroups.UsefulTheorems.PrimeOrderCyclic -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/



/-!
# Groups of prime order are cyclic

This file proves the basic structural fact underpinning the classification of groups
of prime order: **a finite group whose order is a prime number is cyclic**.

Although Mathlib already provides `isCyclic_of_prime_card`, we give a short
self-contained proof here (via Lagrange's theorem on the order of an element) so that the
`Classifications` files can be built on a single, named entry point inside this project.

## Main results

* `Smallgroups.isCyclic_of_card_eq_prime` :
  if `Nat.card G = p` with `p` prime, then `G` is cyclic.
* `Smallgroups.orderOf_eq_card_of_card_eq_prime` :
  in such a group every non-identity element has order equal to the whole group.
-/

namespace Smallgroups

variable {G : Type*} [Group G]

/-- In a group of prime order `p`, any non-identity element has order exactly `p`.

This is the heart of the argument: by Lagrange's theorem the order of an element divides
`p`, and being prime it is either `1` or `p`; only the identity has order `1`. -/
theorem orderOf_eq_card_of_card_eq_prime {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p)
    {g : G} (hg : g ≠ 1) : orderOf g = p := by
  have hdvd : orderOf g ∣ p := hcard ▸ orderOf_dvd_natCard g
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
  · exact absurd (orderOf_eq_one_iff.mp h1) hg
  · exact hp'

/-- **A finite group of prime order is cyclic.**

If `Nat.card G = p` for a prime `p`, then `G` is cyclic, generated by any of its
non-identity elements. -/
theorem isCyclic_of_card_eq_prime {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p) :
    IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
  have : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hp.one_lt)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine isCyclic_of_orderOf_eq_card g ?_
  rw [orderOf_eq_card_of_card_eq_prime hp hcard hg, hcard]

end Smallgroups

end


section

/- Original module Smallgroups.UsefulTheorems.PrimeOrderClassification -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/




/-!
# Reusable engine for single-class classifications

Many small orders (`1` and every prime) have a *unique* group up to isomorphism, namely a cyclic
group.  This file provides the shared machinery the per-order files specialise:

* `CyclicRep n = Multiplicative (ZMod n)` — the cyclic group `ℤ/n` as a multiplicative group,
  used as the canonical representative.
* `card_cyclicRep` — it has order `n`.
* `cyclicRep_classification` — a cyclic group of order `n` is isomorphic to `CyclicRep n`.
* `prime_classification`, `prime_isCyclic`, `prime_unique` — the prime-order specialisations.
* `singleReps` / `singleReps_distinct` — the `Fin 1`-indexed list of representatives used to state
  the (vacuous) distinctness theorem for single-class classifications.
-/

namespace Smallgroups.UsefulTheorems

/-- The cyclic group `ℤ/n`, written multiplicatively. Canonical representative of a cyclic
isomorphism class. -/
abbrev CyclicRep (n : ℕ) : Type := Multiplicative (ZMod n)

/-- `CyclicRep n` has order `n` (for `n ≠ 0`). -/
theorem card_cyclicRep {n : ℕ} (hn : n ≠ 0) : Nat.card (CyclicRep n) = n := by
  haveI : NeZero n := ⟨hn⟩
  simp [CyclicRep, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- **Core classification.** A cyclic group of order `n` is isomorphic to `CyclicRep n = ℤ/n`. -/
theorem cyclicRep_classification {G : Type*} [Group G] [IsCyclic G] {n : ℕ} (hn : n ≠ 0)
    (h : Nat.card G = n) : Nonempty (G ≃* CyclicRep n) :=
  ⟨mulEquivOfCyclicCardEq (h.trans (card_cyclicRep hn).symm)⟩

/-- A group of prime order is isomorphic to `CyclicRep p = ℤ/p`. -/
theorem prime_classification {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (h : Nat.card G = p) : Nonempty (G ≃* CyclicRep p) :=
  haveI : IsCyclic G := Smallgroups.isCyclic_of_card_eq_prime hp h
  cyclicRep_classification hp.ne_zero h

/-- A group of prime order is cyclic. -/
theorem prime_isCyclic {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (h : Nat.card G = p) :
    IsCyclic G :=
  Smallgroups.isCyclic_of_card_eq_prime hp h

/-- Any two groups of the same prime order are isomorphic. -/
theorem prime_unique {G H : Type*} [Group G] [Group H] {p : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p) (hH : Nat.card H = p) : Nonempty (G ≃* H) :=
  haveI : Fact p.Prime := ⟨hp⟩
  ⟨mulEquivOfPrimeCardEq hG hH⟩

/-! ### Distinctness scaffolding for single-class orders

When a classification has a single representative `R`, we index the representatives by `Fin 1`.
The distinctness statement "distinct representatives are non-isomorphic" is then vacuously true. -/

/-- The `Fin 1`-indexed family of representatives of a single-class classification. -/
abbrev singleReps (R : Type) : Fin 1 → Type := fun _ => R

instance instGroupSingleReps (R : Type) [Group R] (i : Fin 1) : Group (singleReps R i) :=
  inferInstanceAs (Group R)

/-- **Distinctness (vacuous).** With a single representative there are no two distinct indices, so
the representatives are pairwise non-isomorphic by default. -/
theorem singleReps_distinct (R : Type) [Group R] {i j : Fin 1} (hij : i ≠ j) :
    ¬ Nonempty (singleReps R i ≃* singleReps R j) :=
  absurd (Subsingleton.elim i j) hij

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.UsefulTheorems.CenterInvariant -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/






/-!
# Center cardinality as a group invariant

The cardinality of the center `Z(G)` is preserved by group isomorphisms. Groups with different
center cardinalities are non-isomorphic. This gives a simple and widely applicable distinctness
tool for classification.

## Main results

* `card_center_eq_of_mulEquiv` — center cardinality is an isomorphism invariant
* `not_nonempty_mulEquiv_of_card_center_ne` — different center sizes ⇒ non-isomorphic
* `not_nonempty_mulEquiv_of_center_not_mulEquiv` — non-isomorphic centers ⇒ non-isomorphic groups
* `pairwise_disjoint_of_card_center_ne` — disjointness by center cardinality
* `pairwise_disjoint_of_center_not_iso` — disjointness by center isomorphism class
* `card_center_eq_card_of_comm` — center of a commutative group equals the whole group
* `card_center_prod` — `|Z(G × H)| = |Z(G)| · |Z(H)|`
* `card_center_bot` — `|Z(G)| = 1` when the center is trivial
-/

namespace Smallgroups.UsefulTheorems

open Subgroup

/-- The center cardinality is preserved by group isomorphisms. -/
theorem card_center_eq_of_mulEquiv {H K : Type*} [Group H] [Group K] (e : H ≃* K) :
    Nat.card (center H) = Nat.card (center K) :=
  Nat.card_congr (centerCongr e).toEquiv

/-- Groups with different center cardinalities are non-isomorphic. -/
theorem not_nonempty_mulEquiv_of_card_center_ne {H K : Type*} [Group H] [Group K]
    (h : Nat.card (center H) ≠ Nat.card (center K)) :
    ¬ Nonempty (H ≃* K) := by
  rintro ⟨e⟩
  exact h (card_center_eq_of_mulEquiv e)

/-- The center of a commutative group is the whole group. -/
theorem card_center_eq_card_of_comm (H : Type*) [Group H] (hcomm : ∀ a b : H, a * b = b * a) :
    Nat.card (center H) = Nat.card H := by
  have : center H = ⊤ := by
    rw [eq_top_iff']; intro x; rw [mem_center_iff]; intro g; exact hcomm g x
  rw [this, Subgroup.card_top]

/-- The center of a product is the product of the centers. -/
theorem card_center_prod (H K : Type*) [Group H] [Group K] :
    Nat.card (center (H × K)) =
      Nat.card (center H) * Nat.card (center K) := by
  rw [Subgroup.center_prod,
    Nat.card_congr (Subgroup.prodEquiv (center H) (center K)).toEquiv,
    Nat.card_prod]

/-- When the center is trivial, its cardinality is `1`. -/
theorem card_center_of_eq_bot {G : Type*} [Group G] (h : center G = ⊥) :
    Nat.card (center G) = 1 := by
  rw [h, Subgroup.card_bot]

/-- Groups with different center cardinalities are in disjoint invariant classes.
    Supplies the `hdisj` hypothesis of `PairwiseNonMulEquiv.sigma` or
    the `hinv` hypothesis of `PairwiseNonMulEquiv.of_invariant`. -/
theorem pairwise_disjoint_of_card_center_ne {ι κ : Type*} {A : ι → Type}
    {B : κ → Type} [∀ i, Group (A i)] [∀ j, Group (B j)]
    (cA : ι → ℕ) (cB : κ → ℕ)
    (hA : ∀ i, Nat.card (Subgroup.center (A i)) = cA i)
    (hB : ∀ j, Nat.card (Subgroup.center (B j)) = cB j)
    (hne : ∀ i j, cA i ≠ cB j) :
    ∀ i j, ¬ Nonempty (A i ≃* B j) :=
  fun i j => not_nonempty_mulEquiv_of_card_center_ne (by rw [hA, hB]; exact hne i j)

/-- Groups whose centers are non-isomorphic are themselves non-isomorphic.
    The center, as a group up to isomorphism, is an invariant of the group. -/
theorem not_nonempty_mulEquiv_of_center_not_mulEquiv {H K : Type*} [Group H] [Group K]
    (h : ¬ Nonempty (Subgroup.center H ≃* Subgroup.center K)) :
    ¬ Nonempty (H ≃* K) := by
  rintro ⟨e⟩
  apply h
  exact ⟨centerCongr e⟩

/-- Groups whose centers are non-isomorphic are in disjoint invariant classes.
    Supplies the `hdisj` hypothesis of `PairwiseNonMulEquiv.sigma` or
    the `hinv` hypothesis of `PairwiseNonMulEquiv.of_invariant`. -/
theorem pairwise_disjoint_of_center_not_iso {ι κ : Type*} {A : ι → Type}
    {B : κ → Type} [∀ i, Group (A i)] [∀ j, Group (B j)]
    (hne : ∀ i j, ¬ Nonempty (Subgroup.center (A i) ≃* Subgroup.center (B j))) :
    ∀ i j, ¬ Nonempty (A i ≃* B j) :=
  fun i j => not_nonempty_mulEquiv_of_center_not_mulEquiv (hne i j)

/-- **The center of a nontrivial finite p-group is nontrivial.**
If `G` is a finite group whose order is `p ^ n` with `0 < n` and `p` prime, then the center
`Z(G)` contains more than one element (i.e. there exists a nontrivial central element). -/
theorem center_nontrivial_of_card_prime_pow {G : Type*} [Group G] [Finite G] {p n : ℕ}
    [Fact p.Prime] (hcard : Nat.card G = p ^ n) (hn : 0 < n) :
    Nontrivial (Subgroup.center G) := by
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  haveI : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact Nat.one_lt_pow hn.ne' (Fact.out (p := p.Prime)).one_lt
  exact hG.center_nontrivial

/-- A finite group is abelian iff its center is the whole group. -/
theorem center_eq_top_iff {G : Type*} [Group G] :
    Subgroup.center G = ⊤ ↔ (∀ a b : G, a * b = b * a) := by
  constructor
  · intro h a b
    have ha : a ∈ Subgroup.center G := by rw [h]; exact Subgroup.mem_top a
    rw [Subgroup.mem_center_iff] at ha
    exact (ha b).symm
  · intro hcomm
    rw [Subgroup.eq_top_iff']
    intro a
    rw [Subgroup.mem_center_iff]
    intro g
    exact hcomm g a

/-- A finite group is abelian iff the cardinality of its center equals the cardinality of the
whole group. -/
theorem card_center_eq_card_iff {G : Type*} [Group G] [Finite G] :
    Nat.card (Subgroup.center G) = Nat.card G ↔ (∀ a b : G, a * b = b * a) := by
  constructor
  · intro h
    have h_top : Subgroup.center G = ⊤ := Subgroup.eq_top_of_card_eq _ h
    exact center_eq_top_iff.mp h_top
  · exact card_center_eq_card_of_comm G

/-- If the quotient of a group by its center is cyclic, then the group is abelian.  In particular,
the quotient by the center of a non-abelian group cannot be a nontrivial cyclic group. -/
theorem comm_of_cyclic_center_quotient {G : Type*} [Group G]
    [IsCyclic (G ⧸ Subgroup.center G)] (a b : G) : a * b = b * a := by
  letI : CommGroup G := commGroupOfCyclicCenterQuotient
    (QuotientGroup.mk' (Subgroup.center G))
    (by rw [QuotientGroup.ker_mk'])
  exact mul_comm a b

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.UsefulTheorems.SemidirectProductClassify -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/



/-!
# Classifying semidirect products by their action

After `SchurZassenhaus.lean` writes a group as `N ⋊[φ] H`, classification reduces to understanding
which actions `φ : H →* MulAut N` give isomorphic groups. This file develops the tools.

The action `φ` is recovered from the group together with its canonical inclusions by
`φ h n = (inr h * inl n * (inr h)⁻¹).left` (`SemidirectProduct.conjAction_eq`), so the
parametrisation is **faithful**: an isomorphism fixing `inl` and `inr` forces `φ = ψ`
(`semidirectProduct_action_inj`).

Two actions give *isomorphic* groups when they lie in the same orbit of `Aut N × Aut H` acting on
`Hom(H, Aut N)` by `(θ, σ) • φ = θ ∘ φ ∘ σ⁻¹` (up to conjugation). The constructive direction is:

* `semidirectProductCongr` — the master constructor: from `θ : N ≃* N'`, `σ : H ≃* H'` and a
  compatibility condition, build `N ⋊[φ] H ≃* N' ⋊[φ'] H'`;
* `semidirectProductCongrAut` — precomposing `φ` with an automorphism of `H` gives an isomorphic
  group;
* `semidirectProductCongrConj` — conjugating the action `φ` by an automorphism `θ` of `N` gives an
  isomorphic group;
* `semidirectProductCongr_eq` — equal actions give (canonically) isomorphic groups.

Together with the faithfulness statement, these reduce the isomorphism problem for `N ⋊ H` to the
orbit problem for `φ`.
-/

namespace Smallgroups.UsefulTheorems

open SemidirectProduct

variable {N N' H H' : Type*} [Group N] [Group N'] [Group H] [Group H']
  {φ ψ : H →* MulAut N} {φ' : H' →* MulAut N'}

/-! ### The master isomorphism constructor -/

/-- **Comparing two semidirect products.** Given isomorphisms `θ : N ≃* N'` and `σ : H ≃* H'`
intertwining the actions (`θ ∘ φ h = φ' (σ h) ∘ θ` for all `h`), the map `(n, h) ↦ (θ n, σ h)` is an
isomorphism `N ⋊[φ] H ≃* N' ⋊[φ'] H'`. -/
noncomputable def semidirectProductCongr (θ : N ≃* N') (σ : H ≃* H')
    (compat : ∀ h, θ.toMonoidHom.comp (φ h).toMonoidHom
      = (φ' (σ h)).toMonoidHom.comp θ.toMonoidHom) :
    SemidirectProduct N H φ ≃* SemidirectProduct N' H' φ' :=
  MulEquiv.ofBijective (SemidirectProduct.map θ.toMonoidHom σ.toMonoidHom compat) <| by
    constructor
    · intro x y hxy
      have hl := congrArg SemidirectProduct.left hxy
      have hr := congrArg SemidirectProduct.right hxy
      exact SemidirectProduct.ext (θ.injective hl) (σ.injective hr)
    · intro z
      refine ⟨⟨θ.symm z.left, σ.symm z.right⟩, SemidirectProduct.ext ?_ ?_⟩
      · simp
      · simp

/-! ### Corollaries: the orbit moves -/

/-- Equal actions give (canonically) isomorphic semidirect products. -/
noncomputable def semidirectProductCongr_eq (h : φ = ψ) :
    SemidirectProduct N H φ ≃* SemidirectProduct N H ψ :=
  semidirectProductCongr (MulEquiv.refl N) (MulEquiv.refl H) (by subst h; intro g; ext n; rfl)

/-- **Precomposing the action with an automorphism of `H`.** For `σ : H ≃* H`,
`N ⋊[φ ∘ σ] H ≃* N ⋊[φ] H`. -/
noncomputable def semidirectProductCongrAut (σ : H ≃* H) :
    SemidirectProduct N H (φ.comp σ.toMonoidHom) ≃* SemidirectProduct N H φ :=
  semidirectProductCongr (MulEquiv.refl N) σ (by intro h; ext n; rfl)

/-- **Conjugating the action by an automorphism of `N`.** For `θ : N ≃* N`, conjugating `φ` by `θ`
gives an isomorphic group: `N ⋊[φ] H ≃* N ⋊[θ φ θ⁻¹] H`. -/
noncomputable def semidirectProductCongrConj (θ : N ≃* N) :
    SemidirectProduct N H φ ≃* SemidirectProduct N H ((MulAut.conj θ).toMonoidHom.comp φ) :=
  semidirectProductCongr θ (MulEquiv.refl H) (by
    intro h; ext n
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.refl_apply]
    simp [MulAut.conj_apply])

/-! ### Faithfulness: the action is recovered from the group -/

/-- The action is recovered from the group structure: `φ h n` is the `N`-part of the conjugate
`inr h * inl n * (inr h)⁻¹`. -/
theorem conjAction_eq (h : H) (n : N) :
    φ h n = (inr h * inl n * inr h⁻¹ : SemidirectProduct N H φ).left := by
  rw [← SemidirectProduct.inl_aut]
  rfl

/-- **Faithfulness / the parametrisation is one-to-one.** An isomorphism `N ⋊[φ] H ≃* N ⋊[ψ] H`
fixing the canonical inclusions `inl` and `inr` forces the actions to agree. -/
theorem semidirectProduct_action_inj (e : SemidirectProduct N H φ ≃* SemidirectProduct N H ψ)
    (hl : ∀ n, e (inl n) = inl n) (hr : ∀ h, e (inr h) = inr h) : φ = ψ := by
  ext h n
  have key : (inl (φ h n) : SemidirectProduct N H ψ) = inl (ψ h n) := by
    have hcalc : e (inl (φ h n)) = (inl (ψ h n) : SemidirectProduct N H ψ) := by
      rw [SemidirectProduct.inl_aut, map_mul, map_mul, hr, hl, hr, ← SemidirectProduct.inl_aut]
    rwa [hl] at hcalc
  exact SemidirectProduct.inl_inj.mp key

/-! ### A characteristic normal subgroup has a well-defined complement

If `G = N ⋊ H₁ = N ⋊ H₂` (i.e. `H₁` and `H₂` are both complements of the *same* subgroup `N` in
the *same* ambient group `G`) and `N` is characteristic, then `H₁ ≅ H₂`: both realise the quotient
`G ⧸ N`. This does not even need `N` characteristic, just normal — `N.Characteristic` is a
convenient sufficient hypothesis since it gives `N.Normal` for free
(`Subgroup.normal_of_characteristic`), and it is what is available in practice (e.g. `N` is the
unique subgroup of its order, see `characteristic_of_coprime_index` below). -/

/-- **A characteristic subgroup has an isomorphism-unique complement.** If `H₁` and `H₂` are both
complements of the same characteristic subgroup `N` in `G`, then `H₁ ≅ H₂`. -/
theorem IsComplement'.mulEquiv_of_characteristic {G : Type*} [Group G] {N H1 H2 : Subgroup G}
    [N.Characteristic] (h1 : H1.IsComplement' N) (h2 : H2.IsComplement' N) :
    Nonempty (H1 ≃* H2) :=
  ⟨h1.QuotientMulEquiv.symm.trans h2.QuotientMulEquiv⟩

/-! ### Coprime order forces uniqueness, hence characteristic-ness

The hypothesis `N.Characteristic` in the theorem above is easiest to establish, in the
Schur–Zassenhaus setting used throughout this project, via **coprime order**: a normal subgroup
whose order is coprime to its index is the *unique* subgroup of that order, and is therefore fixed
by every automorphism. -/

/-- **A general helper.** A subgroup contained in another of the same (finite) cardinality equals
it. -/
private theorem sg_SemidirectProductClassify_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  apply SetLike.coe_injective
  have hH : Nat.card H = (↑H : Set G).ncard := Nat.card_coe_set_eq (↑H : Set G)
  have hK : Nat.card K = (↑K : Set G).ncard := Nat.card_coe_set_eq (↑K : Set G)
  exact Set.eq_of_subset_of_ncard_le (SetLike.coe_subset_coe.mpr hle) (by omega)

/-- **A normal subgroup with coprime index is the unique subgroup of its order.** If `N` is normal
in the finite group `G` with `Nat.card N` coprime to `N.index`, then any subgroup `K` with
`Nat.card K = Nat.card N` equals `N`. -/
theorem eq_of_normal_of_coprime_index_of_card_eq {G : Type*} [Group G] [Finite G]
    {N K : Subgroup G} [N.Normal] (hcop : Nat.Coprime (Nat.card N) N.index)
    (hK : Nat.card K = Nat.card N) : K = N := by
  have hle : K ≤ N := by
    intro x hx
    have hd1 : Nat.card (K.map (QuotientGroup.mk' N)) ∣ Nat.card K :=
      Subgroup.card_map_dvd K (QuotientGroup.mk' N)
    have hd2 : Nat.card (K.map (QuotientGroup.mk' N)) ∣ N.index := by
      rw [N.index_eq_card]
      exact (K.map (QuotientGroup.mk' N)).card_subgroup_dvd_card
    rw [hK] at hd1
    have h1 : Nat.card (K.map (QuotientGroup.mk' N)) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop hd1 hd2
    have hbot : K.map (QuotientGroup.mk' N) = ⊥ := Subgroup.card_eq_one.mp h1
    have hmem : QuotientGroup.mk' N x ∈ K.map (QuotientGroup.mk' N) :=
      Subgroup.mem_map_of_mem _ hx
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (QuotientGroup.eq_one_iff x).mp hmem
  exact sg_SemidirectProductClassify_eq_of_le_of_card_eq hle (by rw [hK])

/-- **Coprime index implies characteristic.** A normal subgroup whose order is coprime to its
index is characteristic: any automorphism sends it to a normal subgroup of the same order, which
must be itself by uniqueness. -/
theorem characteristic_of_coprime_index {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (hcop : Nat.Coprime (Nat.card N) N.index) : N.Characteristic := by
  refine Subgroup.characteristic_iff_map_eq.mpr fun ϕ => ?_
  haveI : (N.map ϕ.toMonoidHom).Normal :=
    Subgroup.Normal.map ‹N.Normal› ϕ.toMonoidHom ϕ.surjective
  have hcard : Nat.card (N.map ϕ.toMonoidHom) = Nat.card N :=
    Nat.card_congr (Equiv.Set.image ϕ N.carrier ϕ.injective).symm
  have hidx : (N.map ϕ.toMonoidHom).index = N.index := by
    have h1 := (N.map ϕ.toMonoidHom).card_mul_index
    have h2 := N.card_mul_index
    rw [hcard] at h1
    have hpos : 0 < Nat.card N := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
  exact eq_of_normal_of_coprime_index_of_card_eq (hidx ▸ hcop) hcard

/-! ### Transporting `H₁ ≅ H₂` across an abstract isomorphism of semidirect products -/

/-- **The complement of a coprime-order semidirect factor is well-defined up to isomorphism.**
If `Nat.card N` is coprime to `Nat.card H₂`, any isomorphism between `N ⋊[φ₁] H₁` and
`N ⋊[φ₂] H₂` forces `H₁ ≅ H₂`. (Only the target's coprimality is needed: the image of `N`'s copy
in the first group is forced, by uniqueness in the second group, to be `N`'s copy there.) -/
theorem semidirectProduct_congr_range {N H1 H2 : Type*} [Group N] [Group H1] [Group H2]
    [Finite N] [Finite H1] [Finite H2] {φ1 : H1 →* MulAut N} {φ2 : H2 →* MulAut N}
    (hcop2 : Nat.Coprime (Nat.card N) (Nat.card H2))
    (f : SemidirectProduct N H1 φ1 ≃* SemidirectProduct N H2 φ2) :
    Nonempty (H1 ≃* H2) := by
  haveI hfin1 : Finite (SemidirectProduct N H1 φ1) := by
    have : Nat.card (SemidirectProduct N H1 φ1) ≠ 0 := by
      rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
      exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
    exact Nat.finite_of_card_ne_zero this
  haveI hfin2 : Finite (SemidirectProduct N H2 φ2) :=
    Finite.of_equiv _ f.toEquiv
  set N1 : Subgroup (SemidirectProduct N H1 φ1) :=
    (SemidirectProduct.inl : N →* SemidirectProduct N H1 φ1).range with hN1def
  set N2 : Subgroup (SemidirectProduct N H2 φ2) :=
    (SemidirectProduct.inl : N →* SemidirectProduct N H2 φ2).range with hN2def
  haveI hN1normal : N1.Normal := by
    rw [hN1def, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  haveI hN2normal : N2.Normal := by
    rw [hN2def, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  have hcardN1 : Nat.card N1 = Nat.card N :=
    Nat.card_congr (Equiv.ofInjective _ SemidirectProduct.inl_injective).symm
  have hcardN2 : Nat.card N2 = Nat.card N :=
    Nat.card_congr (Equiv.ofInjective _ SemidirectProduct.inl_injective).symm
  have hidx2 : N2.index = Nat.card H2 := by
    have h1 := N2.card_mul_index
    have h2 : Nat.card (SemidirectProduct N H2 φ2) = Nat.card N * Nat.card H2 := by
      rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
    rw [hcardN2, h2] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  have hcop2' : Nat.Coprime (Nat.card N2) N2.index := by rw [hcardN2, hidx2]; exact hcop2
  have hK : Nat.card (N1.map f.toMonoidHom) = Nat.card N2 := by
    rw [hcardN2, ← hcardN1]
    exact Nat.card_congr (Equiv.Set.image f.toMonoidHom N1.carrier f.injective).symm
  haveI hmapNormal : (N1.map f.toMonoidHom).Normal :=
    Subgroup.Normal.map hN1normal f.toMonoidHom f.surjective
  have heq : N1.map f.toMonoidHom = N2 :=
    eq_of_normal_of_coprime_index_of_card_eq hcop2' hK
  have hquot0 : (SemidirectProduct N H1 φ1) ⧸ N1 ≃*
      (SemidirectProduct N H2 φ2) ⧸ (N1.map f.toMonoidHom) :=
    QuotientGroup.congr N1 (N1.map f.toMonoidHom) f rfl
  have hquot : (SemidirectProduct N H1 φ1) ⧸ N1 ≃* (SemidirectProduct N H2 φ2) ⧸ N2 :=
    hquot0.trans (QuotientGroup.quotientMulEquivOfEq heq)
  have hker1 : (SemidirectProduct.rightHom : SemidirectProduct N H1 φ1 →* H1).ker = N1 :=
    (hN1def.trans SemidirectProduct.range_inl_eq_ker_rightHom).symm
  have hker2 : (SemidirectProduct.rightHom : SemidirectProduct N H2 φ2 →* H2).ker = N2 :=
    (hN2def.trans SemidirectProduct.range_inl_eq_ker_rightHom).symm
  have hquotH1 : H1 ≃* (SemidirectProduct N H1 φ1) ⧸ N1 :=
    (QuotientGroup.quotientKerEquivOfSurjective SemidirectProduct.rightHom
      SemidirectProduct.rightHom_surjective).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hker1)
  have hquotH2 : (SemidirectProduct N H2 φ2) ⧸ N2 ≃* H2 :=
    (QuotientGroup.quotientMulEquivOfEq hker2).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective SemidirectProduct.rightHom
        SemidirectProduct.rightHom_surjective)
  exact ⟨hquotH1.trans (hquot.trans hquotH2)⟩

/-- **The normal semidirect factor is well-defined up to isomorphism.** If the normal factors
have the same cardinality and the target normal factor has coprime index, any isomorphism between
the semidirect products forces the normal factors to be isomorphic. -/
theorem semidirectProduct_congr_domain {N1 N2 H1 H2 : Type*}
    [Group N1] [Group N2] [Group H1] [Group H2]
    [Finite N1] [Finite N2] [Finite H1] [Finite H2]
    {φ1 : H1 →* MulAut N1} {φ2 : H2 →* MulAut N2}
    (hcard : Nat.card N1 = Nat.card N2)
    (hcop2 : Nat.Coprime (Nat.card N2) (Nat.card H2))
    (f : SemidirectProduct N1 H1 φ1 ≃* SemidirectProduct N2 H2 φ2) :
    Nonempty (N1 ≃* N2) := by
  haveI hfin1 : Finite (SemidirectProduct N1 H1 φ1) := by
    have : Nat.card (SemidirectProduct N1 H1 φ1) ≠ 0 := by
      rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
      exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
    exact Nat.finite_of_card_ne_zero this
  haveI hfin2 : Finite (SemidirectProduct N2 H2 φ2) :=
    Finite.of_equiv _ f.toEquiv
  set K1 : Subgroup (SemidirectProduct N1 H1 φ1) :=
    (SemidirectProduct.inl : N1 →* SemidirectProduct N1 H1 φ1).range with hK1def
  set K2 : Subgroup (SemidirectProduct N2 H2 φ2) :=
    (SemidirectProduct.inl : N2 →* SemidirectProduct N2 H2 φ2).range with hK2def
  haveI hK1normal : K1.Normal := by
    rw [hK1def, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  haveI hK2normal : K2.Normal := by
    rw [hK2def, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  have hcardK1 : Nat.card K1 = Nat.card N1 :=
    Nat.card_congr (Equiv.ofInjective _ SemidirectProduct.inl_injective).symm
  have hcardK2 : Nat.card K2 = Nat.card N2 :=
    Nat.card_congr (Equiv.ofInjective _ SemidirectProduct.inl_injective).symm
  have hidx2 : K2.index = Nat.card H2 := by
    have h1 := K2.card_mul_index
    have h2 : Nat.card (SemidirectProduct N2 H2 φ2) = Nat.card N2 * Nat.card H2 := by
      rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
    rw [hcardK2, h2] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  have hcop2' : Nat.Coprime (Nat.card K2) K2.index := by
    rw [hcardK2, hidx2]
    exact hcop2
  have hK : Nat.card (K1.map f.toMonoidHom) = Nat.card K2 := by
    rw [hcardK2, ← hcard, ← hcardK1]
    exact Nat.card_congr (Equiv.Set.image f.toMonoidHom K1.carrier f.injective).symm
  haveI hmapNormal : (K1.map f.toMonoidHom).Normal :=
    Subgroup.Normal.map hK1normal f.toMonoidHom f.surjective
  have heq : K1.map f.toMonoidHom = K2 :=
    eq_of_normal_of_coprime_index_of_card_eq hcop2' hK
  let eK1 : N1 ≃* K1 :=
    MonoidHom.ofInjective (SemidirectProduct.inl_injective (φ := φ1))
  let eK2 : N2 ≃* K2 :=
    MonoidHom.ofInjective (SemidirectProduct.inl_injective (φ := φ2))
  exact ⟨eK1.trans ((f.subgroupMap K1).trans ((MulEquiv.subgroupCongr heq).trans eK2.symm))⟩

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.UsefulTheorems.Counting -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/







/-!
# Counting isomorphism classes

This file provides the bookkeeping needed to turn an **exhaustiveness** theorem and a
**distinctness** theorem into a genuine statement about the *number* of isomorphism classes of
groups of a given order.

The number of classes of order `N` is packaged as a `Fin k`-indexed family `rep` of groups
together with the proof `IsClassif N rep` that the family is

* well-formed — each `rep i` has order `N`;
* **complete** (exhaustiveness) — every group of order `N` is isomorphic to some `rep i`;
* **non-redundant** (distinctness) — `rep i ≃* rep j` forces `i = j`.

The headline result is `IsClassif.card_unique`: **the number `k` is well defined**, i.e. any two
such lists for the same order have the same length.  Hence proving `IsClassif N rep` with
`rep : Fin k → Type` is exactly a proof that "there are exactly `k` isomorphism classes of groups
of order `N`", and it is built from the exhaustiveness and distinctness inputs.

`isClassif_one` and `isClassif_two` are the convenient constructors for the one- and two-class
cases used by the per-order files.
-/

namespace Smallgroups.UsefulTheorems

/-- `IsClassif N rep` states that the `Fin k`-indexed family of groups `rep` is a complete list of
pairwise non-isomorphic representatives of the isomorphism classes of groups of order `N`. -/
structure IsClassif (N : ℕ) {k : ℕ} (rep : Fin k → Type) [∀ i, Group (rep i)] : Prop where
  /-- Each representative is a group of order `N`. -/
  card : ∀ i, Nat.card (rep i) = N
  /-- **Exhaustiveness:** every group of order `N` is one of the representatives. -/
  complete : ∀ (G : Type) [Group G], Nat.card G = N → ∃ i, Nonempty (G ≃* rep i)
  /-- **Distinctness:** the representatives are pairwise non-isomorphic. -/
  distinct : ∀ i j, Nonempty (rep i ≃* rep j) → i = j

variable {N k : ℕ} {rep : Fin k → Type} [∀ i, Group (rep i)]

/-- Combining exhaustiveness and distinctness: every group of order `N` is isomorphic to a
**unique** representative. -/
theorem IsClassif.existsUnique (h : IsClassif N rep) (G : Type) [Group G] (hG : Nat.card G = N) :
    ∃! i, Nonempty (G ≃* rep i) := by
  obtain ⟨i, hi⟩ := h.complete G hG
  exact ⟨i, hi, fun j hj => h.distinct j i ⟨hj.some.symm.trans hi.some⟩⟩

/-- **The number of isomorphism classes is well defined.** Any two complete lists of pairwise
non-isomorphic representatives of the groups of order `N` have the same length. -/
theorem IsClassif.card_unique {k' : ℕ} {rep' : Fin k' → Type} [∀ i, Group (rep' i)]
    (h : IsClassif N rep) (h' : IsClassif N rep') : k = k' := by
  -- Map each representative of one list to the (unique) isomorphic representative of the other.
  let f : Fin k → Fin k' := fun i => (h'.complete (rep i) (h.card i)).choose
  let g : Fin k' → Fin k := fun j => (h.complete (rep' j) (h'.card j)).choose
  have hf : ∀ i, Nonempty (rep i ≃* rep' (f i))
  := fun i => (h'.complete (rep i) (h.card i)).choose_spec
  have hg : ∀ j, Nonempty (rep' j ≃* rep (g j))
  := fun j => (h.complete (rep' j) (h'.card j)).choose_spec
  have left : Function.LeftInverse g f := fun i =>
    (h.distinct i (g (f i)) ⟨(hf i).some.trans (hg (f i)).some⟩).symm
  have right : Function.RightInverse g f := fun j =>
    (h'.distinct j (f (g j)) ⟨(hg j).some.trans (hf (g j)).some⟩).symm
  have e : Fin k ≃ Fin k' := ⟨f, g, left, right⟩
  simpa using Fintype.card_congr e

/-! ### Constructors for the one- and two-class cases -/

/-- The one-element representative family. -/
def rep1 (A : Type) : Fin 1 → Type := fun _ => A

instance instGroupRep1 (A : Type) [Group A] : ∀ i, Group (rep1 A i) := fun _ => ‹Group A›

/-- A single representative `A` of order `N` that exhausts the groups of order `N` gives a
one-class classification. -/
theorem isClassif_one {N : ℕ} (A : Type) [Group A] (hA : Nat.card A = N)
    (hcomplete : ∀ (G : Type) [Group G], Nat.card G = N → Nonempty (G ≃* A)) :
    IsClassif N (rep1 A) where
  card _ := hA
  complete G _ hG := ⟨0, hcomplete G hG⟩
  distinct i j _ := Subsingleton.elim i j

/-- Reindexing a classification by an equivalence of the index set. -/
theorem IsClassif.of_perm {N k : ℕ} {rep : Fin k → Type} [∀ i, Group (rep i)]
    (h : IsClassif N rep) (σ : Fin k ≃ Fin k) : IsClassif N (fun i => rep (σ i)) where
  card i := h.card (σ i)
  complete G _ hG :=
    let ⟨i, hi⟩ := h.complete G hG
    ⟨σ.symm i, (σ.apply_symm_apply i).symm ▸ hi⟩
  distinct i j hiso := σ.injective (h.distinct (σ i) (σ j) hiso)

/-- Transporting a classification along pointwise isomorphisms of the representatives. -/
theorem IsClassif.of_equivs {N k : ℕ} {rep rep' : Fin k → Type} [∀ i, Group (rep i)]
    [∀ i, Group (rep' i)] (h : IsClassif N rep) (e : ∀ i, rep' i ≃* rep i) :
    IsClassif N rep' where
  card i := by
    rw [Nat.card_congr (e i).toEquiv]
    exact h.card i
  complete G _ hG :=
    let ⟨i, hi⟩ := h.complete G hG
    ⟨i, ⟨hi.some.trans (e i).symm⟩⟩
  distinct i j hiso := h.distinct i j ⟨((e i).symm.trans hiso.some).trans (e j)⟩

/-- The two-element representative family. -/
def rep2 (A B : Type) : Fin 2 → Type
  | 0 => A
  | 1 => B

instance instGroupRep2 (A B : Type) [Group A] [Group B] : ∀ i, Group (rep2 A B i)
  | 0 => ‹Group A›
  | 1 => ‹Group B›

/-- Two representatives `A`, `B` of order `N` that together exhaust the groups of order `N` and are
not isomorphic give a two-class classification. -/
theorem isClassif_two {N : ℕ} (A B : Type) [Group A] [Group B]
    (hA : Nat.card A = N) (hB : Nat.card B = N)
    (hcomplete : ∀ (G : Type) [Group G], Nat.card G = N → Nonempty (G ≃* A) ∨ Nonempty (G ≃* B))
    (hdistinct : ¬ Nonempty (A ≃* B)) :
    IsClassif N (rep2 A B) where
  card i := by fin_cases i <;> assumption
  complete G _ hG := by
    rcases hcomplete G hG with hh | hh
    · exact ⟨0, hh⟩
    · exact ⟨1, hh⟩
  distinct i j hiso := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hiso hdistinct
    · exact absurd ⟨hiso.some.symm⟩ hdistinct
    · rfl


/-- An abelian group is never isomorphic to a non-abelian one. -/
theorem isEmpty_mulEquiv_of_comm_noncomm {A B : Type*} [Group A] [Group B]
    (hA : ∀ a b : A, a * b = b * a) (hB : ¬ ∀ a b : B, a * b = b * a) :
    ¬ Nonempty (A ≃* B) := by
  rintro ⟨f⟩
  apply hB
  intro a b
  have h := hA (f.symm a) (f.symm b)
  calc a * b = f (f.symm a * f.symm b) := by simp
    _ = f (f.symm b * f.symm a) := by rw [h]
    _ = b * a := by simp

/-- The three-element representative family. -/
def rep3 (A B C : Type) : Fin 3 → Type
  | 0 => A
  | 1 => B
  | 2 => C

instance instGroupRep3 (A B C : Type) [Group A] [Group B] [Group C] : ∀ i, Group (rep3 A B C i)
  | 0 => ‹Group A›
  | 1 => ‹Group B›
  | 2 => ‹Group C›

/-! ### Constructor for the three-class case -/

/-- Three representatives of order `N` that together
exhaust the groups of order `N` and are pairwise
non-isomorphic give a three-class classification. -/
theorem isClassif_three {N : ℕ} (A B C : Type) [Group A] [Group B] [Group C]
    (hA : Nat.card A = N) (hB : Nat.card B = N) (hC : Nat.card C = N)
    (hcomplete : ∀ (G : Type) [Group G], Nat.card G = N →
      Nonempty (G ≃* A) ∨ Nonempty (G ≃* B) ∨ Nonempty (G ≃* C))
    (hAB : ¬ Nonempty (A ≃* B)) (hAC : ¬ Nonempty (A ≃* C))
    (hBC : ¬ Nonempty (B ≃* C)) :
    IsClassif N (rep3 A B C) where
  card i := by fin_cases i <;> assumption
  complete G _ hG := by
    rcases hcomplete G hG with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  distinct i j hiso := by
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd hiso ‹_›
        | exact absurd (Nonempty.intro hiso.some.symm) ‹_›

/-! ### Constructor for the four-class case -/

/-- The four-element representative family. -/
def rep4 (A B C D : Type) : Fin 4 → Type
  | 0 => A
  | 1 => B
  | 2 => C
  | 3 => D

instance instGroupRep4 (A B C D : Type) [Group A] [Group B] [Group C] [Group D] :
    ∀ i, Group (rep4 A B C D i)
  | 0 => ‹Group A›
  | 1 => ‹Group B›
  | 2 => ‹Group C›
  | 3 => ‹Group D›

/-- Four representatives of order `N` that together exhaust the groups of order `N` and are pairwise
non-isomorphic give a four-class classification. -/
theorem isClassif_four {N : ℕ} (A B C D : Type)
    [Group A] [Group B] [Group C] [Group D]
    (hA : Nat.card A = N) (hB : Nat.card B = N) (hC : Nat.card C = N) (hD : Nat.card D = N)
    (hcomplete : ∀ (G : Type) [Group G], Nat.card G = N → Nonempty (G ≃* A) ∨ Nonempty (G ≃* B) ∨
      Nonempty (G ≃* C) ∨ Nonempty (G ≃* D))
    (hAB : ¬ Nonempty (A ≃* B)) (hAC : ¬ Nonempty (A ≃* C)) (hAD : ¬ Nonempty (A ≃* D))
    (hBC : ¬ Nonempty (B ≃* C)) (hBD : ¬ Nonempty (B ≃* D))
    (hCD : ¬ Nonempty (C ≃* D)) :
    IsClassif N (rep4 A B C D) where
  card i := by fin_cases i <;> assumption
  complete G _ hG := by
    rcases hcomplete G hG with h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  distinct i j hiso := by
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd hiso ‹_›
        | exact absurd (Nonempty.intro hiso.some.symm) ‹_›

/-! ### Constructor for the five-class case (used for orders `p³`) -/

/-- The five-element representative family. -/
def rep5 (A B C D E : Type) : Fin 5 → Type
  | 0 => A
  | 1 => B
  | 2 => C
  | 3 => D
  | 4 => E

instance instGroupRep5 (A B C D E : Type) [Group A] [Group B] [Group C] [Group D] [Group E] :
    ∀ i, Group (rep5 A B C D E i)
  | 0 => ‹Group A›
  | 1 => ‹Group B›
  | 2 => ‹Group C›
  | 3 => ‹Group D›
  | 4 => ‹Group E›

/-- Five representatives of order `N` that together exhaust the groups of order `N` and are pairwise
non-isomorphic give a five-class classification. -/
theorem isClassif_five {N : ℕ} (A B C D E : Type)
    [Group A] [Group B] [Group C] [Group D] [Group E]
    (hA : Nat.card A = N) (hB : Nat.card B = N) (hC : Nat.card C = N) (hD : Nat.card D = N)
    (hE : Nat.card E = N)
    (hcomplete : ∀ (G : Type) [Group G], Nat.card G = N → Nonempty (G ≃* A) ∨ Nonempty (G ≃* B) ∨
      Nonempty (G ≃* C) ∨ Nonempty (G ≃* D) ∨ Nonempty (G ≃* E))
    (hAB : ¬ Nonempty (A ≃* B)) (hAC : ¬ Nonempty (A ≃* C)) (hAD : ¬ Nonempty (A ≃* D))
    (hAE : ¬ Nonempty (A ≃* E)) (hBC : ¬ Nonempty (B ≃* C)) (hBD : ¬ Nonempty (B ≃* D))
    (hBE : ¬ Nonempty (B ≃* E)) (hCD : ¬ Nonempty (C ≃* D)) (hCE : ¬ Nonempty (C ≃* E))
    (hDE : ¬ Nonempty (D ≃* E)) :
    IsClassif N (rep5 A B C D E) where
  card i := by fin_cases i <;> assumption
  complete G _ hG := by
    rcases hcomplete G hG with h | h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩]
  distinct i j hiso := by
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd hiso ‹_›
        | exact absurd (Nonempty.intro hiso.some.symm) ‹_›

/-! ### Combining pairwise non-isomorphic families

Rather than checking every cross pair when a list of representatives splits into groups (e.g. the
abelian ones and the non-abelian ones), prove each group is internally pairwise non-isomorphic and
that the groups are disjoint, then concatenate. -/

/-- A family of groups is pairwise non-isomorphic. This is exactly the `distinct` field of
`IsClassif`. -/
def PairwiseNonMulEquiv {ι : Type*} (rep : ι → Type) [∀ i, Group (rep i)] : Prop :=
  ∀ i j, Nonempty (rep i ≃* rep j) → i = j

/-- A complete classification must have at least as many representatives as any pairwise
non-isomorphic family of known groups of the same order. -/
theorem IsClassif.card_ge_of_pairwise {m : ℕ} {known : Fin m → Type} [∀ i, Group (known i)]
    (h : IsClassif N rep) (hcard : ∀ i, Nat.card (known i) = N)
    (hdistinct : PairwiseNonMulEquiv known) : m ≤ k := by
  let f : Fin m → Fin k := fun i => (h.complete (known i) (hcard i)).choose
  have hfiso : ∀ i, Nonempty (known i ≃* rep (f i)) := fun i =>
    (h.complete (known i) (hcard i)).choose_spec
  have hinj : Function.Injective f := by
    intro i j hf
    exact hdistinct i j
      ⟨(hfiso i).some.trans ((MulEquiv.cast hf).trans (hfiso j).some.symm)⟩
  simpa using Fintype.card_le_of_injective f hinj

/-- The `Sum.elim` of two families of groups is again a family of groups. -/
instance instGroupSumElim {ι κ : Type*} {A : ι → Type} {B : κ → Type}
    [∀ i, Group (A i)] [∀ j, Group (B j)] : ∀ s : ι ⊕ κ, Group (Sum.elim A B s)
  | Sum.inl i => inferInstanceAs (Group (A i))
  | Sum.inr j => inferInstanceAs (Group (B j))

/-- **Concatenating two disjoint pairwise-non-isomorphic families.** If `A` and `B` are each
pairwise non-isomorphic and no `A i` is isomorphic to any `B j`, then `Sum.elim A B` is pairwise
non-isomorphic. -/
theorem PairwiseNonMulEquiv.sum {ι κ : Type*} {A : ι → Type} {B : κ → Type}
    [∀ i, Group (A i)] [∀ j, Group (B j)]
    (hA : PairwiseNonMulEquiv A) (hB : PairwiseNonMulEquiv B)
    (hdisj : ∀ i j, ¬ Nonempty (A i ≃* B j)) :
    PairwiseNonMulEquiv (Sum.elim A B) := by
  rintro (i | i) (j | j) ⟨e⟩
  · exact congrArg Sum.inl (hA i j ⟨e⟩)
  · exact absurd ⟨e⟩ (hdisj i j)
  · exact absurd ⟨e.symm⟩ (hdisj j i)
  · exact congrArg Sum.inr (hB i j ⟨e⟩)

/-- Reindex a pairwise-non-isomorphic family along an equivalence of the index. -/
theorem PairwiseNonMulEquiv.reindex {ι κ : Type*} {rep : ι → Type} [∀ i, Group (rep i)]
    (e : κ ≃ ι) (h : PairwiseNonMulEquiv rep) :
    PairwiseNonMulEquiv (fun k => rep (e k)) :=
  fun i j hiso => e.injective (h (e i) (e j) hiso)

/-! ### Constructor for the six-class case (used for orders `2pq` with `p ∣ q - 1`) -/

/-- The six-element representative family. -/
def rep6 (A B C D E F : Type) : Fin 6 → Type
  | 0 => A
  | 1 => B
  | 2 => C
  | 3 => D
  | 4 => E
  | 5 => F

instance instGroupRep6 (A B C D E F : Type)
    [Group A] [Group B] [Group C] [Group D] [Group E] [Group F] :
    ∀ i, Group (rep6 A B C D E F i)
  | 0 => ‹Group A›
  | 1 => ‹Group B›
  | 2 => ‹Group C›
  | 3 => ‹Group D›
  | 4 => ‹Group E›
  | 5 => ‹Group F›

/-- Six representatives of order `N` that together exhaust the groups of order `N` and are pairwise
non-isomorphic give a six-class classification. -/
theorem isClassif_six {N : ℕ} (A B C D E F : Type)
    [Group A] [Group B] [Group C] [Group D] [Group E] [Group F]
    (hA : Nat.card A = N) (hB : Nat.card B = N) (hC : Nat.card C = N) (hD : Nat.card D = N)
    (hE : Nat.card E = N) (hF : Nat.card F = N)
    (hcomplete : ∀ (G : Type) [Group G], Nat.card G = N → Nonempty (G ≃* A) ∨ Nonempty (G ≃* B) ∨
      Nonempty (G ≃* C) ∨ Nonempty (G ≃* D) ∨ Nonempty (G ≃* E) ∨ Nonempty (G ≃* F))
    (hAB : ¬ Nonempty (A ≃* B)) (hAC : ¬ Nonempty (A ≃* C)) (hAD : ¬ Nonempty (A ≃* D))
    (hAE : ¬ Nonempty (A ≃* E)) (hAF : ¬ Nonempty (A ≃* F))
    (hBC : ¬ Nonempty (B ≃* C)) (hBD : ¬ Nonempty (B ≃* D))
    (hBE : ¬ Nonempty (B ≃* E)) (hBF : ¬ Nonempty (B ≃* F))
    (hCD : ¬ Nonempty (C ≃* D)) (hCE : ¬ Nonempty (C ≃* E)) (hCF : ¬ Nonempty (C ≃* F))
    (hDE : ¬ Nonempty (D ≃* E)) (hDF : ¬ Nonempty (D ≃* F))
    (hEF : ¬ Nonempty (E ≃* F)) :
    IsClassif N (rep6 A B C D E F) where
  card i := by fin_cases i <;> assumption
  complete G _ hG := by
    rcases hcomplete G hG with h | h | h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩]
  distinct i j hiso := by
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd hiso ‹_›
        | exact absurd (Nonempty.intro hiso.some.symm) ‹_›

/-- The seven-element representative family. -/
def rep7 (A B C D E F G : Type) : Fin 7 → Type
  | 0 => A
  | 1 => B
  | 2 => C
  | 3 => D
  | 4 => E
  | 5 => F
  | 6 => G

instance instGroupRep7 (A B C D E F G : Type)
    [Group A] [Group B] [Group C] [Group D] [Group E] [Group F] [Group G] :
    ∀ i, Group (rep7 A B C D E F G i)
  | 0 => ‹Group A›
  | 1 => ‹Group B›
  | 2 => ‹Group C›
  | 3 => ‹Group D›
  | 4 => ‹Group E›
  | 5 => ‹Group F›
  | 6 => ‹Group G›

/-- The eight-element representative family. -/
def rep8 (A B C D E F G H : Type) : Fin 8 → Type
  | 0 => A
  | 1 => B
  | 2 => C
  | 3 => D
  | 4 => E
  | 5 => F
  | 6 => G
  | 7 => H

instance instGroupRep8 (A B C D E F G H : Type)
    [Group A] [Group B] [Group C] [Group D] [Group E] [Group F] [Group G] [Group H] :
    ∀ i, Group (rep8 A B C D E F G H i)
  | 0 => ‹Group A›
  | 1 => ‹Group B›
  | 2 => ‹Group C›
  | 3 => ‹Group D›
  | 4 => ‹Group E›
  | 5 => ‹Group F›
  | 6 => ‹Group G›
  | 7 => ‹Group H›

/-- The nine-element representative family. -/
def rep9 (A B C D E F G H I : Type) : Fin 9 → Type
  | 0 => A
  | 1 => B
  | 2 => C
  | 3 => D
  | 4 => E
  | 5 => F
  | 6 => G
  | 7 => H
  | 8 => I

instance instGroupRep9 (A B C D E F G H I : Type)
    [Group A] [Group B] [Group C] [Group D] [Group E] [Group F] [Group G] [Group H]
    [Group I] :
    ∀ i, Group (rep9 A B C D E F G H I i)
  | 0 => ‹Group A›
  | 1 => ‹Group B›
  | 2 => ‹Group C›
  | 3 => ‹Group D›
  | 4 => ‹Group E›
  | 5 => ‹Group F›
  | 6 => ‹Group G›
  | 7 => ‹Group H›
  | 8 => ‹Group I›

/-- The twelve-element representative family. -/
def rep12 (A B C D E F G H I J K L : Type) : Fin 12 → Type
  | 0 => A
  | 1 => B
  | 2 => C
  | 3 => D
  | 4 => E
  | 5 => F
  | 6 => G
  | 7 => H
  | 8 => I
  | 9 => J
  | 10 => K
  | 11 => L

instance instGroupRep12 (A B C D E F G H I J K L : Type)
    [Group A] [Group B] [Group C] [Group D] [Group E] [Group F]
    [Group G] [Group H] [Group I] [Group J] [Group K] [Group L] :
    ∀ i, Group (rep12 A B C D E F G H I J K L i)
  | 0 => ‹Group A›
  | 1 => ‹Group B›
  | 2 => ‹Group C›
  | 3 => ‹Group D›
  | 4 => ‹Group E›
  | 5 => ‹Group F›
  | 6 => ‹Group G›
  | 7 => ‹Group H›
  | 8 => ‹Group I›
  | 9 => ‹Group J›
  | 10 => ‹Group K›
  | 11 => ‹Group L›

/-- Twelve representatives of order `N` that together exhaust the groups of order `N` and are
pairwise non-isomorphic give a twelve-class classification. -/
theorem isClassif_twelve {N : ℕ} (A B C D E F G H I J K L : Type)
    [Group A] [Group B] [Group C] [Group D] [Group E] [Group F]
    [Group G] [Group H] [Group I] [Group J] [Group K] [Group L]
    (hA : Nat.card A = N) (hB : Nat.card B = N) (hC : Nat.card C = N)
    (hD : Nat.card D = N) (hE : Nat.card E = N) (hF : Nat.card F = N)
    (hG : Nat.card G = N) (hH : Nat.card H = N) (hI : Nat.card I = N)
    (hJ : Nat.card J = N) (hK : Nat.card K = N) (hL : Nat.card L = N)
    (hcomplete : ∀ (X : Type) [Group X], Nat.card X = N →
      Nonempty (X ≃* A) ∨ Nonempty (X ≃* B) ∨ Nonempty (X ≃* C) ∨
        Nonempty (X ≃* D) ∨ Nonempty (X ≃* E) ∨ Nonempty (X ≃* F) ∨
        Nonempty (X ≃* G) ∨ Nonempty (X ≃* H) ∨ Nonempty (X ≃* I) ∨
        Nonempty (X ≃* J) ∨ Nonempty (X ≃* K) ∨ Nonempty (X ≃* L))
    (hdistinct : PairwiseNonMulEquiv (rep12 A B C D E F G H I J K L)) :
    IsClassif N (rep12 A B C D E F G H I J K L) where
  card i := by fin_cases i <;> assumption
  complete X _ hX := by
    rcases hcomplete X hX with h | h | h | h | h | h | h | h | h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩,
      ⟨6, h⟩, ⟨7, h⟩, ⟨8, h⟩, ⟨9, h⟩, ⟨10, h⟩, ⟨11, h⟩]
  distinct i j hiso := hdistinct i j hiso

/-- The thirteen-element representative family. -/
def rep13 (A B C D E F G H I J K L M : Type) : Fin 13 → Type
  | 0 => A
  | 1 => B
  | 2 => C
  | 3 => D
  | 4 => E
  | 5 => F
  | 6 => G
  | 7 => H
  | 8 => I
  | 9 => J
  | 10 => K
  | 11 => L
  | 12 => M

instance instGroupRep13 (A B C D E F G H I J K L M : Type)
    [Group A] [Group B] [Group C] [Group D] [Group E] [Group F]
    [Group G] [Group H] [Group I] [Group J] [Group K] [Group L] [Group M] :
    ∀ i, Group (rep13 A B C D E F G H I J K L M i)
  | 0 => ‹Group A›
  | 1 => ‹Group B›
  | 2 => ‹Group C›
  | 3 => ‹Group D›
  | 4 => ‹Group E›
  | 5 => ‹Group F›
  | 6 => ‹Group G›
  | 7 => ‹Group H›
  | 8 => ‹Group I›
  | 9 => ‹Group J›
  | 10 => ‹Group K›
  | 11 => ‹Group L›
  | 12 => ‹Group M›

/-- The fourteen-element representative family. -/
def rep14 (A B C D E F G H I J K L M N' : Type) : Fin 14 → Type
  | 0 => A
  | 1 => B
  | 2 => C
  | 3 => D
  | 4 => E
  | 5 => F
  | 6 => G
  | 7 => H
  | 8 => I
  | 9 => J
  | 10 => K
  | 11 => L
  | 12 => M
  | 13 => N'

instance instGroupRep14 (A B C D E F G H I J K L M N' : Type)
    [Group A] [Group B] [Group C] [Group D] [Group E] [Group F]
    [Group G] [Group H] [Group I] [Group J] [Group K] [Group L] [Group M] [Group N'] :
    ∀ i, Group (rep14 A B C D E F G H I J K L M N' i)
  | 0 => ‹Group A›
  | 1 => ‹Group B›
  | 2 => ‹Group C›
  | 3 => ‹Group D›
  | 4 => ‹Group E›
  | 5 => ‹Group F›
  | 6 => ‹Group G›
  | 7 => ‹Group H›
  | 8 => ‹Group I›
  | 9 => ‹Group J›
  | 10 => ‹Group K›
  | 11 => ‹Group L›
  | 12 => ‹Group M›
  | 13 => ‹Group N'›

/-- Thirteen representatives of order `N` that together exhaust the groups of order `N` and are
pairwise non-isomorphic give a thirteen-class classification. -/
theorem isClassif_thirteen {N : ℕ} (A B C D E F G H I J K L M : Type)
    [Group A] [Group B] [Group C] [Group D] [Group E] [Group F]
    [Group G] [Group H] [Group I] [Group J] [Group K] [Group L] [Group M]
    (hA : Nat.card A = N) (hB : Nat.card B = N) (hC : Nat.card C = N)
    (hD : Nat.card D = N) (hE : Nat.card E = N) (hF : Nat.card F = N)
    (hG : Nat.card G = N) (hH : Nat.card H = N) (hI : Nat.card I = N)
    (hJ : Nat.card J = N) (hK : Nat.card K = N) (hL : Nat.card L = N) (hM : Nat.card M = N)
    (hcomplete : ∀ (X : Type) [Group X], Nat.card X = N →
      Nonempty (X ≃* A) ∨ Nonempty (X ≃* B) ∨ Nonempty (X ≃* C) ∨
        Nonempty (X ≃* D) ∨ Nonempty (X ≃* E) ∨ Nonempty (X ≃* F) ∨
        Nonempty (X ≃* G) ∨ Nonempty (X ≃* H) ∨ Nonempty (X ≃* I) ∨
        Nonempty (X ≃* J) ∨ Nonempty (X ≃* K) ∨ Nonempty (X ≃* L) ∨ Nonempty (X ≃* M))
    (hdistinct : PairwiseNonMulEquiv (rep13 A B C D E F G H I J K L M)) :
    IsClassif N (rep13 A B C D E F G H I J K L M) where
  card i := by fin_cases i <;> assumption
  complete X _ hX := by
    rcases hcomplete X hX with h | h | h | h | h | h | h | h | h | h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩,
      ⟨6, h⟩, ⟨7, h⟩, ⟨8, h⟩, ⟨9, h⟩, ⟨10, h⟩, ⟨11, h⟩, ⟨12, h⟩]
  distinct i j hiso := hdistinct i j hiso

/-- **Abelian and non-abelian families are disjoint.** Supplies the disjointness hypothesis of
`PairwiseNonMulEquiv.sum` when every `A i` is commutative and every `B j` is not. -/
theorem pairwise_disjoint_of_comm_noncomm {ι κ : Type*} {A : ι → Type} {B : κ → Type}
    [∀ i, Group (A i)] [∀ j, Group (B j)]
    (hA : ∀ i, ∀ a b : A i, a * b = b * a) (hB : ∀ j, ¬ ∀ a b : B j, a * b = b * a) :
    ∀ i j, ¬ Nonempty (A i ≃* B j) :=
  fun i j => isEmpty_mulEquiv_of_comm_noncomm (hA i) (hB j)

/-- **Combining distinct abelian and distinct non-abelian families.** If `A` is a pairwise
non-isomorphic family of abelian groups and `B` is a pairwise non-isomorphic family of non-abelian
groups, then `Sum.elim A B` is pairwise non-isomorphic. -/
theorem PairwiseNonMulEquiv.sum_of_comm_noncomm {ι κ : Type*} {A : ι → Type} {B : κ → Type}
    [∀ i, Group (A i)] [∀ j, Group (B j)]
    (hA : PairwiseNonMulEquiv A) (hB : PairwiseNonMulEquiv B)
    (hAcomm : ∀ i, ∀ a b : A i, a * b = b * a)
    (hBnoncomm : ∀ j, ¬ ∀ a b : B j, a * b = b * a) :
    PairwiseNonMulEquiv (Sum.elim A B) :=
  hA.sum hB (pairwise_disjoint_of_comm_noncomm hAcomm hBnoncomm)

/-! ### Partition-based distinctness

When a family of representatives can be partitioned by a group invariant (e.g. commutativity,
center cardinality), it suffices to prove pairwise non-isomorphism *within* each part. The
invariant handles all cross-part pairs automatically.

The master theorem is `PairwiseNonMulEquiv.of_invariant`: given any function `inv : ι → α` that
is preserved by isomorphisms (`rep i ≃* rep j → inv i = inv j`), distinctness reduces to checking
pairs with the same `inv`-value. -/

/-- **Partition by invariant.** If `inv` is a group-isomorphism invariant on the index and each
fiber of `inv` is pairwise non-isomorphic, then the whole family is pairwise non-isomorphic.

Use this to reduce `C(n,2)` distinctness checks to the sum of `C(nᵢ,2)` within each invariant
class. Typical invariants: commutativity, center cardinality, abelianization size. -/
theorem PairwiseNonMulEquiv.of_invariant {ι : Type*} {rep : ι → Type}
    [∀ i, Group (rep i)] {α : Type*}
    (inv : ι → α)
    (hinv : ∀ i j, Nonempty (rep i ≃* rep j) → inv i = inv j)
    (hfiber : ∀ i j, inv i = inv j → Nonempty (rep i ≃* rep j) → i = j) :
    PairwiseNonMulEquiv rep :=
  fun i j h => hfiber i j (hinv i j h) h

/-- **Multi-way sum via invariant.** Concatenate arbitrarily many internally-distinct families
indexed by `Sigma`, where families with different `a`-indices are guaranteed non-isomorphic by an
invariant. -/
theorem PairwiseNonMulEquiv.sigma {α : Type*} {ι : α → Type*}
    {rep : (a : α) → ι a → Type}
    [∀ a i, Group (rep a i)]
    (hparts : ∀ a, PairwiseNonMulEquiv (rep a))
    (hdisj : ∀ a₁ a₂, a₁ ≠ a₂ → ∀ i j,
      ¬ Nonempty (rep a₁ i ≃* rep a₂ j)) :
    PairwiseNonMulEquiv (fun (s : Σ a, ι a) => rep s.1 s.2) := by
  rintro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ ⟨e⟩
  by_cases h : a₁ = a₂
  · subst h
    exact congrArg (Sigma.mk a₁) (hparts a₁ i₁ i₂ ⟨e⟩)
  · exact absurd ⟨e⟩ (hdisj a₁ a₂ h i₁ i₂)

/-! ### Center-cardinality specialisations

The center cardinality `|Z(G)|` is a group-isomorphism invariant. Combining this fact with the
generic `of_invariant` and `sigma` theorems gives ready-to-use distinctness tools that only require:

* a center-size map `cs : ι → ℕ` with proofs that each `rep i` has center of size `cs i`, and
* within-fiber distinctness for indices that share the same center size. -/

/-- **Partition by center cardinality.** Specialises `of_invariant` with `|Z(−)|` as the
invariant. Most pairs are separated by having different center sizes; only pairs sharing a center
size need an explicit non-isomorphism proof (the `hfiber` hypothesis). -/
theorem PairwiseNonMulEquiv.of_center_card {ι : Type*} {rep : ι → Type}
    [∀ i, Group (rep i)]
    (cs : ι → ℕ)
    (hc : ∀ i, Nat.card (Subgroup.center (rep i)) = cs i)
    (hfiber : ∀ i j, cs i = cs j → Nonempty (rep i ≃* rep j) → i = j) :
    PairwiseNonMulEquiv rep :=
  PairwiseNonMulEquiv.of_invariant cs
    (fun i j ⟨e⟩ => by rw [← hc i, ← hc j]; exact card_center_eq_of_mulEquiv e)
    hfiber

/-- **Multi-way sum by center cardinality.** Specialises `sigma` using `|Z(−)|` to prove
cross-family disjointness. Each family is internally pairwise non-isomorphic, and families at
different `α`-indices have provably different center sizes, so no cross-family pair can be
isomorphic. -/
theorem PairwiseNonMulEquiv.sigma_of_center_card {α : Type*} {ι : α → Type*}
    {rep : (a : α) → ι a → Type}
    [∀ a i, Group (rep a i)]
    (cs : (a : α) → ι a → ℕ)
    (hc : ∀ a i, Nat.card (Subgroup.center (rep a i)) = cs a i)
    (hparts : ∀ a, PairwiseNonMulEquiv (rep a))
    (hdisj : ∀ a₁ a₂, a₁ ≠ a₂ → ∀ i j, cs a₁ i ≠ cs a₂ j) :
    PairwiseNonMulEquiv (fun (s : Σ a, ι a) => rep s.1 s.2) :=
  PairwiseNonMulEquiv.sigma hparts
    (fun a₁ a₂ hne i j =>
      pairwise_disjoint_of_card_center_ne
        (cs a₁) (cs a₂) (fun k => hc a₁ k) (fun k => hc a₂ k) (hdisj a₁ a₂ hne) i j)

/-! ### Semidirect-product specialisation

When every representative in a family is a semidirect product `N ⋊[φᵢ] Hᵢ` of the *same* `N`
(with `Nat.card N` coprime to each `Nat.card Hᵢ` — the hypothesis that makes `N`'s copy
characteristic in every case, via `Subgroup.characteristic_of_coprime_index`), the representatives
inherit distinctness from the `Hᵢ`: different `H`'s force different total groups. This reduces
distinctness of the semidirect products to distinctness of the (typically much smaller)
complements. -/

/-- **Partition-based distinctness for coprime-order semidirect products.** If each `rep i` is a
semidirect product `N ⋊[φ i] (H i)` of a *fixed* `N`, with `Nat.card N` coprime to `Nat.card (H i)`
for every `i`, then pairwise non-isomorphism of the `H i` implies pairwise non-isomorphism of the
`rep i`. -/
theorem PairwiseNonMulEquiv.of_semidirectProduct {ι : Type*} {N : Type*} [Group N] [Finite N]
    {H : ι → Type} [∀ i, Group (H i)] [∀ i, Finite (H i)] {φ : ∀ i, H i →* MulAut N}
    {rep : ι → Type} [∀ i, Group (rep i)]
    (e : ∀ i, Nonempty (rep i ≃* SemidirectProduct N (H i) (φ i)))
    (hcop : ∀ i, Nat.Coprime (Nat.card N) (Nat.card (H i)))
    (hH : PairwiseNonMulEquiv H) :
    PairwiseNonMulEquiv rep := by
  intro i j ⟨eij⟩
  obtain ⟨ei⟩ := e i
  obtain ⟨ej⟩ := e j
  have f : SemidirectProduct N (H i) (φ i) ≃* SemidirectProduct N (H j) (φ j) :=
    ei.symm.trans (eij.trans ej)
  exact hH i j (semidirectProduct_congr_range (hcop j) f)

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.Classifications.Classifications_71_to_80.Order73 -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/




/-!
# Classification of groups of order 73

`73` is prime, so there is a unique group of order `73` up to isomorphism: the cyclic
group `ℤ/73`.

* `classification` — (1) exhaustiveness: every group of order `73` is isomorphic to `ℤ/73`.
* `distinct` — (2) distinctness: vacuous, as there is a single class.
* `isClassif` / `numIsoClasses_eq` — (3) counting: there is exactly one isomorphism class,
  proved from exhaustiveness and distinctness.
-/

namespace Smallgroups.Classifications.Order73

open Smallgroups.UsefulTheorems

variable {G : Type*} [Group G]

/-- `73` is prime. -/
theorem prime_p : Nat.Prime 73 := by norm_num

/-- The unique isomorphism class of groups of order `73`: the cyclic group `ℤ/73`. -/
abbrev Rep : Type := CyclicRep 73

/-- The representative has order `73`. -/
theorem card_Rep : Nat.card Rep = 73 := card_cyclicRep (by norm_num)

/-- **(1) Exhaustiveness.** Every group of order `73` is isomorphic to `ℤ/73`. -/
theorem classification (h : Nat.card G = 73) : Nonempty (G ≃* Rep) :=
  prime_classification prime_p h

/-- A group of order `73` is cyclic. -/
theorem isCyclic_of_card (h : Nat.card G = 73) : IsCyclic G :=
  prime_isCyclic prime_p h

/-- **(2) Distinctness.** With a single class the distinctness statement holds vacuously. -/
theorem distinct {i j : Fin 1} (hij : i ≠ j) :
    ¬ Nonempty (singleReps Rep i ≃* singleReps Rep j) :=
  singleReps_distinct Rep hij

/-- Any two groups of order `73` are isomorphic. -/
theorem unique {H : Type*} [Group H] (hG : Nat.card G = 73) (hH : Nat.card H = 73) :
    Nonempty (G ≃* H) :=
  prime_unique prime_p hG hH

/-- **(3) Counting.** The one-element list `[ℤ/73]` is a complete, non-redundant list of
representatives of the groups of order `73` — assembled from exhaustiveness (`classification`)
and the (vacuous) distinctness. -/
theorem isClassif : IsClassif 73 (rep1 Rep) :=
  isClassif_one _ card_Rep (fun _ _ hG => classification hG)

/-- **The number of isomorphism classes of groups of order `73` is exactly `1`:** any complete
list of pairwise non-isomorphic representatives has length `1`. -/
theorem numIsoClasses_eq {k : ℕ} {rep : Fin k → Type} [∀ i, Group (rep i)]
    (h : IsClassif 73 rep) : k = 1 :=
  (isClassif.card_unique h).symm

end Smallgroups.Classifications.Order73

end


section

/- Original module Smallgroups.UsefulTheorems.PrimePairDihedral -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/








/-!
# The dihedral isomorphism for order `2p`

Core construction: a finite group `G` of order `2p` (`p` an odd prime) that contains an element `a`
of order `p` and an involution `b` inverting `a` (`b a b⁻¹ = a⁻¹`) is isomorphic to the dihedral
group `DihedralGroup p`.

The isomorphism is built as the injective homomorphism `r i ↦ aⁱ`, `sr i ↦ b aⁱ`; injectivity plus
the equality of cardinalities (`2p`) gives bijectivity.
-/

namespace Smallgroups.UsefulTheorems

open DihedralGroup

variable {G : Type*} [Group G]

/-- A finite group of order `2p` (`p` odd prime) with an element `a` of order `p` and an involution
`b` with `b a b⁻¹ = a⁻¹` is isomorphic to `DihedralGroup p`. -/
theorem nonempty_mulEquiv_dihedral {p : ℕ} (hp : p.Prime) (hodd : Odd p) [Finite G]
    (a b : G) (hap : orderOf a = p) (hb1 : b ≠ 1) (hb2 : b ^ 2 = 1)
    (hba : b * a * b⁻¹ = a⁻¹) (hcard : Nat.card G = 2 * p) :
    Nonempty (G ≃* DihedralGroup p) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fintype G := Fintype.ofFinite G
  have hap1 : a ^ p = 1 := by rw [← hap]; exact pow_orderOf_eq_one a
  -- `i ↦ a ^ i.val` turns addition in `ZMod p` into multiplication.
  have hc_add : ∀ i j : ZMod p, a ^ (i + j).val = a ^ i.val * a ^ j.val := by
    intro i j
    rw [← pow_add]
    apply pow_eq_pow_iff_modEq.mpr
    rw [hap, ZMod.val_add]
    exact Nat.mod_modEq _ _
  have hc_sub : ∀ i j : ZMod p, a ^ (j - i).val = a ^ j.val * (a ^ i.val)⁻¹ := by
    intro i j
    have h := hc_add (j - i) i
    rw [sub_add_cancel] at h
    exact eq_mul_inv_iff_mul_eq.mpr h.symm
  -- the commutation relation `a * b = b * a⁻¹`, and its powers.
  have hab : a * b = b * a⁻¹ := by
    have h2 : b * a = a⁻¹ * b := by rw [← hba]; group
    have h : a * b * a = b := by
      calc a * b * a = a * (b * a) := by group
        _ = a * (a⁻¹ * b) := by rw [h2]
        _ = b := by group
    calc a * b = a * b * a * a⁻¹ := by group
      _ = b * a⁻¹ := by rw [h]
  have hak : ∀ k : ℕ, a ^ k * b = b * (a⁻¹) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hab, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  -- powers of `a` commute (with each other and with inverses).
  have hcom : ∀ m n : ℕ, (a ^ m)⁻¹ * a ^ n = a ^ n * (a ^ m)⁻¹ := fun m n =>
    ((((Commute.refl a).pow_pow n m).inv_right).eq).symm
  -- helper rewrites for the reflection products.
  have hrsr : ∀ m n : ℕ, a ^ m * (b * a ^ n) = b * (a ^ n * (a ^ m)⁻¹) := by
    intro m n
    rw [← mul_assoc, hak, mul_assoc, inv_pow, hcom]
  have hsrsr : ∀ m n : ℕ, b * a ^ m * (b * a ^ n) = a ^ n * (a ^ m)⁻¹ := by
    intro m n
    rw [mul_assoc, hrsr, ← mul_assoc, ← pow_two, hb2, one_mul]
  -- the underlying map and its multiplicativity.
  let φ : DihedralGroup p → G := fun x => match x with
    | .r i => a ^ i.val
    | .sr i => b * a ^ i.val
  have hφmul : ∀ x y, φ (x * y) = φ x * φ y := by
    rintro (i | i) (j | j)
    · change a ^ (i + j).val = a ^ i.val * a ^ j.val
      exact hc_add i j
    · change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
      rw [hc_sub, hrsr]
    · change b * a ^ (i + j).val = b * a ^ i.val * a ^ j.val
      rw [hc_add, mul_assoc]
    · change a ^ (j - i).val = b * a ^ i.val * (b * a ^ j.val)
      rw [hc_sub, hsrsr]
  let f : DihedralGroup p →* G := MonoidHom.mk' φ hφmul
  -- `f` is injective.
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro (i | i) hx
    · have hx' : a ^ i.val = 1 := hx
      have hdvd : orderOf a ∣ i.val := orderOf_dvd_of_pow_eq_one hx'
      rw [hap] at hdvd
      have hi0 : i = 0 := by
        rw [← ZMod.val_eq_zero]
        exact Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt i)
      rw [hi0]; exact one_def.symm
    · exfalso
      have hsr : b * a ^ i.val = 1 := hx
      have hbeq : b = (a ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_left hsr
      have hbpow : b ^ p = 1 := by
        rw [hbeq, inv_pow, ← pow_mul, mul_comm i.val p, pow_mul, hap1, one_pow, inv_one]
      have hp2 : p = 2 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
          ((orderOf_eq_prime hb2 hb1) ▸ orderOf_dvd_of_pow_eq_one hbpow)).symm
      rw [hp2] at hodd
      exact (by decide : ¬ Odd 2) hodd
  -- injective + equal cardinality ⟹ bijective.
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [DihedralGroup.card, ← Nat.card_eq_fintype_card, hcard]⟩
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

/-- **Exhaustiveness for order `2p`.** Every group of order `2p` (`p` an odd prime) is isomorphic
to the cyclic group `ℤ/2p` or to the dihedral group `DihedralGroup p`.

A subgroup `⟨a⟩` generated by an element of order `p` has index `2`, hence is normal, so conjugation
by an involution `b` sends `a` to some `aᵏ` with `k² ≡ 1 [MOD p]`; thus `k ≡ 1` (giving an abelian,
hence cyclic, group) or `k ≡ -1` (giving the dihedral relation `b a b⁻¹ = a⁻¹`). -/
theorem classification_card_two_mul_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hG : Nat.card G = 2 * p) :
    Nonempty (G ≃* CyclicRep (2 * p)) ∨ Nonempty (G ≃* DihedralGroup p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact Nat.mul_ne_zero two_ne_zero hp.pos.ne')
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p (G := G) ⟨2, by rw [hG]; ring⟩
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' 2 (G := G) ⟨p, by rw [hG]⟩
  have hb1 : b ≠ 1 := by intro h; rw [h, orderOf_one] at hb; exact absurd hb (by norm_num)
  have hb2 : b ^ 2 = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
  -- `⟨a⟩` has index 2, hence is normal.
  have hAcard : Nat.card (Subgroup.zpowers a) = p := by rw [Nat.card_zpowers, ha]
  have hAindex : (Subgroup.zpowers a).index = 2 := by
    have h := Subgroup.card_mul_index (Subgroup.zpowers a)
    rw [hAcard, hG] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (Nat.mul_comm 2 p))
  haveI hAnorm : (Subgroup.zpowers a).Normal := Subgroup.normal_of_index_eq_two hAindex
  -- `b a b⁻¹ = aᵏ`, and `k² ≡ 1 [MOD p]`.
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hAnorm.conj_mem a (Subgroup.mem_zpowers a) b)
  have hbb : b * b = 1 := by rw [← pow_two]; exact hb2
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbb
  have hconj2 : b * (b * a * b⁻¹) * b⁻¹ = a := by
    rw [hbinv]
    calc b * (b * a * b) * b = (b * b) * a * (b * b) := by group
      _ = a := by rw [hbb, one_mul, mul_one]
  have hkk : a ^ (k * k) = a := by rw [zpow_mul, hk, conj_zpow, hk, hconj2]
  have hk1 : a ^ (k * k - 1) = 1 := by
    rw [zpow_sub, hkk, zpow_one]; exact mul_inv_cancel a
  have hpd : (p : ℤ) ∣ (k - 1) * (k + 1) := by
    have h0 : (k * k - 1) ≡ 0 [ZMOD orderOf a] := zpow_eq_one_iff_modEq.mp hk1
    rw [ha, Int.modEq_zero_iff_dvd] at h0
    rwa [show (k - 1) * (k + 1) = k * k - 1 by ring]
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpd with hd | hd
  · -- `k ≡ 1 [MOD p]` : `a` and `b` commute, so `G` is cyclic.
    left
    have hzz : a ^ (k - 1) = 1 := by
      rw [zpow_eq_one_iff_modEq, ha, Int.modEq_zero_iff_dvd]; exact hd
    have hak1 : a ^ k = a := by
      rw [zpow_sub, zpow_one] at hzz; exact mul_inv_eq_one.mp hzz
    have hba1 : b * a * b⁻¹ = a := by rw [← hk, hak1]
    have hcomm : Commute a b := by
      have hcm : b * a = a * b :=
        calc b * a = b * a * b⁻¹ * b := by group
          _ = a * b := by rw [hba1]
      exact hcm.symm
    have hcop : (orderOf a).Coprime (orderOf b) := by
      rw [ha, hb]; exact Nat.coprime_two_right.mpr hodd
    haveI : IsCyclic G := by
      have hord : orderOf (a * b) = 2 * p := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ha, hb, Nat.mul_comm]
      exact isCyclic_of_orderOf_eq_card (a * b) (by rw [hord, hG])
    exact cyclicRep_classification (Nat.mul_ne_zero two_ne_zero hp.pos.ne') hG
  · -- `k ≡ -1 [MOD p]` : `b a b⁻¹ = a⁻¹`, the dihedral relation.
    right
    have hzz : a ^ (k + 1) = 1 := by
      rw [zpow_eq_one_iff_modEq, ha, Int.modEq_zero_iff_dvd]; exact hd
    have hkm1 : a ^ k = a⁻¹ := by
      rw [zpow_add, zpow_one] at hzz; exact mul_eq_one_iff_eq_inv.mp hzz
    have hba_rel : b * a * b⁻¹ = a⁻¹ := by rw [← hk, hkm1]
    exact nonempty_mulEquiv_dihedral hp hodd a b ha hb1 hb2 hba_rel hG

/-- The cyclic and dihedral groups of order `2p` (`p ≠ 1`) are not isomorphic: the dihedral one is
not cyclic. -/
theorem cyclicRep_not_mulEquiv_dihedral {p : ℕ} (hp1 : p ≠ 1) :
    ¬ Nonempty (CyclicRep (2 * p) ≃* DihedralGroup p) := by
  rintro ⟨e⟩
  exact DihedralGroup.not_isCyclic hp1 (e.isCyclic.mp inferInstance)

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.Classifications.Classifications_71_to_80.Order74 -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/




/-!
# Classification of groups of order 74

`74 = 2 * 37` with `37` an odd prime, so there are exactly **two** groups of order `74`
up to isomorphism: the cyclic group `ℤ/74` and the dihedral group `DihedralGroup 37`.

* `classification` — (1) exhaustiveness: every group of order `74` is cyclic or dihedral.
* `distinct` — (2) distinctness: the two are not isomorphic.
* `isClassif` / `numIsoClasses_eq` — (3) counting: there are exactly two isomorphism classes.
-/

namespace Smallgroups.Classifications.Order74

open Smallgroups.UsefulTheorems

variable {G : Type*} [Group G]

/-- `37` is prime. -/
theorem prime_p : Nat.Prime 37 := by norm_num

/-- `37` is odd. -/
theorem odd_p : Odd 37 := by decide

/-- **(1) Exhaustiveness.** Every group of order `74` is isomorphic to the cyclic group
`ℤ/74` (`CyclicRep 74`) or to the dihedral group `DihedralGroup 37`. -/
theorem classification (h : Nat.card G = 74) :
    Nonempty (G ≃* CyclicRep 74) ∨ Nonempty (G ≃* DihedralGroup 37) :=
  classification_card_two_mul_prime prime_p odd_p (h.trans (by norm_num))

/-- **(2) Distinctness.** `ℤ/74` and `DihedralGroup 37` are not isomorphic (the latter is not
cyclic). -/
theorem distinct : ¬ Nonempty (CyclicRep 74 ≃* DihedralGroup 37) :=
  cyclicRep_not_mulEquiv_dihedral (p := 37) (by norm_num)

/-- **(3) Counting.** The list `[ℤ/74, DihedralGroup 37]` is a complete, non-redundant list of
representatives of the groups of order `74` — assembled from exhaustiveness (`classification`)
and distinctness (`distinct`). -/
theorem isClassif : IsClassif 74 (rep2 (CyclicRep 74) (DihedralGroup 37)) :=
  isClassif_two _ _ (card_cyclicRep (by norm_num)) DihedralGroup.nat_card
    (fun _ _ hG => classification hG) distinct

/-- **The number of isomorphism classes of groups of order `74` is exactly `2`:** any complete
list of pairwise non-isomorphic representatives has length `2`. -/
theorem numIsoClasses_eq {k : ℕ} {rep : Fin k → Type} [∀ i, Group (rep i)]
    (h : IsClassif 74 rep) : k = 2 :=
  (isClassif.card_unique h).symm

end Smallgroups.Classifications.Order74

end


section

/- Original module Smallgroups.UsefulTheorems.SchurZassenhaus -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/




/-!
# Schur–Zassenhaus, as a classification tool

The **Schur–Zassenhaus theorem** states that a normal subgroup `N ⊴ G` whose order is coprime to its
index has a complement. Mathlib proves this as `Subgroup.exists_right_complement'_of_coprime`
(existence of a complement) and provides `SemidirectProduct.mulEquivSubgroup` (a normal subgroup
with a complement realises `G` as a semidirect product).

For the classification project, non-abelian groups are represented as **semidirect products**
(`ℤ/p ⋊ ℤ/q`, `ℤ/p² ⋊ ℤ/p`, …), so the convenient packaging is the semidirect-product form:

* `schurZassenhaus_semidirectProduct` — a finite group with a coprime-index normal subgroup `N` is
  `G ≃* N ⋊[φ] K` for some complement `K` and conjugation action `φ`;
* `schurZassenhaus_of_card` — the same, phrased through a coprime factorisation `|G| = m * n` of the
  order with `|N| = m`.

This is the general form of the ad-hoc semidirect-product splitting used for orders `pq` and `p³`.
-/

namespace Smallgroups.UsefulTheorems

variable {G : Type*} [Group G]

/-- **Schur–Zassenhaus (semidirect-product form).** If `G` is finite and `N` is a normal subgroup
whose order is coprime to its index, then `G` is isomorphic to a semidirect product `N ⋊[φ] K`,
where `K` is a complement of `N` and `φ` is the conjugation action of `K` on `N`. -/
theorem schurZassenhaus_semidirectProduct [Finite G] (N : Subgroup G) [N.Normal]
    (hN : Nat.Coprime (Nat.card N) N.index) :
    ∃ (K : Subgroup G) (φ : K →* MulAut N), Nonempty (G ≃* SemidirectProduct N K φ) := by
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hN
  exact ⟨K, _, ⟨(SemidirectProduct.mulEquivSubgroup hK).symm⟩⟩

/-- **Schur–Zassenhaus from a coprime factorisation of the order.** If `|G| = m * n` with `m`, `n`
coprime and `N` is a normal subgroup of order `m`, then `G ≃* N ⋊[φ] K` for some complement `K`
(necessarily of order `n`) and conjugation action `φ`. -/
theorem schurZassenhaus_of_card [Finite G] {m n : ℕ} (hcard : Nat.card G = m * n)
    (hcop : Nat.Coprime m n) (N : Subgroup G) [N.Normal] (hNcard : Nat.card N = m) :
    ∃ (K : Subgroup G) (φ : K →* MulAut N), Nonempty (G ≃* SemidirectProduct N K φ) := by
  apply schurZassenhaus_semidirectProduct
  have hm : 0 < m := hNcard ▸ Nat.card_pos
  have hidx : N.index = n := by
    have hmul := N.card_mul_index
    rw [hNcard, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_left hm hmul
  rw [hNcard, hidx]
  exact hcop

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.UsefulTheorems.PrimeSqPrime -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/






/-!
# Groups of order `p² q` with `p ∤ q − 1`: the Sylow-`p` subgroup is normal

Let `p`, `q` be distinct primes and `|G| = p² q`. The number of Sylow `p`-subgroups `n_p` divides
`q` and is `≡ 1 [MOD p]`, so `n_p ∈ {1, q}`; and `n_p = q` would force `p ∣ q − 1`. Hence under
`p ∤ q − 1` the Sylow `p`-subgroup is **unique and normal**.

(Note `p ∤ q − 1` already forces `p` odd: if `p = 2` then `q` is an odd prime, so `q − 1` is
even and `2 ∣ q − 1`. So the stated `p ≥ 3` is automatic.)

The normal Sylow `p`-subgroup `P` has order `p²` (so it is abelian, via
`IsPGroup.isMulCommutative_of_card_eq_prime_sq`) and coprime index `q`, so Schur–Zassenhaus
(`schurZassenhaus_semidirectProduct`) splits `G` as a semidirect product:

* `card_sylow_p_eq_one_of_card_psq` — `n_p = 1`;
* `sylow_p_normal_of_card_psq` — the Sylow `p`-subgroup is normal;
* `card_sylow_p_subgroup_of_card_psq` — it has order `p²`;
* `psq_semidirectProduct` — `G ≃* P ⋊[φ] K` with `P` normal of order `p²` and `K` of order `q`.

This reduces the classification to the action `φ : K → Aut P` (handled by
`SemidirectProductClassify.lean`); the further count depends on `q ∣ p − 1` and `q ∣ p + 1` and the
structure of `P`, so it is left to the per-order files.
-/

namespace Smallgroups.UsefulTheorems

open Sylow

variable {G : Type*} [Group G]

/-- For distinct primes `p, q` with `p ∤ q − 1`, a group of order `p² q` has a **unique** Sylow
`p`-subgroup. -/
theorem card_sylow_p_eq_one_of_card_psq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : ¬ p ∣ q - 1) [Finite G] (hG : Nat.card G = p ^ 2 * q) :
    Nat.card (Sylow p G) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P0⟩ := (Sylow.nonempty : Nonempty (Sylow p G))
  have hdvdpq : Nat.card (Sylow p G) ∣ p ^ 2 * q :=
    hG ▸ (P0.card_dvd_index.trans (Subgroup.index_dvd_card _))
  have hndvd_p : ¬ p ∣ Nat.card (Sylow p G) := not_dvd_card_sylow p G
  have hcop : Nat.Coprime (Nat.card (Sylow p G)) (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr hndvd_p).symm).pow_right 2
  have hdq : Nat.card (Sylow p G) ∣ q := hcop.dvd_of_dvd_mul_left hdvdpq
  rcases (Nat.dvd_prime hq).mp hdq with h | h
  · exact h
  · exfalso
    have hmod := card_sylow_modEq_one p G
    rw [h] at hmod
    exact hdvd ((Nat.modEq_iff_dvd' (by have := hq.two_le; omega)).mp hmod.symm)

/-- **The Sylow `p`-subgroup of a group of order `p² q` is normal** when `p ∤ q − 1`. -/
theorem sylow_p_normal_of_card_psq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : ¬ p ∣ q - 1) [Finite G] (hG : Nat.card G = p ^ 2 * q) (P : Sylow p G) :
    (↑P : Subgroup G).Normal := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Subsingleton (Sylow p G) :=
    (Nat.card_eq_one_iff_unique.mp (card_sylow_p_eq_one_of_card_psq hp hq hdvd hG)).1
  exact normal_of_subsingleton P

/-- The Sylow `p`-subgroup of a group of order `p² q` (with `p ≠ q`) has order `p²`. -/
theorem card_sylow_p_subgroup_of_card_psq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpne : p ≠ q)
    [Finite G] (hG : Nat.card G = p ^ 2 * q) (P : Sylow p G) :
    Nat.card (↑P : Subgroup G) = p ^ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpndvdq : ¬ p ∣ q := fun h => hpne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hfact : (p ^ 2 * q).factorization p = 2 := by
    rw [Nat.factorization_mul (pow_ne_zero 2 hp.pos.ne') hq.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hpndvdq, add_zero]
  rw [Sylow.card_eq_multiplicity, hG, hfact]

/-- **Schur–Zassenhaus reduction for order `p² q` with `p ∤ q − 1`.** The group splits as a
semidirect product `P ⋊[φ] K` where `P` is the normal Sylow `p`-subgroup (order `p²`, hence abelian)
and `K` is a Sylow `q`-subgroup (order `q`). Classifying such groups now reduces to the action `φ`
(see `SemidirectProductClassify.lean`). -/
theorem psq_semidirectProduct {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpne : p ≠ q)
    (hdvd : ¬ p ∣ q - 1) [Finite G] (hG : Nat.card G = p ^ 2 * q) :
    ∃ (P K : Subgroup G) (φ : K →* MulAut P),
      P.Normal ∧ Nat.card P = p ^ 2 ∧ Nat.card K = q ∧
        Nonempty (G ≃* SemidirectProduct P K φ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P0⟩ := (Sylow.nonempty : Nonempty (Sylow p G))
  haveI hnorm : (↑P0 : Subgroup G).Normal := sylow_p_normal_of_card_psq hp hq hdvd hG P0
  have hcardP : Nat.card (↑P0 : Subgroup G) = p ^ 2 :=
    card_sylow_p_subgroup_of_card_psq hp hq hpne hG P0
  haveI : (↑P0 : Subgroup G).FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  have hcop : Nat.Coprime (Nat.card (↑P0 : Subgroup G)) (↑P0 : Subgroup G).index := by
    rw [hcardP]
    exact Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr P0.not_dvd_index)
  obtain ⟨K, φ, ⟨e⟩⟩ := schurZassenhaus_semidirectProduct (↑P0 : Subgroup G) hcop
  have hcardK : Nat.card K = q := by
    have h1 : Nat.card G = Nat.card (↑P0 : Subgroup G) * Nat.card K := by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
    rw [hG, hcardP] at h1
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h1).symm
  exact ⟨↑P0, K, φ, hnorm, hcardP, hcardK, ⟨e⟩⟩

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.UsefulTheorems.PrimeSqClassification -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/









/-!
# Classification of groups of order `p²`

For a prime `p`, every group of order `p²` is abelian, and there are exactly **two** of them up to
isomorphism: the cyclic group `ℤ/p²` and the elementary abelian group `ℤ/p × ℤ/p`.

## Main results

* `prime_sq_mul_comm` — **a group of order `p²` is abelian** (via Mathlib's
  `IsPGroup.isMulCommutative_of_card_eq_prime_sq`, which goes through the nontrivial centre of a
  `p`-group).
* `prime_sq_classification` — **every group of order `p²` is isomorphic to `CyclicRep (p²)` or to
  `ElemAbelianRep p = CyclicRep p × CyclicRep p`.**  The proof splits on whether `G` is cyclic; in
  the non-cyclic case every element has order dividing `p`, so `G` is a `2`-dimensional vector space
  over the field `ℤ/p` and therefore `≅ ℤ/p × ℤ/p`.
* `prime_sq_distinct` — **the two representatives are not isomorphic** (`ℤ/p × ℤ/p` is not cyclic).
-/

namespace Smallgroups.UsefulTheorems

open Module

variable {G : Type*} [Group G] {p : ℕ}

/-- **A group of order `p²` is abelian.** -/
theorem prime_sq_mul_comm [Fact p.Prime] (hG : Nat.card G = p ^ 2) (a b : G) : a * b = b * a :=
  haveI := IsPGroup.isMulCommutative_of_card_eq_prime_sq hG
  mul_comm' a b

/-- The elementary abelian representative `ℤ/p × ℤ/p` of order `p²`. -/
abbrev ElemAbelianRep (p : ℕ) : Type := CyclicRep p × CyclicRep p

/-- `ElemAbelianRep p` has order `p²` (for `p ≠ 0`). -/
theorem card_elemAbelianRep {p : ℕ} (hp : p ≠ 0) : Nat.card (ElemAbelianRep p) = p ^ 2 := by
  change Nat.card (CyclicRep p × CyclicRep p) = p ^ 2
  rw [Nat.card_prod, card_cyclicRep hp]
  exact (pow_two p).symm

/-- **Classification of groups of order `p²`.** Every group of order `p²` is isomorphic either to
the cyclic group `CyclicRep (p²) = ℤ/p²` or to the elementary abelian group
`ElemAbelianRep p = ℤ/p × ℤ/p`. -/
theorem prime_sq_classification [hp : Fact p.Prime] (hG : Nat.card G = p ^ 2) :
    Nonempty (G ≃* CyclicRep (p ^ 2)) ∨ Nonempty (G ≃* ElemAbelianRep p) := by
  haveI : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero 2 hp.out.ne_zero)
  by_cases hcyc : IsCyclic G
  · exact Or.inl (cyclicRep_classification (pow_ne_zero 2 hp.out.ne_zero) hG)
  · refine Or.inr ?_
    -- Every element has order dividing `p`: order divides `p²` and cannot equal `p²`
    -- (else `G` would be cyclic).
    have hexp : ∀ g : G, g ^ p = 1 := by
      intro g
      have hdvd : orderOf g ∣ p ^ 2 := hG ▸ orderOf_dvd_natCard g
      obtain ⟨k, hk2, hke⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
      have hdp : orderOf g ∣ p := by
        interval_cases k
        · rw [pow_zero] at hke; rw [hke]; exact one_dvd p
        · rw [pow_one] at hke; rw [hke]
        · exact absurd (isCyclic_of_orderOf_eq_card g (hke.trans hG.symm)) hcyc
      exact orderOf_dvd_iff_pow_eq_one.mp hdp
    -- `G` is abelian, so view it additively and as a `ℤ/p`-vector space.
    letI : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq hG
    letI : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule (n := p) fun x => by
      calc p • x = Additive.ofMul (Additive.toMul x ^ p) := (ofMul_pow p (Additive.toMul x)).symm
        _ = Additive.ofMul (1 : G) := by rw [hexp (Additive.toMul x)]
        _ = 0 := ofMul_one
    -- `Additive G` is a finite `ℤ/p`-vector space (build the instances explicitly to avoid a
    -- stuck instance search).
    haveI : Finite (Additive G) := inferInstanceAs (Finite G)
    haveI hfg : Module.Finite (ZMod p) (Additive G) := by
      cases nonempty_fintype (Additive G)
      exact ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩
    haveI hfree : Module.Free (ZMod p) (Additive G) :=
      Module.Free.of_divisionRing (ZMod p) (Additive G)
    -- Its dimension is `2`, since `p ^ dim = card = p²`.
    have hfin : finrank (ZMod p) (Additive G) = 2 := by
      have hcard : Nat.card (Additive G) = p ^ 2 := hG
      have hpow := @Module.natCard_eq_pow_finrank (ZMod p) (Additive G) _ _ _ hfg
      rw [Nat.card_zmod, hcard] at hpow
      exact (Nat.pow_right_injective hp.out.two_le hpow).symm
    -- A `2`-dimensional `ℤ/p`-space is `ℤ/p × ℤ/p`; convert back to a multiplicative group.
    have b : Basis (Fin 2) (ZMod p) (Additive G) :=
      @Module.finBasisOfFinrankEq (ZMod p) (Additive G) _ _ _ hfree _ hfg 2 hfin
    let e : Additive G ≃+ ZMod p × ZMod p :=
      (b.equivFun.trans (LinearEquiv.finTwoArrow (ZMod p) (ZMod p))).toAddEquiv
    exact ⟨(AddEquiv.toMultiplicativeRight e).trans (MulEquiv.prodMultiplicative (ZMod p) (ZMod p))⟩

/-- **The two order-`p²` representatives are not isomorphic:** `ℤ/p × ℤ/p` is not cyclic, while
`ℤ/p²` is. -/
theorem prime_sq_distinct [hp : Fact p.Prime] :
    ¬ Nonempty (CyclicRep (p ^ 2) ≃* ElemAbelianRep p) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  rintro ⟨e⟩
  haveI : IsCyclic (ElemAbelianRep p) := e.isCyclic.mp inferInstance
  have hcop : (Nat.card (CyclicRep p)).Coprime (Nat.card (CyclicRep p)) :=
    coprime_card_of_isCyclic_prod (CyclicRep p) (CyclicRep p)
  rw [card_cyclicRep hp.out.ne_zero] at hcop
  -- `Nat.Coprime p p` means `gcd p p = p = 1`, contradicting primality.
  have hp1 : p = 1 := by
    have h : Nat.gcd p p = 1 := hcop
    rwa [Nat.gcd_self] at h
  exact hp.out.ne_one hp1

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.UsefulTheorems.PrimeSqPrimeAbelian -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/







/-!
# Groups of order `p² q` with `p ∤ q − 1` and `q ∤ p² − 1` are abelian

Building on `PrimeSqPrime.lean`, which writes `G ≃* P ⋊[φ] K` (`P` the normal Sylow `p`-subgroup of
order `p²`, `K` of order `q`), this file shows that when additionally `q ∤ p² − 1`, the action `φ`
is trivial, so `G ≅ P × K` is **abelian**. There are then exactly **two** isomorphism classes:
`ℤ/p²q` and `ℤ/p × ℤ/pq`.

The key step is `aut_eq_one_of_card_psq`: an automorphism `α` of a group of order `p²` with
`α^q = 1` is the identity. Acting by the `q`-group `⟨α⟩`, the fixed points `{x | α x = x}` form a
subgroup whose order divides `p²` and is `≡ p² [MOD q]` (`IsPGroup.card_modEq_card_fixedPoints`);
were `α ≠ 1` this order would be `1` or `p`, forcing `q ∣ p² − 1`, contrary to hypothesis.
-/

namespace Smallgroups.UsefulTheorems

open scoped Pointwise

variable {G : Type*} [Group G]

/-- An automorphism `α` of a group of order `p²` with `α^q = 1` (where `q ∤ p² − 1`, `q ≠ p`) is the
identity. -/
theorem aut_eq_one_of_card_psq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hqdvd : ¬ q ∣ p ^ 2 - 1) {P : Type*} [Group P] [Finite P] (hP : Nat.card P = p ^ 2)
    (α : MulAut P) (hα : α ^ q = 1) : α = 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  -- the cyclic `q`-group `H = ⟨α⟩`
  have hcardH : Nat.card (Subgroup.zpowers α) ∣ q := by
    rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hα
  obtain ⟨n, hn⟩ : ∃ n, Nat.card (Subgroup.zpowers α) = q ^ n := by
    rcases (Nat.dvd_prime hq).mp hcardH with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  haveI hHp : IsPGroup q (Subgroup.zpowers α) := IsPGroup.of_card hn
  -- the fixed points of `α` form a subgroup
  let F : Subgroup P :=
    { carrier := {x | α x = x}
      one_mem' := map_one α
      mul_mem' := fun ha hb => by simp only [Set.mem_setOf_eq] at *; rw [map_mul, ha, hb]
      inv_mem' := fun ha => by simp only [Set.mem_setOf_eq] at *; rw [map_inv, ha] }
  have hFset : MulAction.fixedPoints (Subgroup.zpowers α) P = (F : Set P) := by
    ext x
    rw [MulAction.mem_fixedPoints]
    constructor
    · intro h
      exact h ⟨α, Subgroup.mem_zpowers α⟩
    · intro hx g
      have hαx : α x = x := hx
      have hstab : (g : MulAut P) ∈ MulAction.stabilizer (MulAut P) x :=
        Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr (show α • x = x from hαx)) g.2
      exact MulAction.mem_stabilizer_iff.mp hstab
  -- `|F| ≡ p² [MOD q]` and `|F| ∣ p²`
  have hmod : p ^ 2 ≡ Nat.card F [MOD q] := by
    have h := hHp.card_modEq_card_fixedPoints P
    rw [hP] at h
    rwa [Nat.card_congr (Equiv.setCongr hFset)] at h
  have hdvd : Nat.card F ∣ p ^ 2 := hP ▸ Subgroup.card_subgroup_dvd_card F
  -- `q ∣ p − 1 → q ∣ p² − 1`, used to discharge the small-`F` cases
  have hstep : q ∣ p - 1 → False := fun hqp1 => by
    apply hqdvd
    have hp1 : p ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hp.one_le).mpr hqp1).symm
    have hp2 : p ^ 2 ≡ 1 [MOD q] := by simpa using hp1.pow 2
    exact (Nat.modEq_iff_dvd' (by nlinarith [hp.two_le] : 1 ≤ p ^ 2)).mp hp2.symm
  -- classify `|F| ∈ {1, p, p²}`
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  interval_cases k
  · -- `|F| = 1`: `p² ≡ 1 [MOD q]`, so `q ∣ p² − 1`
    exfalso; apply hqdvd
    rw [pow_zero] at hk
    rw [hk] at hmod
    exact (Nat.modEq_iff_dvd' (by nlinarith [hp.two_le] : 1 ≤ p ^ 2)).mp hmod.symm
  · -- `|F| = p`: `p² ≡ p [MOD q]`, cancel `p` to get `q ∣ p − 1`
    exfalso; apply hstep
    rw [pow_one] at hk
    rw [hk] at hmod
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hcancel : p ≡ 1 [MOD q] := by
      have h2 : p * p ≡ p * 1 [MOD q] := by rw [mul_one, ← pow_two]; exact hmod
      exact Nat.ModEq.cancel_left_of_coprime (by rwa [Nat.coprime_comm] at hcop) h2
    exact (Nat.modEq_iff_dvd' hp.one_le).mp hcancel.symm
  · -- `|F| = p²`: `F = ⊤`, so `α` fixes everything, i.e. `α = 1`
    have hFtop : F = ⊤ := Subgroup.eq_top_of_card_eq F (by rw [hk, hP])
    ext x
    have hxF : x ∈ F := hFtop ▸ Subgroup.mem_top x
    exact hxF

/-! ### The CRT product isomorphism -/

/-- `ℤ/m × ℤ/n ≅ ℤ/mn` for coprime `m, n` (multiplicative). -/
noncomputable def crtProd (m n : ℕ) (h : Nat.Coprime m n) :
    Multiplicative (ZMod m) × Multiplicative (ZMod n) ≃* Multiplicative (ZMod (m * n)) :=
  (MulEquiv.prodMultiplicative (ZMod m) (ZMod n)).symm.trans
    (AddEquiv.toMultiplicative (ZMod.chineseRemainder h).symm.toAddEquiv)

/-! ### `G` is abelian, with exactly two isomorphism classes -/

/-- **Classification.** A group of order `p² q` with `p ∤ q − 1` and `q ∤ p² − 1` is isomorphic to
the cyclic group `ℤ/p²q` or to `ℤ/p × ℤ/pq`. -/
theorem psq_prime_abelian_classification {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpdvd : ¬ p ∣ q - 1) (hqdvd : ¬ q ∣ p ^ 2 - 1) [Finite G] (hG : Nat.card G = p ^ 2 * q) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2 * q))) ∨
      Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p * q))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  obtain ⟨P, K, φ, _, hPcard, hKcard, ⟨e⟩⟩ := psq_semidirectProduct hp hq hpq hpdvd hG
  -- the action is trivial
  have hφ : φ = 1 := MonoidHom.ext fun k => by
    have hkq : k ^ q = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hKcard ▸ orderOf_dvd_natCard k)
    have hαq : (φ k) ^ q = 1 := by rw [← map_pow, hkq, map_one]
    change φ k = 1
    exact aut_eq_one_of_card_psq hp hq hpq hqdvd hPcard (φ k) hαq
  -- so `G ≅ P × K`
  have e1 : G ≃* (↥P × ↥K) :=
    e.trans ((semidirectProductCongr_eq hφ).trans SemidirectProduct.mulEquivProd)
  have eK : (↥K) ≃* Multiplicative (ZMod q) := (prime_classification hq hKcard).some
  rcases prime_sq_classification hPcard with hP | hP
  · -- `P ≅ ℤ/p²` → cyclic `ℤ/p²q`
    exact Or.inl ⟨e1.trans <| (MulEquiv.prodCongr hP.some eK).trans
      (crtProd (p ^ 2) q (hcop.pow_left 2))⟩
  · -- `P ≅ (ℤ/p)²` → `ℤ/p × ℤ/pq`
    exact Or.inr ⟨e1.trans <| (MulEquiv.prodCongr hP.some eK).trans <|
      MulEquiv.prodAssoc.trans
        (MulEquiv.prodCongr (MulEquiv.refl _) (crtProd p q hcop))⟩

/-- **A group of order `p² q` with `p ∤ q − 1` and `q ∤ p² − 1` is abelian.** -/
theorem psq_prime_abelian {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpdvd : ¬ p ∣ q - 1) (hqdvd : ¬ q ∣ p ^ 2 - 1) [Finite G] (hG : Nat.card G = p ^ 2 * q)
    (a b : G) : a * b = b * a := by
  rcases psq_prime_abelian_classification hp hq hpq hpdvd hqdvd hG with h | h
  · obtain ⟨e⟩ := h
    exact e.injective (by rw [map_mul, map_mul]; exact mul_comm (e a) (e b))
  · obtain ⟨e⟩ := h
    exact e.injective (by rw [map_mul, map_mul]; exact mul_comm (e a) (e b))

/-- **The two classes are distinct:** `ℤ/p²q` is cyclic, `ℤ/p × ℤ/pq` is not. -/
theorem psq_prime_distinct {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ Nonempty (Multiplicative (ZMod (p ^ 2 * q)) ≃*
      (Multiplicative (ZMod p) × Multiplicative (ZMod (p * q)))) := by
  rintro ⟨e⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  haveI : IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod (p * q))) :=
    isCyclic_of_surjective e e.surjective
  have hcop := coprime_card_of_isCyclic_prod
    (Multiplicative (ZMod p)) (Multiplicative (ZMod (p * q)))
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hcop
  rw [Nat.coprime_mul_iff_right] at hcop
  exact absurd ((Nat.gcd_self p).symm.trans hcop.1) hp.one_lt.ne'

/-! ### Packaging the two classes -/

/-- `ℤ/p²q` (cyclic). -/
abbrev psqPrimeRep1 (p q : ℕ) : Type := Multiplicative (ZMod (p ^ 2 * q))
/-- `ℤ/p × ℤ/pq`. -/
abbrev psqPrimeRep2 (p q : ℕ) : Type := Multiplicative (ZMod p) × Multiplicative (ZMod (p * q))

theorem card_psqPrimeRep1 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Nat.card (psqPrimeRep1 p q) = p ^ 2 * q := by
  haveI : NeZero (p ^ 2 * q) := ⟨Nat.mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem card_psqPrimeRep2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Nat.card (psqPrimeRep2 p q) = p ^ 2 * q := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card, ZMod.card]; ring

/-- **The two abelian classes are a complete, non-redundant classification of order `p²q`** (for
`p ∤ q − 1`, `q ∤ p² − 1`). -/
theorem psq_prime_isClassif {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpdvd : ¬ p ∣ q - 1) (hqdvd : ¬ q ∣ p ^ 2 - 1) {N : ℕ} (hN : p ^ 2 * q = N) :
    IsClassif N (rep2 (psqPrimeRep1 p q) (psqPrimeRep2 p q)) := by
  subst hN
  refine isClassif_two (psqPrimeRep1 p q) (psqPrimeRep2 p q)
    (card_psqPrimeRep1 hp hq) (card_psqPrimeRep2 hp hq) (fun G _ hG => ?_)
    (psq_prime_distinct hp hq)
  haveI : Finite G := Nat.finite_of_card_ne_zero
    (by rw [hG]; exact Nat.mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero)
  exact psq_prime_abelian_classification hp hq hpq hpdvd hqdvd hG

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.UsefulTheorems.PrimePairNonabelian -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/














/-!
# The non-abelian group of order `p * q`

When `q ∣ p - 1` there is, besides the cyclic group, a non-abelian group of order `p * q`: the
semidirect product `ℤ/p ⋊ ℤ/q` for a non-trivial action of `ℤ/q` on `ℤ/p`.

## Main results

* `NonabRep c hc = ℤ/p ⋊ ℤ/q` (action by a unit `c` of order `q`), with `card_nonabRep`
  (order `p·q`), `not_isCyclic_nonabRep` (non-abelian when `c ≠ 1`), and
  `cyclicRep_not_mulEquiv_nonabRep` (distinct from the cyclic group).
* `exists_unit_orderOf_eq` — a unit of order `q` exists when `q ∣ p - 1`.
* `nonempty_mulEquiv_nonabRep` — the heart of exhaustiveness: a finite group with an element of
  order `p`, an element of order `q`, and the conjugation relation `b a b⁻¹ = a^c` is isomorphic to
  `NonabRep c hc` (isomorphism via `SemidirectProduct.lift`; injectivity + cardinality).
* `exists_generators_of_card_eq_prime_mul` — the Sylow setup: a non-cyclic group of order `p·q` has
  such generators (Sylow-`p` is normal, an order-`q` element exists, conjugation gives the unit).
* `unit_mem_zpowers_of_pow_eq` — relabelling: a `q`-th root of unity lies in the order-`q` subgroup.
* **`classification_card_eq_prime_mul`** (and `…'`) — the full classification: for a fixed order-`q`
  unit `c₀`, every group of order `p·q` is cyclic or isomorphic to `NonabRep c₀`.
-/

namespace Smallgroups.UsefulTheorems

/-- If `gⁿ = 1`, then `g ^ (·).val : ZMod n → M` turns addition into multiplication. -/
theorem pow_val_add {M : Type*} [Group M] {g : M} {n : ℕ} [NeZero n] (hg : g ^ n = 1)
    (i j : ZMod n) : g ^ (i + j).val = g ^ i.val * g ^ j.val := by
  rw [← pow_add]
  apply pow_eq_pow_iff_modEq.mpr
  refine Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hg) ?_
  rw [ZMod.val_add]
  exact Nat.mod_modEq _ _

variable {p : ℕ}

/-- Multiplication by a unit of `ZMod p`, as an automorphism of the multiplicative group
`Multiplicative (ZMod p)`. Packaged as a group hom from `(ZMod p)ˣ`. -/
noncomputable def unitAutHom : (ZMod p)ˣ →* MulAut (Multiplicative (ZMod p)) where
  toFun u := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ZMod p) u)
  map_one' := by ext m; simp
  map_mul' u v := by ext m; simp [mul_smul]

@[simp] theorem unitAutHom_apply (u : (ZMod p)ˣ) (m : ZMod p) :
    unitAutHom u (Multiplicative.ofAdd m) = Multiplicative.ofAdd ((u : ZMod p) * m) := by
  simp [unitAutHom, Units.smul_def]

/-- Multiplication by units embeds into the automorphism group of the additive cyclic group
`ZMod p`, written multiplicatively. -/
theorem unitAutHom_injective [Fact p.Prime] : Function.Injective (unitAutHom (p := p)) := by
  intro u v h
  have h1 : unitAutHom u (Multiplicative.ofAdd (1 : ZMod p)) =
      unitAutHom v (Multiplicative.ofAdd (1 : ZMod p)) := by rw [h]
  simp only [unitAutHom_apply, mul_one, EmbeddingLike.apply_eq_iff_eq] at h1
  exact Units.ext (congrArg Multiplicative.toAdd h1)

/-- Every automorphism of the cyclic group `ZMod p` is multiplication by a unit. -/
theorem exists_unitAutHom_eq [Fact p.Prime] (σ : MulAut (Multiplicative (ZMod p))) :
    ∃ u : (ZMod p)ˣ, σ = unitAutHom u := by
  let u_val : ZMod p := (σ (Multiplicative.ofAdd (1 : ZMod p))).toAdd
  have hu_ne_zero : u_val ≠ 0 := by
    intro hz
    have h0 : σ (Multiplicative.ofAdd (0 : ZMod p)) = Multiplicative.ofAdd (0 : ZMod p) := by
      calc
        σ (Multiplicative.ofAdd (0 : ZMod p)) = σ 1 := by simp
        _ = 1 := map_one σ
        _ = Multiplicative.ofAdd (0 : ZMod p) := by simp
    have h1 : σ (Multiplicative.ofAdd (1 : ZMod p)) = Multiplicative.ofAdd (0 : ZMod p) := by
      calc
        σ (Multiplicative.ofAdd (1 : ZMod p)) = Multiplicative.ofAdd u_val := rfl
        _ = Multiplicative.ofAdd (0 : ZMod p) := by rw [hz]
    have h01 : Multiplicative.ofAdd (0 : ZMod p) ≠ Multiplicative.ofAdd (1 : ZMod p) := by
      intro h
      apply_fun Multiplicative.toAdd at h
      simp at h
    apply h01
    exact σ.injective (h0.trans h1.symm)
  have h_inv : u_val⁻¹ * u_val = 1 := by field_simp [hu_ne_zero]
  have h_mul : u_val * u_val⁻¹ = 1 := by field_simp [hu_ne_zero]
  let u : (ZMod p)ˣ := Units.mk u_val (u_val⁻¹) h_mul h_inv
  refine ⟨u, ?_⟩
  apply MulEquiv.ext
  intro x
  let n := Multiplicative.toAdd x
  have hx : Multiplicative.ofAdd n = x := by
    exact ofAdd_toAdd x
  rw [← hx]
  calc
    σ (Multiplicative.ofAdd n) = σ ((Multiplicative.ofAdd (1 : ZMod p)) ^ n.val) := by
      rw [show (Multiplicative.ofAdd n : Multiplicative (ZMod p)) =
          (Multiplicative.ofAdd (1 : ZMod p)) ^ n.val from by
        calc
          Multiplicative.ofAdd n = Multiplicative.ofAdd ((n.val : ZMod p)) := by
            rw [ZMod.natCast_zmod_val]
          _ = Multiplicative.ofAdd (n.val • (1 : ZMod p)) := by simp
          _ = (Multiplicative.ofAdd (1 : ZMod p)) ^ n.val := by
            rw [ofAdd_nsmul]
      ]
    _ = (σ (Multiplicative.ofAdd (1 : ZMod p))) ^ n.val := by rw [map_pow]
    _ = (Multiplicative.ofAdd u_val) ^ n.val := rfl
    _ = Multiplicative.ofAdd (n.val • u_val) := by
      rw [← ofAdd_nsmul]
    _ = Multiplicative.ofAdd (u_val * (n.val : ZMod p)) := by
      rw [nsmul_eq_mul, mul_comm]
    _ = Multiplicative.ofAdd (u_val * n) := by rw [ZMod.natCast_zmod_val]
    _ = unitAutHom u (Multiplicative.ofAdd n) := by
      rw [unitAutHom_apply]

variable {q : ℕ}

/-- The hom `Multiplicative (ZMod q) →* (ZMod p)ˣ` sending the generator to a unit `c` with
`c ^ q = 1`. -/
noncomputable def powHom [NeZero q] (c : (ZMod p)ˣ) (hc : c ^ q = 1) :
    Multiplicative (ZMod q) →* (ZMod p)ˣ :=
  MonoidHom.mk' (fun x => c ^ (Multiplicative.toAdd x).val)
    (fun a b => pow_val_add hc (Multiplicative.toAdd a) (Multiplicative.toAdd b))

/-- The action of `ℤ/q` on `ℤ/p` by multiplication by `c` (a unit of order dividing `q`). -/
noncomputable def actionHom [NeZero q] (c : (ZMod p)ˣ) (hc : c ^ q = 1) :
    Multiplicative (ZMod q) →* MulAut (Multiplicative (ZMod p)) :=
  unitAutHom.comp (powHom c hc)

/-- The non-abelian representative of order `p * q`: the semidirect product `ℤ/p ⋊ ℤ/q`. -/
noncomputable abbrev NonabRep [NeZero q] (c : (ZMod p)ˣ) (hc : c ^ q = 1) : Type :=
  Multiplicative (ZMod p) ⋊[actionHom c hc] Multiplicative (ZMod q)

@[simp] theorem actionHom_apply [NeZero q] (c : (ZMod p)ˣ) (hc : c ^ q = 1) (j : ZMod q)
    (m : ZMod p) : actionHom c hc (Multiplicative.ofAdd j) (Multiplicative.ofAdd m)
      = Multiplicative.ofAdd (((c ^ j.val : (ZMod p)ˣ) : ZMod p) * m) := by
  have hpow : powHom c hc (Multiplicative.ofAdd j) = c ^ j.val := rfl
  change unitAutHom (powHom c hc (Multiplicative.ofAdd j)) (Multiplicative.ofAdd m) = _
  rw [hpow, unitAutHom_apply]

/-- The representative has order `p * q`. -/
theorem card_nonabRep [NeZero p] [NeZero q] (c : (ZMod p)ˣ) (hc : c ^ q = 1) :
    Nat.card (NonabRep c hc) = p * q := by
  rw [NonabRep, SemidirectProduct.card]
  change Nat.card (CyclicRep p) * Nat.card (CyclicRep q) = p * q
  rw [card_cyclicRep (NeZero.ne p), card_cyclicRep (NeZero.ne q)]

/-- For a non-trivial action (`c ≠ 1`) the representative is **not cyclic**: the generators of the
two factors do not commute. -/
theorem not_isCyclic_nonabRep [NeZero p] [NeZero q] (hq : 1 < q)
    (c : (ZMod p)ˣ) (hc : c ^ q = 1) (hc1 : c ≠ 1) : ¬ IsCyclic (NonabRep c hc) := by
  haveI : Fact (1 < q) := ⟨hq⟩
  intro hcyc
  letI := hcyc.commGroup
  have hfix : actionHom c hc (Multiplicative.ofAdd (1 : ZMod q))
      (Multiplicative.ofAdd (1 : ZMod p)) = Multiplicative.ofAdd (1 : ZMod p) := by
    have hcomm : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod q)) : NonabRep c hc)
          * SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p))
        = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p))
          * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod q)) := mul_comm _ _
    have heq : (SemidirectProduct.inl (actionHom c hc (Multiplicative.ofAdd (1 : ZMod q))
          (Multiplicative.ofAdd (1 : ZMod p))) : NonabRep c hc)
        = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p)) := by
      rw [SemidirectProduct.inl_aut, hcomm, mul_assoc, ← map_mul, mul_inv_cancel]
      simp
    exact SemidirectProduct.inl_injective heq
  rw [actionHom_apply, ZMod.val_one, pow_one, mul_one] at hfix
  exact hc1 (Units.val_eq_one.mp (Multiplicative.ofAdd.injective hfix))

/-- For a non-trivial action (`c ≠ 1`) the representative is **not commutative**. -/
theorem nonabRep_not_comm [NeZero p] [NeZero q] (hq : 1 < q)
    (c : (ZMod p)ˣ) (hc : c ^ q = 1) (hc1 : c ≠ 1) :
    ¬ ∀ a b : NonabRep c hc, a * b = b * a := by
  haveI : Fact (1 < q) := ⟨hq⟩
  intro hcomm
  have hfix : actionHom c hc (Multiplicative.ofAdd (1 : ZMod q))
      (Multiplicative.ofAdd (1 : ZMod p)) = Multiplicative.ofAdd (1 : ZMod p) := by
    have h := hcomm (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod q)))
      (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p)))
    have heq : (SemidirectProduct.inl (actionHom c hc (Multiplicative.ofAdd (1 : ZMod q))
          (Multiplicative.ofAdd (1 : ZMod p))) : NonabRep c hc)
        = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p)) := by
      rw [SemidirectProduct.inl_aut, h, mul_assoc, ← map_mul, mul_inv_cancel]
      simp
    exact SemidirectProduct.inl_injective heq
  rw [actionHom_apply, ZMod.val_one, pow_one, mul_one] at hfix
  exact hc1 (Units.val_eq_one.mp (Multiplicative.ofAdd.injective hfix))

/-- **Distinctness.** The cyclic group of order `p * q` is not isomorphic to the non-abelian
representative (the latter is not cyclic). -/
theorem cyclicRep_not_mulEquiv_nonabRep [NeZero p] [NeZero q] (hq : 1 < q)
    (c : (ZMod p)ˣ) (hc : c ^ q = 1) (hc1 : c ≠ 1) :
    ¬ Nonempty (CyclicRep (p * q) ≃* NonabRep c hc) := by
  rintro ⟨e⟩
  exact not_isCyclic_nonabRep hq c hc hc1 (e.isCyclic.mp inferInstance)

/-- Since `q ∣ p - 1 = |(ZMod p)ˣ|` and `(ZMod p)ˣ` is cyclic, there is a unit of order `q`. -/
theorem exists_unit_orderOf_eq {q : ℕ} (hp : p.Prime) (hdvd : q ∣ p - 1) :
    ∃ c : (ZMod p)ˣ, orderOf c = q ∧ c ^ q = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rw [hcard] at hg
  have hne : orderOf g ≠ 0 := by rw [hg]; have := hp.two_le; omega
  have hqd : q ∣ orderOf g := hg ▸ hdvd
  refine ⟨g ^ (orderOf g / q), orderOf_pow_orderOf_div hne hqd, ?_⟩
  have h := pow_orderOf_eq_one (g ^ (orderOf g / q))
  rwa [orderOf_pow_orderOf_div hne hqd] at h

/-- In the cyclic group `(ZMod p)ˣ`, any `q`-th root of unity lies in the subgroup generated by an
element of order `q` (both are the unique order-`q` subgroup). -/
theorem unit_mem_zpowers_of_pow_eq {q : ℕ} (hp : p.Prime) (hq : 0 < q)
    (c c₀ : (ZMod p)ˣ) (hc : orderOf c = q) (hc₀ : c₀ ^ q = 1) :
    c₀ ∈ Subgroup.zpowers c := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  classical
  have hcq : c ^ q = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
  have hsub : (Subgroup.zpowers c : Set (ZMod p)ˣ).toFinset ⊆
      Finset.univ.filter (· ^ q = 1) := by
    intro x hx
    rw [Set.mem_toFinset, SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hx
    obtain ⟨j, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hcq, one_zpow]
  have hcard_z : (Subgroup.zpowers c : Set (ZMod p)ˣ).toFinset.card = q := by
    rw [Set.toFinset_card]
    exact (Nat.card_eq_fintype_card.symm.trans (Nat.card_zpowers c)).trans hc
  have heq : (Subgroup.zpowers c : Set (ZMod p)ˣ).toFinset = Finset.univ.filter (· ^ q = 1) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_z]; exact IsCyclic.card_pow_eq_one_le hq)
  have hmem : c₀ ∈ Finset.univ.filter (· ^ q = 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc₀]
  rw [← heq, Set.mem_toFinset, SetLike.mem_coe] at hmem
  exact hmem

/-! ### Exhaustiveness: a group with the right generators is the representative -/

variable {G : Type*} [Group G]

/-- **Core of exhaustiveness.** A finite group `G` of order `p * q` containing an element `a` of
order `p` and an element `b` of order `q` with `b a b⁻¹ = a^c` (for a unit `c` of `ZMod p` with
`c^q = 1`) is isomorphic to the representative `NonabRep c hc`. -/
theorem nonempty_mulEquiv_nonabRep [NeZero p] [NeZero q] [Finite G]
    (a b : G) (ha : orderOf a = p) (hb : orderOf b = q)
    (c : (ZMod p)ˣ) (hc : c ^ q = 1) (hconj : b * a * b⁻¹ = a ^ (c : ZMod p).val)
    (hcoprime : Nat.Coprime p q) (hcard : Nat.card G = p * q) :
    Nonempty (G ≃* NonabRep c hc) := by
  haveI : Fintype G := Fintype.ofFinite G
  have hap : a ^ p = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hbq : b ^ q = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
  -- the two factor homomorphisms
  let fn : Multiplicative (ZMod p) →* G :=
    MonoidHom.mk' (fun x => a ^ (Multiplicative.toAdd x).val) (fun x y => pow_val_add hap _ _)
  let fg : Multiplicative (ZMod q) →* G :=
    MonoidHom.mk' (fun x => b ^ (Multiplicative.toAdd x).val) (fun x y => pow_val_add hbq _ _)
  have fn_apply : ∀ m : ZMod p, fn (Multiplicative.ofAdd m) = a ^ m.val := fun _ => rfl
  have fg_apply : ∀ m : ZMod q, fg (Multiplicative.ofAdd m) = b ^ m.val := fun _ => rfl
  -- conjugation of `a^m` by `b`
  have hconj_a : ∀ m : ℕ, b * a ^ m * b⁻¹ = a ^ ((c : ZMod p).val * m) := by
    intro m; rw [← conj_pow, hconj, ← pow_mul]
  -- conjugation of `fn x` by `b` realises `unitAutHom c`
  have hconj1 : ∀ x, b * fn x * b⁻¹ = fn (unitAutHom c x) := by
    intro x
    have hx : unitAutHom c x = Multiplicative.ofAdd ((c : ZMod p) * x.toAdd) :=
      unitAutHom_apply c x.toAdd
    rw [hx, fn_apply]
    change b * a ^ (x.toAdd).val * b⁻¹ = a ^ ((c : ZMod p) * x.toAdd).val
    rw [hconj_a]
    apply pow_eq_pow_iff_modEq.mpr
    rw [ha, ZMod.val_mul]
    exact (Nat.mod_modEq _ _).symm
  have hmulAut : ∀ (u v : (ZMod p)ˣ) (y), unitAutHom u (unitAutHom v y) = unitAutHom (u * v) y := by
    intro u v y; rw [map_mul]; rfl
  -- iterate: conjugation by `b^k` realises `unitAutHom (c^k)`
  have hconjk : ∀ (k : ℕ) (x), b ^ k * fn x * (b ^ k)⁻¹ = fn (unitAutHom (c ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have hsplit : b ^ (n + 1) * fn x * (b ^ (n + 1))⁻¹
          = b ^ n * (b * fn x * b⁻¹) * (b ^ n)⁻¹ := by rw [pow_succ, mul_inv_rev]; group
      rw [hsplit, hconj1, ih, hmulAut, ← pow_succ]
  -- assemble the homomorphism out of the semidirect product
  let f : NonabRep c hc →* G := SemidirectProduct.lift fn fg (by
    intro g
    apply DFunLike.ext
    intro x
    change fn (actionHom c hc g x) = fg g * fn x * (fg g)⁻¹
    have hg : actionHom c hc g x = unitAutHom (c ^ (Multiplicative.toAdd g).val) x := rfl
    rw [hg, ← hconjk]
    rfl)
  -- `f` is injective
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨n, g⟩ := x
    have hfx : fn n * fg g = 1 := hx
    set kg := (Multiplicative.toAdd g).val with hkg
    have hmem : b ^ kg ∈ Subgroup.zpowers a := by
      have hfgi : fg g = (fn n)⁻¹ := eq_inv_of_mul_eq_one_right hfx
      rw [show fg g = b ^ kg from rfl] at hfgi
      rw [hfgi]
      exact inv_mem (pow_mem (Subgroup.mem_zpowers a) (Multiplicative.toAdd n).val)
    have hbk_p : orderOf (b ^ kg) ∣ p := by
      have h := orderOf_dvd_natCard (⟨b ^ kg, hmem⟩ : Subgroup.zpowers a)
      rwa [Nat.card_zpowers, ha, Subgroup.orderOf_mk] at h
    have hbk_q : orderOf (b ^ kg) ∣ q := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_mul, mul_comm, pow_mul, hbq, one_pow]
    have hbk1 : b ^ kg = 1 :=
      orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcoprime hbk_p hbk_q)
    have hg1 : g = 1 := by
      have hqdvd : q ∣ kg := by
        have h := orderOf_dvd_of_pow_eq_one hbk1; rwa [hb] at h
      have hk0 : Multiplicative.toAdd g = 0 :=
        (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hqdvd (ZMod.val_lt _))
      apply Multiplicative.toAdd.injective; rw [hk0]; rfl
    have hn1 : n = 1 := by
      rw [hg1, map_one, mul_one] at hfx
      have hfx' : a ^ (Multiplicative.toAdd n).val = 1 := hfx
      have hpdvd : p ∣ (Multiplicative.toAdd n).val := by
        have h := orderOf_dvd_of_pow_eq_one hfx'; rwa [ha] at h
      have hn0 : Multiplicative.toAdd n = 0 :=
        (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hpdvd (ZMod.val_lt _))
      apply Multiplicative.toAdd.injective; rw [hn0]; rfl
    rw [hn1, hg1]; rfl
  -- injective + equal cardinality ⟹ bijective
  haveI : Finite (NonabRep c hc) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  haveI : Fintype (NonabRep c hc) := Fintype.ofFinite _
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_nonabRep, hcard]⟩
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

/-- **Setup for exhaustiveness.** A non-cyclic group of order `p * q` (`q < p` primes) has an
element `a` of order `p`, an element `b` of order `q`, and a unit `c ≠ 1` of order dividing `q` with
`b a b⁻¹ = a^c`. -/
theorem exists_generators_of_card_eq_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) {G : Type*} [Group G] (hG : Nat.card G = p * q) (hncyc : ¬ IsCyclic G) :
    ∃ (a b : G) (c : (ZMod p)ˣ), orderOf a = p ∧ orderOf b = q ∧ c ^ q = 1 ∧ c ≠ 1 ∧
      b * a * b⁻¹ = a ^ (c : ZMod p).val := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (1 < p) := ⟨hp.one_lt⟩
  haveI : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact Nat.mul_ne_zero hp.pos.ne' hq.pos.ne')
  have hcoprime : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p (G := G) ⟨q, by rw [hG]⟩
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' q (G := G) ⟨p, by rw [hG, Nat.mul_comm]⟩
  have hap : a ^ p = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  -- `⟨a⟩` is the unique (hence normal) Sylow `p`-subgroup.
  have hzacard : Nat.card (Subgroup.zpowers a) = p := by rw [Nat.card_zpowers, ha]
  have hnp : Nat.card (Sylow p G) = 1 := by
    obtain ⟨P0⟩ := (Sylow.nonempty : Nonempty (Sylow p G))
    have hdvd : Nat.card (Sylow p G) ∣ p * q :=
      hG ▸ (P0.card_dvd_index.trans (Subgroup.index_dvd_card _))
    have hndvd : ¬ p ∣ Nat.card (Sylow p G) := not_dvd_card_sylow p G
    have hdq : Nat.card (Sylow p G) ∣ q :=
      Nat.Coprime.dvd_of_dvd_mul_left ((hp.coprime_iff_not_dvd.mpr hndvd).symm) hdvd
    rcases (Nat.dvd_prime hq).mp hdq with h | h
    · exact h
    · exfalso
      have hmod := card_sylow_modEq_one p G
      rw [h] at hmod
      have hd : p ∣ q - 1 := (Nat.modEq_iff_dvd' (by have := hq.two_le; omega)).mp hmod.symm
      have := Nat.le_of_dvd (by have := hq.two_le; omega) hd
      omega
  haveI : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hnp).1
  have primePowerSubgroup : IsPGroup p (Subgroup.zpowers a) := by
    rw [IsPGroup.iff_card]; exact ⟨1, by rw [hzacard, pow_one]⟩
  obtain ⟨Q, hQ⟩ := primePowerSubgroup.exists_le_sylow
  have hQcard : Nat.card (Q : Subgroup G) = p := by
    rw [Sylow.card_eq_multiplicity, hG, Nat.factorization_mul hp.ne_zero hq.ne_zero]
    simp [hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
      (fun h => hqp.ne' ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))]
  have hzaeq : Subgroup.zpowers a = (Q : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge hQ (by rw [hzacard, hQcard])
  haveI hzanorm : (Subgroup.zpowers a).Normal := hzaeq ▸ Sylow.normal_of_subsingleton Q
  haveI : NeZero p := ⟨hp.ne_zero⟩
  -- conjugation `b a b⁻¹ = a^k`, `k : ℤ`.
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hzanorm.conj_mem a (Subgroup.mem_zpowers a) b)
  have ha1 : a ≠ 1 := by
    intro h; rw [h, orderOf_one] at ha; have := hp.two_le; omega
  -- the unit `c = (k : ZMod p)` (non-zero since `b a b⁻¹ ≠ 1`).
  have hbab1 : b * a * b⁻¹ ≠ 1 := fun h => ha1 (by
    have h2 : a = b⁻¹ * (b * a * b⁻¹) * b := by group
    rw [h] at h2; simpa using h2)
  have hkne : (k : ZMod p) ≠ 0 := by
    intro h0
    apply hbab1
    rw [← hk, zpow_eq_one_iff_modEq, ha, Int.modEq_zero_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h0
  let c : (ZMod p)ˣ := Units.mk0 (k : ZMod p) hkne
  have hcval : (c : ZMod p) = (k : ZMod p) := rfl
  have hrel : b * a * b⁻¹ = a ^ (c : ZMod p).val := by
    rw [← hk, hcval, ← zpow_natCast a ((k : ZMod p).val), zpow_eq_zpow_iff_modEq, ha,
      show (((k : ZMod p).val : ℤ)) = k % (p : ℤ) from ZMod.val_intCast k]
    exact (Int.mod_modEq k p).symm
  -- conjugation by `b^j` raises to the power `c^j`.
  have hconj_iter : ∀ j : ℕ, b ^ j * a * (b ^ j)⁻¹ = a ^ (((c ^ j : (ZMod p)ˣ) : ZMod p)).val := by
    intro j
    induction j with
    | zero => simp [ZMod.val_one]
    | succ n ih =>
      have hsplit : b ^ (n + 1) * a * (b ^ (n + 1))⁻¹
          = b * (b ^ n * a * (b ^ n)⁻¹) * b⁻¹ := by rw [pow_succ, mul_inv_rev]; group
      rw [hsplit, ih, ← conj_pow, hrel, ← pow_mul]
      apply pow_eq_pow_iff_modEq.mpr
      rw [ha, show (((c ^ (n + 1) : (ZMod p)ˣ) : ZMod p)).val
            = ((c : ZMod p).val * (((c ^ n : (ZMod p)ˣ) : ZMod p)).val) % p from by
          rw [pow_succ', Units.val_mul, ZMod.val_mul]]
      exact (Nat.mod_modEq _ _).symm
  have hbq1 : b ^ q = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
  have hcq : c ^ q = 1 := by
    have h1 : a ^ (((c ^ q : (ZMod p)ˣ) : ZMod p)).val = a ^ 1 := by
      rw [pow_one, ← hconj_iter q, hbq1]; group
    have hmod : (((c ^ q : (ZMod p)ˣ) : ZMod p)).val % p = 1 % p := by
      have := pow_eq_pow_iff_modEq.mp h1; rwa [ha] at this
      -- this : val ≡ 1 [MOD p]
    have hlt := ZMod.val_lt ((c ^ q : (ZMod p)ˣ) : ZMod p)
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp.one_lt] at hmod
    have : ((c ^ q : (ZMod p)ˣ) : ZMod p) = 1 := by
      have h := (ZMod.natCast_zmod_val ((c ^ q : (ZMod p)ˣ) : ZMod p)).symm
      rw [hmod] at h; simpa using h
    exact Units.ext this
  have hc1 : c ≠ 1 := by
    intro hc
    apply hncyc
    have hba : b * a * b⁻¹ = a := by rw [hrel, hc]; simp [ZMod.val_one]
    have hcomm : Commute a b := by
      have hcm : b * a = a * b := by
        calc b * a = b * a * b⁻¹ * b := by group
          _ = a * b := by rw [hba]
      exact hcm.symm
    have hord : orderOf (a * b) = p * q :=
      by rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; exact hcoprime), ha, hb]
    exact isCyclic_of_orderOf_eq_card (a * b) (by rw [hord, hG])
  exact ⟨a, b, c, ha, hb, hcq, hc1, hrel⟩

/-- **Classification of groups of order `p * q` (`q ∣ p - 1`).** Given a fixed unit `c₀` of order
`q`, every group of order `p * q` is either cyclic or isomorphic to `NonabRep c₀`. -/
theorem classification_card_eq_prime_mul {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) {G : Type*} [Group G] (hG : Nat.card G = p * q)
    (c₀ : (ZMod p)ˣ) (hc₀ : c₀ ^ q = 1) (hc₀1 : c₀ ≠ 1) :
    IsCyclic G ∨ Nonempty (G ≃* NonabRep c₀ hc₀) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact Nat.mul_ne_zero hp.pos.ne' hq.pos.ne')
  have hcoprime : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
  by_cases hcyc : IsCyclic G
  · exact Or.inl hcyc
  refine Or.inr ?_
  obtain ⟨a, b, c, ha, hb, hcq, hc1, hrel⟩ :=
    exists_generators_of_card_eq_prime_mul hp hq hqp hG hcyc
  have hap : a ^ p = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hco : orderOf c = q := by
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hcq) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hc1
    · exact h
  have hc₀o : orderOf c₀ = q := by
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hc₀) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hc₀1
    · exact h
  -- conjugation by `b^j` raises to power `c^j`.
  have hconj_iter : ∀ j : ℕ, b ^ j * a * (b ^ j)⁻¹ = a ^ (((c ^ j : (ZMod p)ˣ) : ZMod p)).val := by
    intro j
    induction j with
    | zero => simp [ZMod.val_one]
    | succ n ih =>
      have hsplit : b ^ (n + 1) * a * (b ^ (n + 1))⁻¹
          = b * (b ^ n * a * (b ^ n)⁻¹) * b⁻¹ := by rw [pow_succ, mul_inv_rev]; group
      rw [hsplit, ih, ← conj_pow, hrel, ← pow_mul]
      apply pow_eq_pow_iff_modEq.mpr
      rw [ha, show (((c ^ (n + 1) : (ZMod p)ˣ) : ZMod p)).val
            = ((c : ZMod p).val * (((c ^ n : (ZMod p)ˣ) : ZMod p)).val) % p from by
          rw [pow_succ', Units.val_mul, ZMod.val_mul]]
      exact (Nat.mod_modEq _ _).symm
  -- relabel: `c₀ = c^j₀`, so `B = b^j₀` conjugates `a` by `c₀` and has order `q`.
  obtain ⟨j₀, hj₀⟩ := (mem_powers_iff_mem_zpowers (y := c₀)).mpr
    (unit_mem_zpowers_of_pow_eq hp hq.pos c c₀ hco hc₀)
  simp only at hj₀
  have hj₀ne : j₀ ≠ 0 := by
    intro h; rw [h, pow_zero] at hj₀; exact hc₀1 hj₀.symm
  have hgcd : Nat.gcd q j₀ = 1 := by
    have hords : orderOf (c ^ j₀) = q := by rw [hj₀]; exact hc₀o
    rw [orderOf_pow' c hj₀ne, hco] at hords
    exact (Nat.div_eq_self.mp hords).resolve_left hq.pos.ne'
  have hBord : orderOf (b ^ j₀) = q := by rw [orderOf_pow' b hj₀ne, hb, hgcd, Nat.div_one]
  have hBconj : b ^ j₀ * a * (b ^ j₀)⁻¹ = a ^ (c₀ : ZMod p).val := by rw [hconj_iter j₀, hj₀]
  exact nonempty_mulEquiv_nonabRep a (b ^ j₀) ha hBord c₀ hc₀ hBconj hcoprime hG

/-- The classification of groups of order `p * q` (`q ∣ p - 1`), phrased with the two explicit
representatives `ℤ/pq` and `NonabRep c₀`. -/
theorem classification_card_eq_prime_mul' {p q : ℕ} [NeZero p] [NeZero q] (hp : p.Prime)
    (hq : q.Prime) (hqp : q < p) {G : Type*} [Group G] (hG : Nat.card G = p * q)
    (c₀ : (ZMod p)ˣ) (hc₀ : c₀ ^ q = 1) (hc₀1 : c₀ ≠ 1) :
    Nonempty (G ≃* CyclicRep (p * q)) ∨ Nonempty (G ≃* NonabRep c₀ hc₀) := by
  rcases classification_card_eq_prime_mul hp hq hqp hG c₀ hc₀ hc₀1 with hcyc | hnab
  · haveI := hcyc
    exact Or.inl (cyclicRep_classification (Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne q)) hG)
  · exact Or.inr hnab

/-- `NonabRep c hc` has order `p * q` (restated with the `Nat.card` hypothesis the `Counting`
framework expects). -/
theorem card_nonabRep' [NeZero p] {q : ℕ} [NeZero q] (c : (ZMod p)ˣ) (hc : c ^ q = 1) :
    Nat.card (NonabRep c hc) = p * q := card_nonabRep c hc

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.UsefulTheorems.PrimeSqPrimeNonabelian -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/




/-!
# Groups of order `p² · 3` with `3 ∤ p − 1` and `p > 3`: three isomorphism classes
-/

namespace Smallgroups.UsefulTheorems

open SemidirectProduct

/-! ### τ₀ -/

def psqPrimeTau (p : ℕ) : MulAut (ElemAbelianRep p) where
  toFun x := (x.2⁻¹, x.1 * x.2⁻¹)
  invFun x := (x.2 * x.1⁻¹, x.1⁻¹)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext
    · exact mul_inv x.2 y.2
    · change x.1 * y.1 * (x.2 * y.2)⁻¹ = x.1 * x.2⁻¹ * (y.1 * y.2⁻¹)
      rw [mul_inv x.2 y.2]
      simp only [mul_assoc, mul_left_comm]

@[simp] theorem psqPrimeTau_apply (p : ℕ) (x : ElemAbelianRep p) :
    psqPrimeTau p x = (x.2⁻¹, x.1 * x.2⁻¹) := rfl

theorem psqPrimeTau_cube (p : ℕ) : psqPrimeTau p ^ 3 = 1 := by
  have h3 : (3 : ℕ) = 2 + 1 := by omega
  ext ⟨a, b⟩
  · change (((psqPrimeTau p) ^ 3) (a, b)).1 = (a, b).1
    rw [h3, pow_succ, pow_two]
    change (psqPrimeTau p (psqPrimeTau p (psqPrimeTau p (a, b)))).1 = a
    simp only [psqPrimeTau_apply]; group
  · change (((psqPrimeTau p) ^ 3) (a, b)).2 = (a, b).2
    rw [h3, pow_succ, pow_two]
    change (psqPrimeTau p (psqPrimeTau p (psqPrimeTau p (a, b)))).2 = b
    simp only [psqPrimeTau_apply]; group

/-! ### Action homomorphism and representative -/

noncomputable def psqPrimeActionHom (p : ℕ) :
    Multiplicative (ZMod 3) →* MulAut (ElemAbelianRep p) :=
  MonoidHom.mk' (fun x => psqPrimeTau p ^ (Multiplicative.toAdd x).val)
    (fun a b => pow_val_add (psqPrimeTau_cube p) a.toAdd b.toAdd)

@[simp] theorem psqPrimeActionHom_gen (p : ℕ) :
    psqPrimeActionHom p (Multiplicative.ofAdd 1) = psqPrimeTau p := by
  change psqPrimeTau p ^ ((1 : ZMod 3).val) = psqPrimeTau p
  simp [show (1 : ZMod 3).val = 1 from by decide]

noncomputable abbrev psqPrimeNonabRep (p : ℕ) : Type :=
  ElemAbelianRep p ⋊[psqPrimeActionHom p] CyclicRep 3

theorem card_psqPrimeNonabRep {p : ℕ} (hp : p ≠ 0) :
    Nat.card (psqPrimeNonabRep p) = p ^ 2 * 3 := by
  haveI : NeZero p := ⟨hp⟩
  rw [SemidirectProduct.card, card_elemAbelianRep hp,
    card_cyclicRep (by norm_num : (3 : ℕ) ≠ 0)]

theorem psqPrimeNonabRep_not_comm {p : ℕ} (hp : p.Prime) (_ : ¬ (3 : ℕ) ∣ p - 1) :
    ¬ ∀ a b : psqPrimeNonabRep p, a * b = b * a := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  intro h
  have key := h (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 3)))
    (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p), 1))
  have hleft := congrArg SemidirectProduct.left key
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, psqPrimeActionHom_gen,
    psqPrimeTau_apply, map_one, one_mul, mul_one] at hleft
  have h1 : (1 : Multiplicative (ZMod p))⁻¹ = Multiplicative.ofAdd (1 : ZMod p) := by
    simpa using congrArg Prod.fst hleft
  have : (1 : Multiplicative (ZMod p))⁻¹ = Multiplicative.ofAdd (1 : ZMod p) := h1
  rw [inv_one] at this
  have h2 : Multiplicative.toAdd (1 : Multiplicative (ZMod p)) =
    Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod p)) := congrArg _ this
  simp only [toAdd_one, toAdd_ofAdd] at h2
  exact one_ne_zero h2.symm

/-! ### Triviality on cyclic P -/

theorem aut_eq_one_of_cyclic_psq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hqp1 : ¬ q ∣ p - 1)
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = p ^ 2) [IsCyclic P]
    (α : MulAut P) (hα : α ^ q = 1) : α = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcardH : Nat.card (Subgroup.zpowers α) ∣ q := by
    rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hα
  obtain ⟨n, hn⟩ : ∃ n, Nat.card (Subgroup.zpowers α) = q ^ n := by
    rcases (Nat.dvd_prime hq).mp hcardH with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  haveI hHp : IsPGroup q (Subgroup.zpowers α) := IsPGroup.of_card hn
  let F : Subgroup P :=
    { carrier := {x | α x = x}
      one_mem' := map_one α
      mul_mem' := fun ha hb => by
        simp only [Set.mem_setOf_eq] at *; rw [map_mul, ha, hb]
      inv_mem' := fun ha => by
        simp only [Set.mem_setOf_eq] at *; rw [map_inv, ha] }
  have hFset : MulAction.fixedPoints (Subgroup.zpowers α) P = (F : Set P) := by
    ext x
    rw [MulAction.mem_fixedPoints]
    constructor
    · intro h
      exact h ⟨α, Subgroup.mem_zpowers α⟩
    · intro hx g
      have hαx : α x = x := hx
      have hstab : (g : MulAut P) ∈ MulAction.stabilizer (MulAut P) x :=
        Subgroup.zpowers_le.mpr
          (MulAction.mem_stabilizer_iff.mpr (show α • x = x from hαx)) g.2
      exact MulAction.mem_stabilizer_iff.mp hstab
  have hmod : p ^ 2 ≡ Nat.card F [MOD q] := by
    have h := hHp.card_modEq_card_fixedPoints P
    rw [hP] at h; rwa [Nat.card_congr (Equiv.setCongr hFset)] at h
  have hdvd : Nat.card F ∣ p ^ 2 := hP ▸ Subgroup.card_subgroup_dvd_card F
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  interval_cases k
  · -- |F| = 1: use p-torsion subgroup
    exfalso; rw [pow_zero] at hk
    obtain ⟨g, hg'⟩ := IsCyclic.exists_monoid_generator (α := P)
    have hg : ∀ x, x ∈ Subgroup.zpowers g := fun x =>
      Submonoid.powers_le_zpowers g (hg' x)
    have hgord : orderOf g = p ^ 2 := by
      have htop : Subgroup.zpowers g = ⊤ := by
        ext x; exact ⟨fun _ => Subgroup.mem_top x, fun _ => hg x⟩
      rw [← Nat.card_zpowers, htop, Subgroup.card_top, hP]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, α g = g ^ m := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (α g))
      exact ⟨k, hk.symm⟩
    have hm_iter : ∀ n : ℕ, (α ^ n : MulAut P) g = g ^ m ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have : (α ^ (n + 1) : MulAut P) g = (α ^ n : MulAut P) (α g) := by
          rw [pow_succ, MulAut.mul_def]; rfl
        rw [this, hm, map_zpow, ih, ← zpow_mul, pow_succ]
    have hmq_eq : g ^ (m ^ q) = g := by
      have := hm_iter q; rw [hα] at this; simpa using this.symm
    -- m^q ≡ 1 (mod p²)
    have hmq_dvd : (↑(p ^ 2) : ℤ) ∣ m ^ q - 1 := by
      have h1 : g ^ (m ^ q - 1) = 1 := by
        rw [zpow_sub, hmq_eq, zpow_one, mul_inv_cancel]
      have hord := orderOf_dvd_iff_zpow_eq_one.mpr h1
      rwa [hgord, Nat.cast_pow] at hord
    -- m^q ≡ 1 (mod p)
    have hmp_dvd : (↑p : ℤ) ∣ m ^ q - 1 := by
      have h1 : (↑p : ℤ) ∣ ↑(p ^ 2) := by push_cast; exact dvd_pow_self _ (by omega)
      exact dvd_trans h1 hmq_dvd
    have hmp_mod : m ^ q ≡ 1 [ZMOD (p : ℕ)] := by
      rw [Int.modEq_iff_dvd]
      rw [show (1 : ℤ) - m ^ q = -(m ^ q - 1) from by ring]
      exact dvd_neg.mpr hmp_dvd
    -- m ≡ 1 (mod p)
    have hm1 : m ≡ 1 [ZMOD (p : ℕ)] := by
      have hmp' : (m : ZMod p) ^ q = 1 := by
        rw [← Int.cast_pow, ← Int.cast_one, ZMod.intCast_eq_intCast_iff']
        exact hmp_mod
      have hm_ne : (m : ZMod p) ≠ 0 := by
        intro h0; rw [h0, zero_pow hq.ne_zero] at hmp'
        exact zero_ne_one hmp'
      set u : (ZMod p)ˣ := Units.mk0 (m : ZMod p) hm_ne
      have huq : u ^ q = 1 := Units.ext hmp'
      have hcard_units : Nat.card (ZMod p)ˣ = p - 1 := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
      have h2 : orderOf u ∣ p - 1 := hcard_units ▸ orderOf_dvd_natCard u
      have h1 : orderOf u = 1 :=
        Nat.eq_one_of_dvd_coprimes ((hq.coprime_iff_not_dvd.mpr hqp1).symm)
          h2 (orderOf_dvd_of_pow_eq_one huq)
      have hu1 : (u : ZMod p) = 1 := Units.val_eq_one.mpr (orderOf_eq_one_iff.mp h1)
      rw [show (u : ZMod p) = (m : ZMod p) from rfl,
        ← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at hu1
      have : (↑p : ℤ) ∣ 1 - m := by
        rw [show (1 : ℤ) - m = -(m - 1) from by ring]
        exact dvd_neg.mpr hu1
      exact Int.modEq_iff_dvd.mpr this
    -- α fixes g^p
    have hfix_gp : α (g ^ (p : ℤ)) = g ^ (p : ℤ) := by
      rw [map_zpow, hm, ← zpow_mul, zpow_eq_zpow_iff_modEq, hgord]
      obtain ⟨c, hc⟩ : (p : ℤ) ∣ m - 1 := Int.modEq_iff_dvd.mp hm1.symm
      show m * ↑p ≡ ↑p [ZMOD (↑(p ^ 2))]
      rw [show (↑(p ^ 2) : ℤ) = ↑p * ↑p from by push_cast; ring]
      rw [Int.modEq_iff_dvd, show (↑p : ℤ) - m * ↑p = -((m - 1) * ↑p) from by ring, hc,
        show -(↑p * c * ↑p) = -(c) * (↑p * ↑p) from by ring]
      exact dvd_mul_left _ _
    -- g^p ≠ 1
    have hgp_ne : g ^ (p : ℤ) ≠ 1 := by
      intro h
      have hord := orderOf_dvd_iff_zpow_eq_one.mpr h
      rw [hgord] at hord
      have h1 : p ^ 2 ∣ p := by exact_mod_cast hord
      exact absurd (Nat.le_of_dvd hp.pos h1) (by nlinarith [hp.two_le])
    -- g^p ∈ F, |F| ≥ 2, contradiction
    haveI : Nontrivial F := by
      exact ⟨⟨⟨g ^ (p : ℤ), hfix_gp⟩, ⟨1, F.one_mem⟩, by
        simp only [ne_eq, Subtype.mk.injEq]; exact hgp_ne⟩⟩
    have : 1 < Nat.card F := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    omega
  · -- |F| = p: gives q ∣ p − 1
    exfalso; apply hqp1
    rw [pow_one] at hk; rw [hk] at hmod
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    exact (Nat.modEq_iff_dvd' hp.one_le).mp
      (Nat.ModEq.cancel_left_of_coprime
        (by rwa [Nat.coprime_comm] at hcop)
        (by rw [mul_one, ← pow_two]; exact hmod)).symm
  · -- |F| = p²: α = 1
    have hFtop : F = ⊤ := Subgroup.eq_top_of_card_eq F (by rw [hk, hP])
    ext x
    have hxF : x ∈ F := hFtop ▸ Subgroup.mem_top x
    exact hxF

/-! ### Distinctness -/

theorem psq_prime_nonab_distinct_ab1 {p : ℕ} (hp : p.Prime) (hp3 : ¬ (3 : ℕ) ∣ p - 1) :
    ¬ Nonempty (psqPrimeRep1 p 3 ≃* psqPrimeNonabRep p) :=
  isEmpty_mulEquiv_of_comm_noncomm (fun a b => mul_comm a b)
    (psqPrimeNonabRep_not_comm hp hp3)

theorem psq_prime_nonab_distinct_ab2 {p : ℕ} (hp : p.Prime) (hp3 : ¬ (3 : ℕ) ∣ p - 1) :
    ¬ Nonempty (psqPrimeRep2 p 3 ≃* psqPrimeNonabRep p) :=
  isEmpty_mulEquiv_of_comm_noncomm (fun a b => mul_comm a b)
    (psqPrimeNonabRep_not_comm hp hp3)

/-! ### Conjugacy of order-3 automorphisms on (ℤ/p)² -/

private lemma sg_PrimeSqPrimeNonabelian_ofAdd_pow_nat (p : ℕ) [NeZero p] (c : ZMod p) (n : ℕ) :
    (Multiplicative.ofAdd c : Multiplicative (ZMod p)) ^ n = Multiplicative.ofAdd (↑n * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← ofAdd_add, Nat.cast_succ, add_mul, one_mul]

private lemma sg_PrimeSqPrimeNonabelian_ofAdd_one_pow (p : ℕ) [NeZero p] (n : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod p)) ^ n = Multiplicative.ofAdd (↑n : ZMod p) := by
  rw [sg_PrimeSqPrimeNonabelian_ofAdd_pow_nat, mul_one]

private lemma sg_PrimeSqPrimeNonabelian_elemAbelianRep_pow_eq (p : ℕ) [NeZero p] (s : Multiplicative (ZMod p)) :
    ((s, 1) : ElemAbelianRep p) =
      ((Multiplicative.ofAdd 1, 1) : ElemAbelianRep p) ^ (Multiplicative.toAdd s).val := by
  ext
  · simp only [Prod.pow_fst, sg_PrimeSqPrimeNonabelian_ofAdd_one_pow, ZMod.natCast_zmod_val,
      ofAdd_toAdd]
  · simp only [Prod.pow_snd, one_pow]

private lemma sg_PrimeSqPrimeNonabelian_elemAbelianRep_pow_eq' (p : ℕ) [NeZero p] (s : Multiplicative (ZMod p)) :
    ((1, s) : ElemAbelianRep p) =
      ((1, Multiplicative.ofAdd 1) : ElemAbelianRep p) ^ (Multiplicative.toAdd s).val := by
  ext
  · simp only [Prod.pow_fst, one_pow]
  · simp only [Prod.pow_snd, sg_PrimeSqPrimeNonabelian_ofAdd_one_pow, ZMod.natCast_zmod_val,
      ofAdd_toAdd]

private lemma sg_PrimeSqPrimeNonabelian_monoidHom_elemAbelianRep_ext {p : ℕ} [NeZero p] {M : Type*} [Monoid M]
    (f g : ElemAbelianRep p →* M)
    (h1 : f (Multiplicative.ofAdd 1, 1) = g (Multiplicative.ofAdd 1, 1))
    (h2 : f (1, Multiplicative.ofAdd 1) = g (1, Multiplicative.ofAdd 1)) :
    f = g := by
  ext ⟨x1, x2⟩
  have hdecomp : ((x1, x2) : ElemAbelianRep p) = (x1, 1) * (1, x2) := by ext <;> simp
  rw [hdecomp, map_mul, map_mul]
  congr 1
  · rw [sg_PrimeSqPrimeNonabelian_elemAbelianRep_pow_eq, map_pow, map_pow, h1]
  · rw [sg_PrimeSqPrimeNonabelian_elemAbelianRep_pow_eq', map_pow, map_pow, h2]

private noncomputable def sg_PrimeSqPrimeNonabelian_conjTheta (p : ℕ) [NeZero p] [Fact (Nat.Prime p)]
    (a b : ZMod p) (hb : b ≠ 0) : MulAut (ElemAbelianRep p) where
  toFun x := (Multiplicative.ofAdd (x.1.toAdd + a * x.2.toAdd),
              Multiplicative.ofAdd (b * x.2.toAdd))
  invFun x := (Multiplicative.ofAdd (x.1.toAdd - a * b⁻¹ * x.2.toAdd),
               Multiplicative.ofAdd (b⁻¹ * x.2.toAdd))
  left_inv x := by
    ext
    · simp only [ofAdd_add, ofAdd_toAdd, toAdd_mul, toAdd_ofAdd, ofAdd_sub, toAdd_div]
      calc
        x.1.toAdd + a * x.2.toAdd - a * b⁻¹ * (b * x.2.toAdd)
            = x.1.toAdd + a * x.2.toAdd - a * (b⁻¹ * b) * x.2.toAdd := by ring
        _ = x.1.toAdd + a * x.2.toAdd - a * 1 * x.2.toAdd := by field_simp [hb]
        _ = x.1.toAdd := by ring
    · simp [toAdd_ofAdd]; field_simp [hb]
  right_inv x := by
    ext
    · simp [toAdd_ofAdd]; ring
    · simp [toAdd_ofAdd]; field_simp [hb]
  map_mul' x y := by
    ext
    · simp [toAdd_ofAdd, toAdd_mul]; ring
    · simp [toAdd_ofAdd, toAdd_mul]; ring

/-- Any non-trivial homomorphism `ℤ/3 → Aut((ℤ/p)²)` with `3 ∤ p-1` gives a semidirect product
isomorphic to `psqPrimeNonabRep p`. -/
private theorem sg_PrimeSqPrimeNonabelian_semidirect_elem_nonab_iso (p : ℕ) (hp : Nat.Prime p) (hp3 : ¬ (3 : ℕ) ∣ p - 1)
    (hp3' : p ≠ 3)
    (φ' : Multiplicative (ZMod 3) →* MulAut (ElemAbelianRep p)) (hφ' : φ' ≠ 1) :
    Nonempty (ElemAbelianRep p ⋊[φ'] Multiplicative (ZMod 3) ≃*
      psqPrimeNonabRep p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : NeZero (3 : ℕ) := ⟨by omega⟩
  set α := φ' (Multiplicative.ofAdd 1) with hα_def
  have hg3 : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by
    calc
      (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 =
          (Multiplicative.ofAdd (1 : ZMod 3)) ^ 2 * (Multiplicative.ofAdd (1 : ZMod 3)) := by
        rw [pow_succ]
      _ = (Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3)) *
          Multiplicative.ofAdd (1 : ZMod 3) := by rw [pow_two]
      _ = Multiplicative.ofAdd ((2 : ZMod 3)) * Multiplicative.ofAdd (1 : ZMod 3) := by
        rw [← ofAdd_add]; norm_num
      _ = Multiplicative.ofAdd (((2 : ZMod 3) + (1 : ZMod 3))) := by rw [ofAdd_add]
      _ = 1 := by
        have h3zero : (3 : ZMod 3) = 0 :=
          CharP.cast_eq_zero (ZMod 3) 3
        calc
          Multiplicative.ofAdd (((2 : ZMod 3) + (1 : ZMod 3)))
              = Multiplicative.ofAdd ((3 : ZMod 3)) := by ring_nf
          _ = Multiplicative.ofAdd (0 : ZMod 3) := by rw [h3zero]
          _ = 1 := by simp
  have hα3 : α ^ 3 = 1 := by
    rw [hα_def, ← map_pow, hg3, map_one]
  have h_ord : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
    have hpos : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) ≠ 1 := by
      intro h
      have h1 := orderOf_eq_one_iff.mp h
      have : (1 : ZMod 3) = 0 := by
        simpa [ofAdd_add] using congrArg Multiplicative.toAdd h1
      norm_num at this
    have h_dvd : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) ∣ 3 :=
      orderOf_dvd_of_pow_eq_one hg3
    rcases (Nat.dvd_prime Nat.prime_three).mp h_dvd with (h | h)
    · exact absurd h hpos
    · exact h
  have htop : Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 3)) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by
      rw [Nat.card_zpowers, h_ord]
      simp)
  have hα_ne : α ≠ 1 := by
    intro h
    apply hφ'
    refine MonoidHom.ext fun k => ?_
    have hk : k ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 3)) := by
      rw [htop]; exact Subgroup.mem_top k
    rcases Subgroup.mem_zpowers_iff.mp hk with ⟨n, rfl⟩
    calc
      φ' ((Multiplicative.ofAdd (1 : ZMod 3)) ^ n) =
          (φ' (Multiplicative.ofAdd (1 : ZMod 3))) ^ n := by rw [map_zpow]
      _ = α ^ n := by rw [hα_def]
      _ = 1 ^ n := by rw [h]
      _ = 1 := by simp
      _ = (1 : MonoidHom (Multiplicative (ZMod 3)) (MulAut (ElemAbelianRep p)))
            ((Multiplicative.ofAdd (1 : ZMod 3)) ^ n) := by simp
  -- Fixed-point-free: {x | α x = x} = {1}
  have h_abel : CommGroup (ElemAbelianRep p) := by infer_instance
  have hfpf : ∀ x : ElemAbelianRep p, α x = x → x = 1 := by
    let F : Subgroup (ElemAbelianRep p) :=
      { carrier := {x | α x = x}
        one_mem' := map_one α
        mul_mem' := fun ha hb => by
          simp only [Set.mem_setOf_eq] at *; rw [map_mul, ha, hb]
        inv_mem' := fun ha => by
          simp only [Set.mem_setOf_eq] at *; rw [map_inv, ha] }
    suffices hF1 : Nat.card F = 1 by
      intro x hx
      exact Subgroup.mem_bot.mp ((Subgroup.eq_bot_of_card_eq F hF1) ▸ (hx : x ∈ F))
    have hcardH : Nat.card (Subgroup.zpowers α) ∣ 3 := by
      rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hα3
    obtain ⟨n, hn⟩ : ∃ n, Nat.card (Subgroup.zpowers α) = 3 ^ n := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hcardH with h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
    haveI h3grp : IsPGroup 3 (Subgroup.zpowers α) := IsPGroup.of_card hn
    have hFset : MulAction.fixedPoints (Subgroup.zpowers α) (ElemAbelianRep p) =
        (F : Set (ElemAbelianRep p)) := by
      ext x; rw [MulAction.mem_fixedPoints]; constructor
      · intro h; exact h ⟨α, Subgroup.mem_zpowers α⟩
      · intro hx g
        exact MulAction.mem_stabilizer_iff.mp
          (Subgroup.zpowers_le.mpr
            (MulAction.mem_stabilizer_iff.mpr (show α • x = x from hx)) g.2)
    have hmod : p ^ 2 ≡ Nat.card F [MOD 3] := by
      have h := h3grp.card_modEq_card_fixedPoints (ElemAbelianRep p)
      rw [card_elemAbelianRep hp.ne_zero] at h
      rwa [Nat.card_congr (Equiv.setCongr hFset)] at h
    have hdvd : Nat.card F ∣ p ^ 2 :=
      (card_elemAbelianRep hp.ne_zero) ▸ Subgroup.card_subgroup_dvd_card F
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    interval_cases k
    · rwa [pow_zero] at hk
    · exfalso; apply hp3
      rw [pow_one] at hk; rw [hk] at hmod
      exact (Nat.modEq_iff_dvd' hp.one_le).mp
        (Nat.ModEq.cancel_left_of_coprime
          (Nat.coprime_comm.mp ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)))
          (by rw [mul_one, ← pow_two]; exact hmod)).symm
    · have hFtop := Subgroup.eq_top_of_card_eq F (by rw [hk, card_elemAbelianRep hp.ne_zero])
      have h_all : ∀ x, α x = x := by
        intro x; have := hFtop ▸ Subgroup.mem_top x; simpa [F] using this
      have h_alpha_one : α = 1 := by
        apply MulEquiv.ext; intro x; exact h_all x
      exfalso; exact hα_ne h_alpha_one
  -- α²(x) * α(x) * x = 1
  have hrel : ∀ x : ElemAbelianRep p, α (α x) * α x * x = 1 := by
    intro x
    apply hfpf
    have h3x : α (α (α x)) = x := by
      have h := DFunLike.congr_fun hα3 x
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two] at h
      rwa [MulAut.mul_apply, MulAut.mul_apply, MulAut.one_apply] at h
    calc α (α (α x) * α x * x)
        = α (α (α x)) * α (α x) * α x := by rw [map_mul, map_mul]
      _ = x * α (α x) * α x := by rw [h3x]
      _ = α (α x) * α x * x := by
          simp only [mul_comm, mul_left_comm]
  -- Extract matrix entries from α(e₁)
  set a := (α (Multiplicative.ofAdd 1, 1)).1.toAdd
  set b := (α (Multiplicative.ofAdd 1, 1)).2.toAdd
  have hb : b ≠ 0 := by
    intro hb0
    -- If b = 0, α(e₁) = (ofAdd a, 1), so α preserves {(x, 1)}.
    -- The restriction to {(x, 1)} ≅ ℤ/p has order dividing 3, but 3 ∤ p-1,
    -- so it's trivial, meaning α(e₁) = e₁, contradicting hfpf.
    have hα_e1 : α (Multiplicative.ofAdd 1, 1) =
        ((Multiplicative.ofAdd a, 1) : ElemAbelianRep p) := by
      apply Prod.ext
      · exact (ofAdd_toAdd _).symm
      · have h2 : (α (Multiplicative.ofAdd 1, 1)).2 = Multiplicative.ofAdd b :=
          (ofAdd_toAdd _).symm
        rw [h2, hb0, ofAdd_zero]
    -- α(e₁) is in the first factor, so the restriction of α to the first factor
    -- is multiplication by a. Since α³ = 1, a³ = 1.
    have ha3 : a ^ 3 = 1 := by
      have h_pow : ∀ s : Multiplicative (ZMod p),
          α ((s, 1) : ElemAbelianRep p) =
          ((Multiplicative.ofAdd a, 1) : ElemAbelianRep p) ^
            (Multiplicative.toAdd s).val := by
        intro s; rw [sg_PrimeSqPrimeNonabelian_elemAbelianRep_pow_eq, map_pow, hα_e1]
      have h_fst : ∀ c : ZMod p,
          (α ((Multiplicative.ofAdd c, 1) : ElemAbelianRep p)).1 =
          Multiplicative.ofAdd (c * a) := by
        intro c; rw [h_pow, Prod.pow_fst, sg_PrimeSqPrimeNonabelian_ofAdd_pow_nat,
          toAdd_ofAdd, ZMod.natCast_zmod_val, mul_comm]
      have h_snd : ∀ c : ZMod p,
          (α ((Multiplicative.ofAdd c, 1) : ElemAbelianRep p)).2 = 1 := by
        intro c; rw [h_pow, Prod.pow_snd, one_pow]
      have h3 := DFunLike.congr_fun hα3
        ((Multiplicative.ofAdd (1 : ZMod p), (1 : Multiplicative (ZMod p))))
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two,
        MulAut.mul_apply, MulAut.mul_apply, MulAut.one_apply, hα_e1] at h3
      have h2_eq : α ((Multiplicative.ofAdd a, 1) : ElemAbelianRep p) =
          ((Multiplicative.ofAdd (a * a), 1) : ElemAbelianRep p) :=
        Prod.ext (h_fst a) (h_snd a)
      rw [h2_eq] at h3
      have h3_fst := congrArg Prod.fst h3
      rw [h_fst (a * a)] at h3_fst
      rw [show a ^ 3 = (a * a) * a from by ring]
      exact Multiplicative.ofAdd.injective h3_fst
    -- If a = 1, α fixes e₁, contradicting hfpf
    -- If a ≠ 1, a has order 3 in (ZMod p)ˣ, so 3 ∣ p-1, contradicting hp3
    by_cases ha1 : a = 1
    · exfalso
      have hfix : α ((Multiplicative.ofAdd 1, 1) : ElemAbelianRep p) =
          (Multiplicative.ofAdd 1, 1) := by rw [hα_e1]; simp [ha1]
      have h := hfpf _ hfix
      have h1 : (1 : ZMod p) = 0 := by
        have := congrArg (fun x => Multiplicative.toAdd (Prod.fst x)) h
        simp [toAdd_ofAdd, toAdd_one] at this
      exact one_ne_zero h1
    · apply hp3
      have ha_ne : (a : ZMod p) ≠ 0 := by
        intro h0; rw [h0] at ha3; simp at ha3
      set u : (ZMod p)ˣ := Units.mk0 a ha_ne
      have hu3 : u ^ 3 = 1 := Units.ext ha3
      have hcard_units : Nat.card (ZMod p)ˣ = p - 1 := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
      have hord3 : orderOf u = 3 := by
        have hord_dvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
        rcases (Nat.dvd_prime Nat.prime_three).mp hord_dvd with h1 | h3
        · exfalso; apply ha1
          exact Units.val_eq_one.mpr (orderOf_eq_one_iff.mp h1)
        · exact h3
      rw [← hcard_units]; exact hord3 ▸ orderOf_dvd_natCard u
  -- The conjugating automorphism
  set θ := sg_PrimeSqPrimeNonabelian_conjTheta p a b hb
  -- θ intertwines τ₀ and α: θ(τ₀ x) = α(θ x) for all x
  have hα_e1_eq : α ((Multiplicative.ofAdd 1, 1) : ElemAbelianRep p) =
      ((Multiplicative.ofAdd a, Multiplicative.ofAdd b) : ElemAbelianRep p) := by
    ext
    · exact (ofAdd_toAdd _).symm
    · exact (ofAdd_toAdd _).symm
  have hα2_e1 : α (α ((Multiplicative.ofAdd 1, 1) : ElemAbelianRep p)) =
      ((Multiplicative.ofAdd (-1 - a), Multiplicative.ofAdd (-b)) : ElemAbelianRep p) := by
    have h1 := hrel ((Multiplicative.ofAdd (1 : ZMod p), 1) : ElemAbelianRep p)
    rw [mul_assoc] at h1
    have h_eq := mul_eq_one_iff_eq_inv.mp h1
    rw [h_eq, hα_e1_eq]
    ext
    · simp [toAdd_ofAdd]; ring
    · simp only [Prod.snd_mul, Prod.snd_inv, ofAdd_neg, mul_one];
  have hintertwine : ∀ x, θ (psqPrimeTau p x) = α (θ x) := by
    suffices h : (θ.toMonoidHom).comp (psqPrimeTau p).toMonoidHom =
        (α.toMonoidHom).comp θ.toMonoidHom from
      fun x => DFunLike.congr_fun h x
    apply sg_PrimeSqPrimeNonabelian_monoidHom_elemAbelianRep_ext
    · -- e₁: θ(τ₀(ofAdd 1, 1)) = α(θ(ofAdd 1, 1))
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have hLHS : θ (psqPrimeTau p ((Multiplicative.ofAdd 1, 1) : ElemAbelianRep p)) =
          ((Multiplicative.ofAdd a, Multiplicative.ofAdd b) : ElemAbelianRep p) := by
        change sg_PrimeSqPrimeNonabelian_conjTheta p a b hb (psqPrimeTau p (Multiplicative.ofAdd 1, 1)) = _
        simp only [psqPrimeTau_apply, sg_PrimeSqPrimeNonabelian_conjTheta]
        ext <;> simp [toAdd_ofAdd]
      have hRHS : α (θ ((Multiplicative.ofAdd 1, 1) : ElemAbelianRep p)) =
          ((Multiplicative.ofAdd a, Multiplicative.ofAdd b) : ElemAbelianRep p) := by
        have hθ_e1 : θ ((Multiplicative.ofAdd 1, 1) : ElemAbelianRep p) =
            ((Multiplicative.ofAdd 1, 1) : ElemAbelianRep p) := by
          change sg_PrimeSqPrimeNonabelian_conjTheta p a b hb _ = _
          simp only [sg_PrimeSqPrimeNonabelian_conjTheta]
          ext <;> simp [toAdd_ofAdd, toAdd_one]
        rw [hθ_e1, hα_e1_eq]
      rw [hLHS, hRHS]
    · -- e₂: θ(τ₀(1, ofAdd 1)) = α(θ(1, ofAdd 1))
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have hLHS : θ (psqPrimeTau p ((1, Multiplicative.ofAdd 1) : ElemAbelianRep p)) =
          ((Multiplicative.ofAdd (-1 - a), Multiplicative.ofAdd (-b)) : ElemAbelianRep p) := by
        change sg_PrimeSqPrimeNonabelian_conjTheta p a b hb (psqPrimeTau p (1, Multiplicative.ofAdd 1)) = _
        simp only [psqPrimeTau_apply, sg_PrimeSqPrimeNonabelian_conjTheta]
        ext <;> simp [toAdd_ofAdd, toAdd_inv, toAdd_mul]; ring
      have hRHS : α (θ ((1, Multiplicative.ofAdd 1) : ElemAbelianRep p)) =
          ((Multiplicative.ofAdd (-1 - a), Multiplicative.ofAdd (-b)) : ElemAbelianRep p) := by
        have hθ_e2 : θ ((1, Multiplicative.ofAdd 1) : ElemAbelianRep p) =
            ((Multiplicative.ofAdd a, Multiplicative.ofAdd b) : ElemAbelianRep p) := by
          change sg_PrimeSqPrimeNonabelian_conjTheta p a b hb _ = _
          simp only [sg_PrimeSqPrimeNonabelian_conjTheta]
          ext <;> simp [toAdd_ofAdd]
        rw [hθ_e2, ← hα_e1_eq, hα2_e1]
      rw [hLHS, hRHS]
  -- Build the isomorphism via semidirectProductCongrConj
  have h_conj_val : (MulAut.conj θ.symm) α = psqPrimeTau p := by
    apply MulEquiv.ext
    intro x
    apply Prod.ext
    · have h := calc
        ((MulAut.conj θ.symm) α) x = (θ.symm * α * θ) x := rfl
        _ = θ.symm (α (θ x)) := rfl
        _ = θ.symm (θ (psqPrimeTau p x)) := by rw [hintertwine x]
        _ = psqPrimeTau p x := by simp
      simpa using congrArg (·.1) h
    · have h := calc
        ((MulAut.conj θ.symm) α) x = (θ.symm * α * θ) x := rfl
        _ = θ.symm (α (θ x)) := rfl
        _ = θ.symm (θ (psqPrimeTau p x)) := by rw [hintertwine x]
        _ = psqPrimeTau p x := by simp
      simpa using congrArg (·.2) h
  have h_actions_eq : (MulAut.conj θ.symm).toMonoidHom.comp φ' = psqPrimeActionHom p := by
    refine MonoidHom.ext fun k => ?_
    have hk : k ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 3)) := by
      rw [htop]; exact Subgroup.mem_top k
    rcases Subgroup.mem_zpowers_iff.mp hk with ⟨n, rfl⟩
    calc
      ((MulAut.conj θ.symm).toMonoidHom.comp φ') ((Multiplicative.ofAdd (1 : ZMod 3)) ^ n)
          = (MulAut.conj θ.symm) (φ' ((Multiplicative.ofAdd (1 : ZMod 3)) ^ n)) := rfl
      _ = (MulAut.conj θ.symm) ((φ' (Multiplicative.ofAdd (1 : ZMod 3))) ^ n) := by rw [map_zpow]
      _ = (MulAut.conj θ.symm) (α ^ n) := by rw [hα_def]
      _ = ((MulAut.conj θ.symm) α) ^ n := by rw [map_zpow]
      _ = (psqPrimeTau p) ^ n := by rw [h_conj_val]
      _ = psqPrimeActionHom p ((Multiplicative.ofAdd (1 : ZMod 3)) ^ n) := by
        rw [MonoidHom.map_zpow, psqPrimeActionHom_gen]
  exact ⟨(semidirectProductCongrConj θ.symm).trans
    (semidirectProductCongr_eq h_actions_eq)⟩

/-! ### Exhaustiveness and classification -/

/-- Three-way classification for order `p² · 3` with `3 ∤ p − 1`, `p > 3`. -/
theorem psq_prime_nonab_classification {p : ℕ} (hp : p.Prime) (hp3 : ¬ (3 : ℕ) ∣ p - 1)
    (hpgt : 3 < p) {G : Type*} [Group G] [Finite G]
    {N : ℕ} (hN : p ^ 2 * 3 = N) (hG : Nat.card G = N) :
    Nonempty (G ≃* psqPrimeRep1 p 3) ∨
    Nonempty (G ≃* psqPrimeRep2 p 3) ∨
    Nonempty (G ≃* psqPrimeNonabRep p) := by
  subst hN
  haveI : Fact p.Prime := ⟨hp⟩
  have hpq : p ≠ 3 := by omega
  have hpdvd : ¬ p ∣ 2 := by
    intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  have hcop : Nat.Coprime p 3 :=
    (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  obtain ⟨P, K, φ, _, hPcard, hKcard, ⟨e⟩⟩ :=
    psq_semidirectProduct hp Nat.prime_three hpq hpdvd hG
  have eK : (↥K) ≃* Multiplicative (ZMod 3) :=
    (prime_classification Nat.prime_three hKcard).some
  rcases prime_sq_classification hPcard with hPcyc | hPelem
  · -- P cyclic: action trivial
    obtain ⟨eP⟩ := hPcyc
    have hφtriv : φ = 1 := MonoidHom.ext fun k => by
      haveI : IsCyclic P := isCyclic_of_surjective eP.symm eP.symm.surjective
      have hk3 : k ^ 3 = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hKcard ▸ orderOf_dvd_natCard k)
      exact aut_eq_one_of_cyclic_psq hp Nat.prime_three hpq hp3 hPcard (φ k)
        (by rw [← map_pow, hk3, map_one])
    exact Or.inl ⟨e.trans <| (semidirectProductCongr_eq hφtriv).trans
      SemidirectProduct.mulEquivProd |>.trans <|
      (MulEquiv.prodCongr eP eK).trans (crtProd (p ^ 2) 3 (hcop.pow_left 2))⟩
  · -- P elementary abelian
    obtain ⟨eP⟩ := hPelem
    by_cases hφtriv : ∀ k, φ k = 1
    · -- Trivial action: abelian
      exact Or.inr (Or.inl ⟨e.trans <|
        (semidirectProductCongr_eq (MonoidHom.ext hφtriv)).trans
        SemidirectProduct.mulEquivProd |>.trans <|
        (MulEquiv.prodCongr eP eK).trans <|
        MulEquiv.prodAssoc.trans
          (MulEquiv.prodCongr (MulEquiv.refl _) (crtProd p 3 hcop))⟩)
    · -- Non-trivial action: the nonabelian class
      push Not at hφtriv
      obtain ⟨k₀, hk₀⟩ := hφtriv
      -- Transport action to ElemAbelianRep p via eP and eK
      let φ_trans : Multiplicative (ZMod 3) →* MulAut (ElemAbelianRep p) :=
        MonoidHom.mk' (fun k' => (eP.symm.trans (φ (eK.symm k'))).trans eP)
          (fun x y => by
            have h_eq : ((eP.symm.trans (φ (eK.symm (x * y)))).trans eP) =
                ((eP.symm.trans (φ (eK.symm x))).trans eP) *
                ((eP.symm.trans (φ (eK.symm y))).trans eP) := by
              apply MulEquiv.ext
              intro n
              apply Prod.ext
              · simp [MulEquiv.trans_apply, MulAut.mul_apply, map_mul, eP.symm_apply_apply]
              · simp [MulEquiv.trans_apply, MulAut.mul_apply, map_mul, eP.symm_apply_apply]
            exact h_eq)
      have hφ_ne : φ_trans ≠ 1 := by
        intro h
        apply hk₀
        have heq : φ_trans (eK k₀) = 1 := by
          simpa using congrArg (fun f => f (eK k₀)) h
        have heq' : (eP.symm.trans (φ k₀)).trans eP = 1 := by
          calc
            (eP.symm.trans (φ k₀)).trans eP =
              (eP.symm.trans (φ (eK.symm (eK k₀)))).trans eP := by rw [eK.symm_apply_apply]
            _ = φ_trans (eK k₀) := by rw [MonoidHom.mk'_apply]
            _ = 1 := heq
        ext x
        have hx := congrArg (fun (f : MulAut (ElemAbelianRep p)) => f (eP x)) heq'
        simpa [MulEquiv.trans_apply, eP.symm_apply_apply] using hx
      exact Or.inr (Or.inr ⟨e.trans <|
        (semidirectProductCongr eP eK (fun h => by
          unfold φ_trans
          apply MonoidHom.ext
          intro x
          apply Prod.ext
          · simp [MonoidHom.comp_apply, MonoidHom.mk'_apply,
              eK.symm_apply_apply, eP.symm_apply_apply]
          · simp [MonoidHom.comp_apply, MonoidHom.mk'_apply,
              eK.symm_apply_apply, eP.symm_apply_apply])) |>.trans <|
        (sg_PrimeSqPrimeNonabelian_semidirect_elem_nonab_iso p hp hp3 hpq φ_trans hφ_ne).some⟩)

/-- `IsClassif` packaging for the three classes. -/
theorem psq_prime_nonab_isClassif {p : ℕ} (hp : p.Prime) (hp3 : ¬ (3 : ℕ) ∣ p - 1)
    (hpgt : 3 < p) {N : ℕ} (hN : p ^ 2 * 3 = N) :
    IsClassif N (rep3 (psqPrimeRep1 p 3) (psqPrimeRep2 p 3)
      (psqPrimeNonabRep p)) := by
  subst hN
  exact isClassif_three _ _ _
    (card_psqPrimeRep1 hp Nat.prime_three)
    (card_psqPrimeRep2 hp Nat.prime_three)
    (by rw [card_psqPrimeNonabRep hp.ne_zero, mul_comm])
    (fun G _ hG => by
      haveI : Finite G := Nat.finite_of_card_ne_zero
        (by rw [hG]; exact Nat.mul_ne_zero (pow_ne_zero 2 hp.ne_zero) (by norm_num))
      exact psq_prime_nonab_classification hp hp3 hpgt rfl hG)
    (psq_prime_distinct hp Nat.prime_three)
    (psq_prime_nonab_distinct_ab1 hp hp3)
    (psq_prime_nonab_distinct_ab2 hp hp3)

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.Classifications.Classifications_71_to_80.Order75 -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/



/-!
# Classification of groups of order 75

`75 = 5² · 3`. Since `3 ∤ 5 − 1` and `5 > 3`, every group of order 75 is either:
1. the cyclic group `ℤ/75`,
2. the abelian but non-cyclic group `ℤ/5 × ℤ/15`, or
3. the unique nonabelian group `(ℤ/5)² ⋊ ℤ/3`.

This is the `p = 5, q = 3` instance of
`Smallgroups.UsefulTheorems.PrimeSqPrimeNonabelian`.
-/

namespace Smallgroups.Classifications.Order75

open Smallgroups.UsefulTheorems

/-- `ℤ/75` (cyclic). -/
abbrev RA : Type := psqPrimeRep1 5 3
/-- `ℤ/5 × ℤ/15`. -/
abbrev RB : Type := psqPrimeRep2 5 3
/-- `(ℤ/5)² ⋊ ℤ/3` (nonabelian). -/
abbrev RC : Type := psqPrimeNonabRep 5

variable {G : Type*} [Group G]

/-- **(1) Exhaustiveness.** Every group of order 75 is isomorphic to one of the three groups. -/
theorem classification (h : Nat.card G = 75) :
    Nonempty (G ≃* RA) ∨ Nonempty (G ≃* RB) ∨ Nonempty (G ≃* RC) := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  exact psq_prime_nonab_classification (p := 5) (by norm_num) (by decide) (by norm_num)
    (hN := by norm_num) h

private theorem sg_Order75_classif_bundle : IsClassif 75 (rep3 RA RB RC) :=
  psq_prime_nonab_isClassif (p := 5) (by norm_num) (by decide) (by norm_num)
    (by norm_num)

/-- **(2) Distinctness.** The three groups are pairwise non-isomorphic. -/
theorem distinct : ∀ i j, Nonempty (rep3 RA RB RC i ≃* rep3 RA RB RC j) → i = j :=
  sg_Order75_classif_bundle.distinct

/-- **(3) Counting.** The three groups are a complete, non-redundant list of
representatives of the groups of order 75. -/
theorem isClassif : IsClassif 75 (rep3 RA RB RC) := sg_Order75_classif_bundle

/-- **The number of isomorphism classes of groups of order 75 is exactly `3`.** -/
theorem numIsoClasses_eq {k : ℕ} {rep : Fin k → Type} [∀ i, Group (rep i)]
    (h : IsClassif 75 rep) : k = 3 :=
  (isClassif.card_unique h).symm

end Smallgroups.Classifications.Order75

end


section

/- Original module Smallgroups.UsefulTheorems.Order2PSq -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/






/-!
# Groups of order `2 p²` (`p` an odd prime): the five representatives

For an odd prime `p`, there are exactly **five** groups of order `2 p²` up to isomorphism. This file
sets up the five representatives and proves each has order `2 p²`.

* `R1 = ℤ/2p²` (cyclic),
* `R2 = ℤ/p × ℤ/2p` (abelian, non-cyclic),
* `R3 = D_{p²}` (dihedral of order `2p²`; Sylow-`p` cyclic),
* `R4 = D_p × ℤ/p` (Sylow-`p` elementary abelian, center `ℤ/p`),
* `R5 = (ℤ/p)² ⋊₋₁ ℤ/2` (generalized dihedral; center trivial).

By `psq_semidirectProduct` (with `q = 2`, where `p ∤ q − 1` is automatic) every group of order
`2 p²` is `P ⋊[φ] ℤ/2` with `P` the abelian Sylow-`p` subgroup, so the classification reduces to
the involution `φ(1) ∈ Aut P`.
-/

namespace Smallgroups.UsefulTheorems

open scoped BigOperators

/-! ### The inversion action (for the generalized dihedral representative) -/

/-- Inversion `x ↦ x⁻¹` as an automorphism of a commutative group. -/
def invAut (G : Type*) [CommGroup G] : MulAut G where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

@[simp] theorem invAut_apply {G : Type*} [CommGroup G] (x : G) : invAut G x = x⁻¹ := rfl

theorem invAut_sq (G : Type*) [CommGroup G] : invAut G ^ 2 = 1 := by
  ext x; simp [sq]

/-- The action of `ℤ/2` on a commutative group by inversion. -/
noncomputable def invActionHom (G : Type*) [CommGroup G] :
    Multiplicative (ZMod 2) →* MulAut G :=
  MonoidHom.mk' (fun x => invAut G ^ (Multiplicative.toAdd x).val)
    (fun a b => pow_val_add (invAut_sq G) (Multiplicative.toAdd a) (Multiplicative.toAdd b))

/-! ### The five representatives -/

variable (p : ℕ)

/-- `ℤ/2p²` (cyclic). -/
abbrev R1 : Type := Multiplicative (ZMod (2 * p ^ 2))
/-- `ℤ/p × ℤ/2p` (abelian, non-cyclic). -/
abbrev R2 : Type := Multiplicative (ZMod p) × Multiplicative (ZMod (2 * p))
/-- `D_{p²}` (dihedral of order `2p²`). -/
abbrev R3 : Type := DihedralGroup (p ^ 2)
/-- `D_p × ℤ/p`. -/
abbrev R4 : Type := DihedralGroup p × Multiplicative (ZMod p)
/-- `(ℤ/p)² ⋊₋₁ ℤ/2` (generalized dihedral). -/
noncomputable abbrev R5 : Type :=
  Multiplicative (ZMod p × ZMod p) ⋊[invActionHom (Multiplicative (ZMod p × ZMod p))]
    Multiplicative (ZMod 2)

/-! ### Cardinalities -/

variable [Fact p.Prime]

private theorem sg_Order2PSq_card_mult_zmod (n : ℕ) [NeZero n] : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private theorem sg_Order2PSq_two_psq_ne : 2 * p ^ 2 ≠ 0 := by
  have := (Fact.out (p := p.Prime)).pos; positivity

theorem card_R1 : Nat.card (R1 p) = 2 * p ^ 2 := by
  haveI : NeZero (2 * p ^ 2) := ⟨sg_Order2PSq_two_psq_ne p⟩
  exact sg_Order2PSq_card_mult_zmod _

theorem card_R2 : Nat.card (R2 p) = 2 * p ^ 2 := by
  have hp := (Fact.out (p := p.Prime)).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  haveI : NeZero (2 * p) := ⟨by positivity⟩
  rw [Nat.card_prod, sg_Order2PSq_card_mult_zmod, sg_Order2PSq_card_mult_zmod]; ring

omit [Fact p.Prime] in
theorem card_R3 : Nat.card (R3 p) = 2 * p ^ 2 := DihedralGroup.nat_card

theorem card_R4 : Nat.card (R4 p) = 2 * p ^ 2 := by
  have hp := (Fact.out (p := p.Prime)).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  rw [Nat.card_prod, DihedralGroup.nat_card, sg_Order2PSq_card_mult_zmod]; ring

theorem card_R5 : Nat.card (R5 p) = 2 * p ^ 2 := by
  have hp := (Fact.out (p := p.Prime)).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, sg_Order2PSq_card_mult_zmod 2,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_prod, ZMod.card]
  ring

/-! ### Commutativity / non-commutativity -/

omit [Fact p.Prime] in
theorem R1_comm : ∀ a b : R1 p, a * b = b * a := fun a b => mul_comm a b

theorem R2_comm : ∀ a b : R2 p, a * b = b * a := fun a b => mul_comm a b

variable {p}

private theorem sg_Order2PSq_two_ne_zero_p (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by push_cast; ring, Ne,
    CharP.cast_eq_zero_iff (ZMod p) p]
  exact fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

private theorem sg_Order2PSq_two_ne_zero_psq (hp2 : p ≠ 2) : (2 : ZMod (p ^ 2)) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [show (2 : ZMod (p ^ 2)) = ((2 : ℕ) : ZMod (p ^ 2)) by push_cast; ring, Ne,
    CharP.cast_eq_zero_iff (ZMod (p ^ 2)) (p ^ 2)]
  intro hd
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have : p ^ 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hd
  nlinarith [h3]

/-- `D_{p²}` is non-abelian. -/
theorem R3_not_comm (hp2 : p ≠ 2) : ¬ ∀ a b : R3 p, a * b = b * a := by
  intro h
  have key := h (DihedralGroup.r 1) (DihedralGroup.sr 0)
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at key
  apply sg_Order2PSq_two_ne_zero_psq hp2
  linear_combination -key

/-- `D_p × ℤ/p` is non-abelian. -/
theorem R4_not_comm (hp2 : p ≠ 2) : ¬ ∀ a b : R4 p, a * b = b * a := by
  intro h
  have key := h (DihedralGroup.r 1, 1) (DihedralGroup.sr 0, 1)
  rw [Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.mk.injEq] at key
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at key
  apply sg_Order2PSq_two_ne_zero_p hp2
  linear_combination -key.1

@[simp] theorem invActionHom_gen {G : Type*} [CommGroup G] :
    invActionHom G (Multiplicative.ofAdd 1) = invAut G := by
  change invAut G ^ ((1 : ZMod 2).val) = invAut G
  rw [show (1 : ZMod 2).val = 1 from by decide, pow_one]

/-- The generalized dihedral group `(ℤ/p)² ⋊₋₁ ℤ/2` is non-abelian. -/
theorem R5_not_comm (hp2 : p ≠ 2) : ¬ ∀ a b : R5 p, a * b = b * a := by
  intro h
  set N := Multiplicative (ZMod p × ZMod p)
  set n : N := Multiplicative.ofAdd ((1, 0) : ZMod p × ZMod p) with hn
  have key := h (SemidirectProduct.inr (Multiplicative.ofAdd 1)) (SemidirectProduct.inl n)
  have hleft := congrArg SemidirectProduct.left key
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, invActionHom_gen, invAut_apply,
    map_one, one_mul, mul_one] at hleft
  -- `hleft : n⁻¹ = n`, i.e. `n * n = 1`, contradicting `(2,0) ≠ 0`
  apply sg_Order2PSq_two_ne_zero_p hp2
  have hn2 : n * n = 1 := by nth_rewrite 1 [← hleft]; exact inv_mul_cancel n
  have h0 : Multiplicative.toAdd (n * n) = 0 := by rw [hn2]; rfl
  rw [toAdd_mul, hn] at h0
  simp only [toAdd_ofAdd, Prod.mk_add_mk] at h0
  have hfst := congrArg Prod.fst h0
  simp only [Prod.fst_zero] at hfst
  linear_combination hfst

/-! ### Distinguishing the two abelian representatives -/

instance R1_isCyclic : IsCyclic (R1 p) := inferInstance

theorem R2_not_isCyclic : ¬ IsCyclic (R2 p) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  haveI : NeZero (2 * p) := ⟨Nat.mul_ne_zero (by norm_num) hp.pos.ne'⟩
  intro h
  have hcop := coprime_card_of_isCyclic_prod
    (Multiplicative (ZMod p)) (Multiplicative (ZMod (2 * p)))
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hcop
  rw [Nat.coprime_mul_iff_right] at hcop
  exact absurd ((Nat.gcd_self p).symm.trans hcop.2) hp.one_lt.ne'

/-- `ℤ/2p²` (cyclic) is not isomorphic to `ℤ/p × ℤ/2p` (non-cyclic). -/
theorem R1_not_mulEquiv_R2 : ¬ Nonempty (R1 p ≃* R2 p) := by
  rintro ⟨e⟩
  exact R2_not_isCyclic (isCyclic_of_surjective e e.surjective)

/-! ### Distinguishing the three non-abelian representatives by element orders

`D_{p²}` has an element of order `p²` (the others do not); `D_p × ℤ/p` has an element of order `2p`
(the others do not). Both invariants are preserved by isomorphism (`orderOf_injective`). -/

/-- Two groups with a separating "order-`m` element exists" status are non-isomorphic. -/
theorem not_mulEquiv_of_orderOf {A B : Type*} [Group A] [Group B] {m : ℕ}
    (hA : ∃ g : A, orderOf g = m) (hB : ∀ g : B, orderOf g ≠ m) : ¬ Nonempty (A ≃* B) := by
  rintro ⟨e⟩
  obtain ⟨g, hg⟩ := hA
  refine hB (e g) ?_
  rw [← hg]
  exact orderOf_injective e.toMonoidHom e.injective g

/-- From `∀ g, g^a = 1`, no element has an order `m` not dividing `a`. -/
theorem orderOf_ne_of_pow {G : Type*} [Group G] {a m : ℕ} (h : ∀ g : G, g ^ a = 1)
    (hm : ¬ m ∣ a) (g : G) : orderOf g ≠ m :=
  fun hg => hm (hg ▸ orderOf_dvd_of_pow_eq_one (h g))

/-- From `∀ g, g^a = 1 ∨ g^b = 1`, no element has an order `m` dividing neither `a` nor `b`. -/
theorem orderOf_ne_of_pow_or {G : Type*} [Group G] {a b m : ℕ} (h : ∀ g : G, g ^ a = 1 ∨ g ^ b = 1)
    (ha : ¬ m ∣ a) (hb : ¬ m ∣ b) (g : G) : orderOf g ≠ m := by
  intro hg
  rcases h g with h1 | h1
  · exact ha (hg ▸ orderOf_dvd_of_pow_eq_one h1)
  · exact hb (hg ▸ orderOf_dvd_of_pow_eq_one h1)

private theorem sg_Order2PSq_hp3 (hp2 : p ≠ 2) : 3 ≤ p := by
  have := (Fact.out (p := p.Prime)).two_le; omega

/-- Every element of `(ℤ/p)²` (multiplicative) is `p`-torsion. -/
private theorem sg_Order2PSq_pow_p_eq_one_zmodsq (m : Multiplicative (ZMod p × ZMod p)) : m ^ p = 1 := by
  have h0 : p • m.toAdd = (0 : ZMod p × ZMod p) := Prod.ext (by simp) (by simp)
  rw [← ofAdd_toAdd m, ← ofAdd_nsmul, h0, ofAdd_zero]

omit [Fact p.Prime] in
/-- `D_{p²}` has an element of order `p²`. -/
theorem R3_hasOrderPSq : ∃ g : R3 p, orderOf g = p ^ 2 :=
  ⟨DihedralGroup.r 1, DihedralGroup.orderOf_r_one⟩

/-- Every element of `D_p × ℤ/p` is killed by `2p` (so none has order `p²`). -/
theorem R4_pow (g : R4 p) : g ^ (2 * p) = 1 := by
  obtain ⟨x, y⟩ := g
  have hx : x ^ (2 * p) = 1 := by
    rw [← DihedralGroup.card (n := p)]; exact pow_card_eq_one
  have hy : y ^ (2 * p) = 1 := by
    have hyp : y ^ p = 1 := by
      have h1 : y ^ Fintype.card (Multiplicative (ZMod p)) = 1 := pow_card_eq_one
      rwa [Fintype.card_multiplicative, ZMod.card] at h1
    rw [mul_comm, pow_mul, hyp, one_pow]
  rw [Prod.pow_mk, hx, hy]; rfl

/-- Every element of the generalized dihedral group satisfies `g^p = 1` or `g² = 1` (so none has
order `p²` or `2p`). -/
theorem R5_pow (g : R5 p) : g ^ p = 1 ∨ g ^ 2 = 1 := by
  have hcase : g.right = 1 ∨ g.right = Multiplicative.ofAdd 1 := by
    obtain ⟨x, hx⟩ : ∃ x : ZMod 2, Multiplicative.ofAdd x = g.right := ⟨g.right.toAdd, by simp⟩
    revert hx; fin_cases x <;> intro hx
    · exact Or.inl (by rw [← hx]; rfl)
    · exact Or.inr hx.symm
  rcases hcase with hr | hr
  · left
    have hg : g = SemidirectProduct.inl g.left :=
      SemidirectProduct.ext rfl (by rw [hr]; rfl)
    rw [hg, ← map_pow, sg_Order2PSq_pow_p_eq_one_zmodsq, map_one]
  · right
    rw [sq]
    refine SemidirectProduct.ext ?_ ?_
    · simp [SemidirectProduct.mul_left, hr, invActionHom_gen]
    · rw [SemidirectProduct.mul_right, hr, SemidirectProduct.one_right]; decide

/-- `D_p × ℤ/p` has an element of order `2p`. -/
theorem R4_hasOrder2p (hp2 : p ≠ 2) : ∃ g : R4 p, orderOf g = 2 * p := by
  have hp : p.Prime := Fact.out
  refine ⟨(DihedralGroup.sr 0, Multiplicative.ofAdd 1),
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (R4_pow _)) ?_⟩
  set o := orderOf ((DihedralGroup.sr (0 : ZMod p), Multiplicative.ofAdd (1 : ZMod p)) : R4 p)
  have hpow : ((DihedralGroup.sr (0 : ZMod p), Multiplicative.ofAdd (1 : ZMod p)) : R4 p) ^ o = 1 :=
    pow_orderOf_eq_one _
  rw [Prod.pow_mk, Prod.ext_iff] at hpow
  simp only [Prod.fst_one, Prod.snd_one] at hpow
  have h2 : 2 ∣ o := DihedralGroup.orderOf_sr (0 : ZMod p) ▸ orderOf_dvd_of_pow_eq_one hpow.1
  have hpd : p ∣ o := by
    have := orderOf_dvd_of_pow_eq_one hpow.2
    rwa [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at this
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)) h2 hpd

/-! ### Splitting the five representatives into abelian and non-abelian families

We feed `PairwiseNonMulEquiv.sum`: the abelian pair `[R1, R2]` and the non-abelian triple
`[R3, R4, R5]`, which are disjoint because the first are commutative and the second are not. This
replaces the six individual abelian-vs-non-abelian non-isomorphism checks with a single appeal to
`pairwise_disjoint_of_comm_noncomm`. -/

/-- The abelian representatives `[ℤ/2p², ℤ/p × ℤ/2p]`. -/
abbrev abelianFam (p : ℕ) : Fin 2 → Type := rep2 (R1 p) (R2 p)

/-- The non-abelian representatives `[D_{p²}, D_p × ℤ/p, gen. dihedral]`. -/
noncomputable abbrev nonabFam (p : ℕ) : Fin 3 → Type := rep3 (R3 p) (R4 p) (R5 p)

theorem abelianFam_comm : ∀ i, ∀ a b : abelianFam p i, a * b = b * a := by
  intro i; fin_cases i
  · exact R1_comm p
  · exact R2_comm p

theorem nonabFam_noncomm (hp2 : p ≠ 2) : ∀ j, ¬ ∀ a b : nonabFam p j, a * b = b * a := by
  intro j; fin_cases j
  · exact R3_not_comm hp2
  · exact R4_not_comm hp2
  · exact R5_not_comm hp2

/-- The abelian and non-abelian families are disjoint (no abelian rep is `≃*` a non-abelian one). -/
theorem abelian_nonab_disjoint (hp2 : p ≠ 2) :
    ∀ i j, ¬ Nonempty (abelianFam p i ≃* nonabFam p j) :=
  pairwise_disjoint_of_comm_noncomm (abelianFam_comm (p := p)) (nonabFam_noncomm hp2)

/-- The two abelian representatives are non-isomorphic (cyclic vs non-cyclic). -/
theorem abelianFam_pairwise : PairwiseNonMulEquiv (abelianFam p) := by
  intro i j hiso
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hiso R1_not_mulEquiv_R2
  · exact absurd ⟨hiso.some.symm⟩ R1_not_mulEquiv_R2
  · rfl

/-- The three non-abelian representatives are pairwise non-isomorphic (`D_{p²}` alone has an
order-`p²` element; `D_p × ℤ/p` alone has an order-`2p` element). -/
theorem nonabFam_pairwise (hp2 : p ≠ 2) : PairwiseNonMulEquiv (nonabFam p) := by
  have hp : p.Prime := Fact.out
  have h3 := sg_Order2PSq_hp3 hp2
  have h34 : ¬ Nonempty (R3 p ≃* R4 p) :=
    not_mulEquiv_of_orderOf R3_hasOrderPSq
      (orderOf_ne_of_pow R4_pow (fun h => by have := Nat.le_of_dvd (by positivity) h; nlinarith))
  have h35 : ¬ Nonempty (R3 p ≃* R5 p) :=
    not_mulEquiv_of_orderOf R3_hasOrderPSq
      (orderOf_ne_of_pow_or R5_pow
        (fun h => by have := Nat.le_of_dvd hp.pos h; nlinarith)
        (fun h => by have := Nat.le_of_dvd (by norm_num) h; nlinarith))
  have h45 : ¬ Nonempty (R4 p ≃* R5 p) :=
    not_mulEquiv_of_orderOf (R4_hasOrder2p hp2)
      (orderOf_ne_of_pow_or R5_pow
        (fun h => by have := Nat.le_of_dvd hp.pos h; omega)
        (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega))
  intro i j hiso
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact absurd hiso ‹_›
      | exact absurd (Nonempty.intro hiso.some.symm) ‹_›

/-- **The five representatives of order `2p²` are pairwise non-isomorphic**, assembled by
`PairwiseNonMulEquiv.sum` from the abelian pair, the non-abelian triple, and their disjointness. -/
theorem all_pairwise (hp2 : p ≠ 2) :
    PairwiseNonMulEquiv (Sum.elim (abelianFam p) (nonabFam p)) :=
  abelianFam_pairwise.sum (nonabFam_pairwise hp2) (abelian_nonab_disjoint hp2)

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.UsefulTheorems.Order4P -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/










/-!
# Classification of groups of order `4p` (`p` odd prime, `p ≥ 5`)

Every group of order `4p` with `p ≥ 5` has a normal Sylow-`p` subgroup (since `n_p ∣ 4` and
`n_p ≡ 1 [MOD p]` forces `n_p = 1`), so `G ≅ ℤ/p ⋊ H` where `H` has order `4`.

The Sylow-2 subgroup `H` is either cyclic (`ℤ/4`) or elementary abelian (`ℤ/2 × ℤ/2`).

## Cyclic Sylow-2 case (`H ≅ ℤ/4`)

The action `φ : ℤ/4 → Aut(ℤ/p) ≅ (ℤ/(p-1))` sends the generator to a unit `m` with `m⁴ ≡ 1`.
- `m = 1` : trivial action → `ℤ/4p` (Type I)
- `m = -1`: inversion → `ℤ/p ⋊_{-1} ℤ/4` (Type III)
- `m² = -1`: only when `p ≡ 1 [MOD 4]` → `ℤ/p ⋊_m ℤ/4` (Type IV)

## Klein four Sylow-2 case (`H ≅ ℤ/2 × ℤ/2`)

Each generator maps to an involution `±1` in `Aut(ℤ/p)`.
- Both trivial: `ℤ/2 × ℤ/2p` (Type II)
- At least one nontrivial: `ℤ/2 × D_{2p}` (Type V)

## Results

When `p ≡ 3 [MOD 4]` (`p > 3`): **4 classes** (I, II, III, V)
When `p ≡ 1 [MOD 4]`: **5 classes** (I, II, III, IV, V)
-/

namespace Smallgroups.UsefulTheorems

open Sylow

variable {G : Type*} [Group G]

/-! ### Sylow-p normality for order `4p`, `p ≥ 5` -/

/-- The Sylow `p`-subgroup is unique when `|G| = 4p` and `p ≥ 5`. -/
theorem card_sylow_p_eq_one_of_card_4p {p : ℕ} (hp : p.Prime) (hpge : 5 ≤ p)
    [Finite G] (hG : Nat.card G = 4 * p) :
    Nat.card (Sylow p G) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P0⟩ := (Sylow.nonempty : Nonempty (Sylow p G))
  have hndvd_p : ¬ p ∣ Nat.card (Sylow p G) := not_dvd_card_sylow p G
  have hdvd4p : Nat.card (Sylow p G) ∣ 4 * p :=
    hG ▸ (P0.card_dvd_index.trans (Subgroup.index_dvd_card _))
  have hcop : Nat.Coprime (Nat.card (Sylow p G)) p :=
    (hp.coprime_iff_not_dvd.mpr hndvd_p).symm
  have hdvd4 : Nat.card (Sylow p G) ∣ 4 := hcop.dvd_of_dvd_mul_right hdvd4p
  have hmod := card_sylow_modEq_one p G
  have hle : Nat.card (Sylow p G) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
  have hpos : 0 < Nat.card (Sylow p G) := Nat.card_pos
  have hlt : Nat.card (Sylow p G) < p := by omega
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
  exact hmod

/-- The Sylow-p subgroup of a group of order `4p` is normal when `p ≥ 5`. -/
theorem sylow_p_normal_of_card_4p {p : ℕ} (hp : p.Prime) (hpge : 5 ≤ p)
    [Finite G] (hG : Nat.card G = 4 * p) (P : Sylow p G) :
    (↑P : Subgroup G).Normal := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Subsingleton (Sylow p G) :=
    (Nat.card_eq_one_iff_unique.mp (card_sylow_p_eq_one_of_card_4p hp hpge hG)).1
  exact normal_of_subsingleton P

/-- The Sylow-p subgroup of a group of order `4p` has order `p`. -/
theorem card_sylow_p_subgroup_of_card_4p {p : ℕ} (hp : p.Prime) (hpge : 5 ≤ p)
    [Finite G] (hG : Nat.card G = 4 * p) (P : Sylow p G) :
    Nat.card (↑P : Subgroup G) = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ 4 := by
    intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  have hfact : (4 * p).factorization p = 1 := by
    rw [Nat.factorization_mul (by norm_num) hp.pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.Prime.factorization_self hp, zero_add]
  rw [Sylow.card_eq_multiplicity, hG, hfact, pow_one]

/-- **Schur–Zassenhaus reduction for order `4p` with `p ≥ 5`.** The group splits as
`N ⋊[φ] H` where `N` is the normal Sylow-`p` subgroup (order `p`) and `H` has order `4`. -/
theorem fourP_semidirectProduct {p : ℕ} (hp : p.Prime) (hpge : 5 ≤ p)
    [Finite G] (hG : Nat.card G = 4 * p) :
    ∃ (N H : Subgroup G) (φ : H →* MulAut N),
      N.Normal ∧ Nat.card N = p ∧ Nat.card H = 4 ∧
        Nonempty (G ≃* SemidirectProduct N H φ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P0⟩ := (Sylow.nonempty : Nonempty (Sylow p G))
  haveI hnorm : (↑P0 : Subgroup G).Normal := sylow_p_normal_of_card_4p hp hpge hG P0
  have hcardN : Nat.card (↑P0 : Subgroup G) = p := card_sylow_p_subgroup_of_card_4p hp hpge hG P0
  haveI : (↑P0 : Subgroup G).FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  have hcop : Nat.Coprime (Nat.card (↑P0 : Subgroup G)) (↑P0 : Subgroup G).index := by
    rw [hcardN]
    have := P0.not_dvd_index
    exact hp.coprime_iff_not_dvd.mpr this
  obtain ⟨H, φ, ⟨e⟩⟩ := schurZassenhaus_semidirectProduct (↑P0 : Subgroup G) hcop
  have hcardH : Nat.card H = 4 := by
    have h1 : Nat.card G = Nat.card (↑P0 : Subgroup G) * Nat.card H := by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
    rw [hG, hcardN, mul_comm] at h1
    exact (Nat.eq_of_mul_eq_mul_left hp.pos h1).symm
  exact ⟨↑P0, H, φ, hnorm, hcardN, hcardH, ⟨e⟩⟩

/-! ### Representative types -/

variable (p : ℕ)

/-- Type I: `ℤ/4p` (cyclic). -/
abbrev fourP_I : Type := Multiplicative (ZMod (4 * p))

/-- Type II: `ℤ/2 × ℤ/2p`. -/
abbrev fourP_II : Type := Multiplicative (ZMod 2) × Multiplicative (ZMod (2 * p))

/-- Type III: `ℤ/p ⋊_{-1} ℤ/4` (the generator of `ℤ/4` acts by inversion on `ℤ/p`). -/
private theorem sg_Order4P_neg_one_pow_four_units : (-1 : (ZMod p)ˣ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from by ring, pow_mul]; simp [sq]

noncomputable abbrev fourP_III : Type :=
  NonabRep (-1 : (ZMod p)ˣ) (sg_Order4P_neg_one_pow_four_units p)

/-- Type IV: `ℤ/p ⋊_c ℤ/4` where `c² = -1` in `(ℤ/p)ˣ`.
Only exists when `p ≡ 1 [MOD 4]`. -/
noncomputable abbrev fourP_IV (c : (ZMod p)ˣ) (hc : c ^ 4 = 1) : Type :=
  NonabRep c hc

/-- Type V: `ℤ/2 × D_{2p}`. -/
abbrev fourP_V : Type := Multiplicative (ZMod 2) × DihedralGroup p

/-! ### Cardinalities -/

variable [Fact p.Prime]

private theorem sg_Order4P_four_p_ne_zero : 4 * p ≠ 0 := by
  have := (Fact.out (p := p.Prime)).pos; positivity

private theorem sg_Order4P_two_p_ne_zero : 2 * p ≠ 0 := by
  have := (Fact.out (p := p.Prime)).pos; positivity

theorem card_fourP_I : Nat.card (fourP_I p) = 4 * p := by
  haveI : NeZero (4 * p) := ⟨sg_Order4P_four_p_ne_zero p⟩
  exact card_cyclicRep (sg_Order4P_four_p_ne_zero p)

theorem card_fourP_II : Nat.card (fourP_II p) = 4 * p := by
  haveI : NeZero (2 * p) := ⟨sg_Order4P_two_p_ne_zero p⟩
  rw [Nat.card_prod, card_cyclicRep (by norm_num : (2 : ℕ) ≠ 0),
    card_cyclicRep (sg_Order4P_two_p_ne_zero p)]
  ring

theorem card_fourP_III (_ : p ≠ 2) : Nat.card (fourP_III p) = 4 * p := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).pos.ne'⟩
  rw [fourP_III, card_nonabRep]
  ring

theorem card_fourP_IV (c : (ZMod p)ˣ) (hc : c ^ 4 = 1) :
    Nat.card (fourP_IV p c hc) = 4 * p := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).pos.ne'⟩
  rw [fourP_IV, card_nonabRep]
  ring

omit [Fact p.Prime] in
theorem card_fourP_V : Nat.card (fourP_V p)  = 4 * p := by
  rw [fourP_V, Nat.card_prod, card_cyclicRep (by norm_num : (2 : ℕ) ≠ 0),
    DihedralGroup.nat_card]
  ring

/-! ### Commutativity / non-commutativity -/

omit [Fact p.Prime] in
theorem fourP_I_comm : ∀ a b : fourP_I p, a * b = b * a := fun a b => mul_comm a b

omit [Fact p.Prime] in
theorem fourP_II_comm : ∀ a b : fourP_II p, a * b = b * a := fun a b => mul_comm a b

theorem fourP_III_not_comm (hp2 : p ≠ 2) :
    ¬ ∀ a b : fourP_III p, a * b = b * a := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).pos.ne'⟩
  have hne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have h1 := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at h1
    have h2 : (2 : ZMod p) = 0 := by
      have h3 := sub_eq_zero.mpr h1
      rw [show (-1 : ZMod p) - 1 = -2 from by ring] at h3
      exact neg_eq_zero.mp h3
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from by push_cast; ring] at h2
    have h3 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2
    have h4 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h3
    exact hp2 (le_antisymm h4 (Fact.out (p := p.Prime)).two_le)
  exact nonabRep_not_comm (by norm_num) (-1) _ hne

theorem fourP_IV_not_comm (c : (ZMod p)ˣ) (hc : c ^ 4 = 1) (hc1 : c ≠ 1) :
    ¬ ∀ a b : fourP_IV p c hc, a * b = b * a := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).pos.ne'⟩
  exact nonabRep_not_comm (by norm_num) c hc hc1

theorem fourP_V_not_comm (hp1 : 2 < p) :
    ¬ ∀ a b : fourP_V p, a * b = b * a := by
  intro hcomm
  haveI : NeZero p := ⟨by omega⟩
  have h := hcomm (1, DihedralGroup.r 1) (1, DihedralGroup.sr 0)
  simp only [Prod.mk_mul_mk, mul_one] at h
  have h1 := congr_arg Prod.snd h
  simp only at h1
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h1
  have h2 := DihedralGroup.sr.inj h1
  have h3 : (-1 : ZMod p) = 1 := by
    have : (-1 : ZMod p) = 0 - 1 := by ring
    rw [this, h2]; ring
  have h4 : (2 : ZMod p) = 0 := by
    have h5 := sub_eq_zero.mpr h3
    rw [show (-1 : ZMod p) - 1 = -2 from by ring] at h5
    exact neg_eq_zero.mp h5
  rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from by push_cast; ring] at h4
  have h5 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h4
  have h6 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h5
  omega

/-! ### Distinctness -/

theorem fourP_II_not_isCyclic (_ : p ≠ 2) : ¬ IsCyclic (fourP_II p) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (2 * p) := ⟨sg_Order4P_two_p_ne_zero p⟩
  intro h
  have hcop := coprime_card_of_isCyclic_prod
    (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * p)))
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hcop
  rw [Nat.coprime_mul_iff_right] at hcop
  exact absurd hcop.1 (by simp [Nat.Coprime])

theorem fourP_I_ne_II (hp2 : p ≠ 2) : ¬ Nonempty (fourP_I p ≃* fourP_II p) := by
  rintro ⟨e⟩
  exact fourP_II_not_isCyclic p hp2 (isCyclic_of_surjective e e.surjective)

theorem fourP_I_ne_III (hp2 : p ≠ 2) :
    ¬ Nonempty (fourP_I p ≃* fourP_III p) :=
  isEmpty_mulEquiv_of_comm_noncomm (fourP_I_comm p) (fourP_III_not_comm p hp2)

theorem fourP_I_ne_IV (c : (ZMod p)ˣ) (hc : c ^ 4 = 1) (hc1 : c ≠ 1) :
    ¬ Nonempty (fourP_I p ≃* fourP_IV p c hc) :=
  isEmpty_mulEquiv_of_comm_noncomm (fourP_I_comm p) (fourP_IV_not_comm p c hc hc1)

theorem fourP_I_ne_V (hp1 : 2 < p) :
    ¬ Nonempty (fourP_I p ≃* fourP_V p) :=
  isEmpty_mulEquiv_of_comm_noncomm (fourP_I_comm p) (fourP_V_not_comm p hp1)

theorem fourP_II_ne_III (hp2 : p ≠ 2) :
    ¬ Nonempty (fourP_II p ≃* fourP_III p) :=
  isEmpty_mulEquiv_of_comm_noncomm (fourP_II_comm p) (fourP_III_not_comm p hp2)

theorem fourP_II_ne_IV (c : (ZMod p)ˣ) (hc : c ^ 4 = 1) (hc1 : c ≠ 1) :
    ¬ Nonempty (fourP_II p ≃* fourP_IV p c hc) :=
  isEmpty_mulEquiv_of_comm_noncomm (fourP_II_comm p) (fourP_IV_not_comm p c hc hc1)

theorem fourP_II_ne_V (hp1 : 2 < p) :
    ¬ Nonempty (fourP_II p ≃* fourP_V p) :=
  isEmpty_mulEquiv_of_comm_noncomm (fourP_II_comm p) (fourP_V_not_comm p hp1)

private theorem sg_Order4P_fourP_V_pow_2p [NeZero p] :
    ∀ g : fourP_V p, g ^ (2 * p) = 1 := by
  intro ⟨a, d⟩
  simp only [Prod.pow_mk, Prod.mk_eq_one]
  constructor
  · rw [pow_mul]
    suffices h : a ^ 2 = 1 by rw [h, one_pow]
    rw [sq, ← ofAdd_toAdd a, ← ofAdd_add, CharTwo.add_self_eq_zero, ofAdd_zero]
  · cases d with
    | r i =>
      rw [DihedralGroup.r_pow, DihedralGroup.one_def, DihedralGroup.r.injEq]
      push_cast
      simp
    | sr i =>
      rw [pow_mul, sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero, one_pow]

private theorem sg_Order4P_fourP_V_no_order4 (hp1 : 2 < p) (hp : Nat.Prime p) :
    ∀ g : fourP_V p, orderOf g ≠ 4 := by
  haveI : NeZero p := ⟨by omega⟩
  have hndvd : ¬ (4 : ℕ) ∣ 2 * p := by
    rintro ⟨k, hk⟩
    have : 2 ∣ p := ⟨k, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 2 this with h | h <;> omega
  exact fun g => orderOf_ne_of_pow (sg_Order4P_fourP_V_pow_2p p) hndvd g

private theorem sg_Order4P_nonabRep_has_order4 [NeZero p] (c : (ZMod p)ˣ) (hc : c ^ 4 = 1) :
    ∃ g : NonabRep c hc, orderOf g = 4 := by
  use SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))
  rw [orderOf_injective (SemidirectProduct.inr : Multiplicative (ZMod 4) →* _)
    SemidirectProduct.inr_injective]
  rw [orderOf_ofAdd_eq_addOrderOf]
  exact ZMod.addOrderOf_one 4

private theorem sg_Order4P_actionHom_one_eq [NeZero p] [NeZero q]
    (hc : (1 : (ZMod p)ˣ) ^ q = 1) (x : Multiplicative (ZMod q))
    (y : Multiplicative (ZMod p)) :
    (actionHom (1 : (ZMod p)ˣ) hc x) y = y := by
  obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective y
  simp [actionHom_apply]

private theorem sg_Order4P_nonabRep_comm_of_trivial [NeZero p] [NeZero q]
    (hc : (1 : (ZMod p)ˣ) ^ q = 1) :
    ∀ a b : NonabRep (1 : (ZMod p)ˣ) hc, a * b = b * a := by
  intro a b
  refine SemidirectProduct.ext ?_ ?_
  · change a.left * (actionHom 1 hc a.right) b.left =
        b.left * (actionHom 1 hc b.right) a.left
    simp [sg_Order4P_actionHom_one_eq, mul_comm]
  · exact mul_comm a.right b.right

private theorem sg_Order4P_sq_eq_neg_one_of_pow_four [NeZero p]
    (c : (ZMod p)ˣ) (hc : c ^ 4 = 1) (hc1 : c ≠ 1) (hcn1 : c ≠ -1) :
    c ^ 2 = -1 := by
  have hcsq_sq : (c ^ 2) ^ 2 = 1 := by rw [← pow_mul]; norm_num; exact hc
  have hcsq_ne : c ^ 2 ≠ 1 := by
    intro h
    have hval : ((c : ZMod p)) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
    rw [sq_eq_one_iff] at hval
    rcases hval with hv | hv
    · exact hc1 (Units.val_injective (by simp [hv]))
    · exact hcn1 (Units.val_injective (by simp [hv]))
  have hval2 : ((c ^ 2 : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hcsq_sq, Units.val_one]
  rw [sq_eq_one_iff] at hval2
  rcases hval2 with hv | hv
  · exact absurd (Units.val_injective (by simp [hv])) hcsq_ne
  · exact Units.val_injective (by simp [hv])

private theorem sg_Order4P_action_neg_one_ofAdd_two_id [NeZero p] (hc : ((-1 : (ZMod p)ˣ) ^ 4 = 1))
    (x : Multiplicative (ZMod p)) :
    (actionHom ((-1 : (ZMod p)ˣ)) hc) (Multiplicative.ofAdd (2 : ZMod 4)) x = x := by
  obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [actionHom_apply]
  have hval : (2 : ZMod 4).val = 2 := by decide
  rw [hval]
  simp

private theorem sg_Order4P_fourP_III_has_order_2p [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ g : fourP_III p, orderOf g = 2 * p := by
  let hc : ((-1 : (ZMod p)ˣ) ^ 4 = 1) := sg_Order4P_neg_one_pow_four_units p
  set a : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  set b : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
  refine ⟨⟨a, b⟩, ?_⟩
  set g : fourP_III p := ⟨a, b⟩
  have ha_p : a ^ p = 1 := by
    dsimp [a]
    have hcard : Fintype.card (Multiplicative (ZMod p)) = p := by simp
    simpa [hcard] using pow_card_eq_one (x := Multiplicative.ofAdd (1 : ZMod p))
  have hb_sq : b ^ 2 = 1 := by
    dsimp [b]
    have : (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1 := by
      exact Eq.symm (Multiplicative.ext rfl)
    simpa
  have hb_p : b ^ p = b := by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2dvd : 2 ∣ p := ⟨k, by omega⟩
      have h := hp.eq_one_or_self_of_dvd 2 h2dvd
      rcases h with (h | h)
      · omega
      · exfalso; exact hp2 h.symm
    · rw [hk, pow_succ, pow_mul, hb_sq, one_pow, one_mul]
  have h_act_b : (actionHom (-1 : (ZMod p)ˣ) hc b) = 1 := by
    ext x; exact sg_Order4P_action_neg_one_ofAdd_two_id p hc x
  have h_act_pow (n : ℕ) : (actionHom (-1 : (ZMod p)ˣ) hc) (b ^ n) = 1 := by
    rw [map_pow, h_act_b, one_pow]
  have hg_pow (n : ℕ) : g ^ n = ⟨a ^ n, b ^ n⟩ := by
    induction n with
    | zero => simp [g, a, b]
    | succ k ih =>
      rw [pow_succ, ih]
      apply SemidirectProduct.ext
      · change (a ^ k) * ((actionHom (-1 : (ZMod p)ˣ) hc) (b ^ k)) a = a ^ (k + 1)
        rw [h_act_pow k]
        simp [← pow_succ]
      · change (b ^ k) * b = b ^ (k + 1)
        rw [← pow_succ]
  have hg_pow_2p : g ^ (2 * p) = 1 := by
    rw [hg_pow (2 * p)]
    have ha_2p : a ^ (2 * p) = 1 := by
      rw [mul_comm 2 p, pow_mul, ha_p, one_pow]
    have hb_2p : b ^ (2 * p) = 1 := by
      rw [pow_mul, hb_sq, one_pow]
    rw [ha_2p, hb_2p]
    rfl
  have hg_sq_ne : g ^ 2 ≠ 1 := by
    rw [hg_pow 2, hb_sq]
    intro h
    have hleft : a ^ 2 = 1 := by
      simpa using congr_arg (fun x : fourP_III p => x.left) h
    have ha2_ne : a ^ 2 ≠ 1 := by
      intro ha2
      have hord_a : orderOf a = p := by
        have h : orderOf (Multiplicative.ofAdd (1 : ZMod p)) = p := by
          rw [orderOf_ofAdd_eq_addOrderOf]
          simp [ZMod.addOrderOf_one p]
        simp [a, h]
      have hord := orderOf_dvd_of_pow_eq_one ha2
      rw [hord_a] at hord
      have hle := Nat.le_of_dvd (by norm_num) hord
      have hpge : 2 ≤ p := hp.two_le
      omega
    exact ha2_ne hleft
  have hg_p_ne : g ^ p ≠ 1 := by
    rw [hg_pow p, ha_p, hb_p]
    intro h
    have hright : b = (1 : Multiplicative (ZMod 4)) := by
      simpa using congr_arg (fun x : fourP_III p => x.right) h
    dsimp [b] at hright
    have hne : (Multiplicative.ofAdd (2 : ZMod 4)) ≠ 1 := by
      intro hne'
      have hzero : (2 : ZMod 4) = 0 := by
        simpa using congr_arg Multiplicative.toAdd hne'
      have : (2 : ZMod 4) ≠ 0 := by decide
      exact this hzero
    exact hne hright
  have hdvd := orderOf_dvd_of_pow_eq_one hg_pow_2p
  have hne1 : orderOf g ≠ 1 := by
    intro h; rw [orderOf_eq_one_iff] at h
    exact hg_sq_ne (by rw [h, one_pow])
  have hne2 : orderOf g ≠ 2 := by
    intro h; exact hg_sq_ne (by rw [← h]; exact pow_orderOf_eq_one g)
  have hneP : orderOf g ≠ p := by
    intro h
    have := pow_orderOf_eq_one g
    rw [h] at this
    exact hg_p_ne this
  have hp2_prime : Nat.Prime 2 := by decide
  have hpdvd_or : p ∣ orderOf g := by
    by_contra hp_ndvd
    have hcop : Nat.Coprime (orderOf g) p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
    have h2dvd : orderOf g ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
    rcases hp2_prime.eq_one_or_self_of_dvd _ h2dvd with h | h
    · exact hne1 h
    · exact hne2 h
  obtain ⟨k, hk⟩ := hpdvd_or
  have hk_dvd : k ∣ 2 := by
    have h1 : p * k ∣ 2 * p := hk ▸ hdvd
    have h1' : p * k ∣ p * 2 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h1'
  rcases hp2_prime.eq_one_or_self_of_dvd _ hk_dvd with h | h
  · exfalso; exact hneP (by rw [hk, h, mul_one])
  · rw [hk, h, mul_comm p 2]

private theorem sg_Order4P_fourP_IV_no_order_2p [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (c : (ZMod p)ˣ) (hc : c ^ 4 = 1) (hc1 : c ≠ 1) (hcn1 : c ≠ -1) :
    ∀ g : fourP_IV p c hc, orderOf g ≠ 2 * p := by
  have hcsq : c ^ 2 = -1 := sg_Order4P_sq_eq_neg_one_of_pow_four (p := p) c hc hc1 hcn1
  intro g hord
  have h_right_dvd : orderOf g.right ∣ 2 * p := by
    rw [← hord]; exact orderOf_map_dvd SemidirectProduct.rightHom g
  have h_right_4 : g.right ^ (Fintype.card (Multiplicative (ZMod 4))) = 1 :=
    pow_card_eq_one
  have h_right_dvd4 : orderOf g.right ∣ 4 := by
    have hcard : Fintype.card (Multiplicative (ZMod 4)) = 4 := by simp
    simpa [hcard] using orderOf_dvd_of_pow_eq_one h_right_4
  have hp2_prime : Nat.Prime 2 := by decide
  have h_right_dvd2 : orderOf g.right ∣ 2 := by
    have hgcd : Nat.gcd (2 * p) 4 = 2 := by
      rw [show (4 : ℕ) = 2 * 2 from by ring, Nat.gcd_mul_left]
      rw [Nat.gcd_comm]
      have hcop : Nat.Coprime 2 p :=
        (hp2_prime.coprime_iff_not_dvd).mpr (by
          intro h
          rcases hp.eq_one_or_self_of_dvd 2 h with (h' | h')
          · omega
          · exact hp2 h'.symm)
      have hgcd_eq : Nat.gcd 2 p = 1 := hcop.gcd_eq_one
      rw [hgcd_eq]
    have htemp := Nat.dvd_gcd h_right_dvd h_right_dvd4
    rw [hgcd] at htemp
    exact htemp
  have h_right_sq : g.right ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp h_right_dvd2
  set r := Multiplicative.toAdd g.right with hr_def
  have hr_add : r + r = 0 := by
    have := congr_arg Multiplicative.toAdd h_right_sq
    rw [show g.right ^ 2 = g.right * g.right from pow_two g.right] at this
    rw [toAdd_mul, toAdd_one] at this
    simpa [r, hr_def] using this
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
    have : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    exact this r
  rcases hr_cases with (hr | hr | hr | hr)
  · -- r = 0: g.right = 1, g = inl(a), orderOf g | p
    have hgr : g.right = 1 := by
      rw [show g.right = Multiplicative.ofAdd r from (ofAdd_toAdd _).symm]
      rw [hr]
      simp
    have : orderOf g ∣ p := by
      have hinl : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hgr
      rw [hinl, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
      have hcard : Fintype.card (Multiplicative (ZMod p)) = p := by simp
      simpa [hcard] using orderOf_dvd_card (x := g.left)
    have hle := Nat.le_of_dvd hp.pos (hord ▸ this)
    have hlt : p < 2 * p := by
      have := hp.one_lt
      omega
    omega
  · -- r = 1: contradiction with hr_add
    rw [hr] at hr_add
    have : (2 : ZMod 4) ≠ 0 := by decide
    exact this hr_add
  · -- r = 2: g^2 = 1, orderOf g | 2
    have hgr : g.right = Multiplicative.ofAdd (2 : ZMod 4) := by
      rw [show g.right = Multiplicative.ofAdd r from (ofAdd_toAdd _).symm, hr]
    have hgsq : g * g = 1 := by
      apply SemidirectProduct.ext
      · change g.left * (actionHom c hc g.right) g.left = 1
        rw [hgr, show g.left = Multiplicative.ofAdd (Multiplicative.toAdd g.left) from
          (ofAdd_toAdd _).symm]
        rw [actionHom_apply c hc (2 : ZMod 4) (Multiplicative.toAdd g.left),
          show (2 : ZMod 4).val = 2 by decide, hcsq]
        simp
      · calc
          (g * g).right = g.right * g.right := rfl
          _ = g.right ^ 2 := by rw [← sq]
          _ = 1 := h_right_sq
    have hgsq' : g ^ 2 = 1 := by rw [sq, hgsq]
    have : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hgsq'
    have hle := Nat.le_of_dvd (by norm_num) (hord ▸ this)
    have hlt : 2 < 2 * p := by
      have := hp.one_lt
      omega
    omega
  · -- r = 3: contradiction with hr_add
    rw [hr] at hr_add
    have : (6 : ZMod 4) ≠ 0 := by decide
    exact this hr_add

theorem fourP_III_ne_IV (c : (ZMod p)ˣ) (hc : c ^ 4 = 1) (hcne : c ≠ -1) :
    ¬ Nonempty (fourP_III p ≃* fourP_IV p c hc) := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).pos.ne'⟩
  have hp := Fact.out (p := p.Prime)
  by_cases hc1 : c = 1
  · subst hc1
    have hp2 : p ≠ 2 := by
      intro h; subst h
      exact hcne (Subsingleton.elim _ _)
    exact fun ⟨f⟩ => fourP_III_not_comm p hp2
      (fun a b => by
        have := sg_Order4P_nonabRep_comm_of_trivial p hc (f a) (f b)
        exact f.injective (by rw [map_mul, this, map_mul]))
  · have hp2 : p ≠ 2 := by
      intro h; subst h
      exact hc1 (Subsingleton.elim c 1)
    exact not_mulEquiv_of_orderOf
      (sg_Order4P_fourP_III_has_order_2p p hp hp2)
      (sg_Order4P_fourP_IV_no_order_2p p hp hp2 c hc hc1 hcne)

theorem fourP_III_ne_V (hp2 : p ≠ 2) :
    ¬ Nonempty (fourP_III p ≃* fourP_V p) := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).pos.ne'⟩
  have hp1 : 2 < p := by
    have := (Fact.out (p := p.Prime)).two_le; omega
  exact not_mulEquiv_of_orderOf
    (sg_Order4P_nonabRep_has_order4 p (-1) (sg_Order4P_neg_one_pow_four_units p))
    (sg_Order4P_fourP_V_no_order4 p hp1 Fact.out)

theorem fourP_IV_ne_V (c : (ZMod p)ˣ) (hc : c ^ 4 = 1) (_ : c ≠ 1) (hp2 : p ≠ 2) :
    ¬ Nonempty (fourP_IV p c hc ≃* fourP_V p) := by
  haveI : NeZero p := ⟨(Fact.out (p := p.Prime)).pos.ne'⟩
  have hp := Fact.out (p := p.Prime)
  have hp1 : 2 < p := by have := hp.two_le; omega
  exact not_mulEquiv_of_orderOf
    (sg_Order4P_nonabRep_has_order4 p c hc)
    (sg_Order4P_fourP_V_no_order4 p hp1 hp)

/-! ### Exhaustiveness (4 classes, p ≡ 3 mod 4, p > 3) -/

/-- In `(ZMod p)ˣ` for p prime, `u² = 1` implies `u = 1` or `u = -1`. -/
private theorem sg_Order4P_units_sq_eq_one_of_prime {p : ℕ} [Fact p.Prime]
    (u : (ZMod p)ˣ) (hu : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  haveI : NeZero p := NeZero.of_pos (Fact.out (p := p.Prime)).pos
  have h1 : (u.val : ZMod p) ^ 2 = 1 := by
    have := congrArg (fun x => (x.val : ZMod p)) hu
    simpa [Units.val_pow_eq_pow_val] using this
  have h : ((u : ZMod p) - 1) * ((u : ZMod p) + 1) = 0 := by
    have h2 : (u : ZMod p) ^ 2 - 1 = 0 := sub_eq_zero.mpr h1
    linear_combination h2
  rcases mul_eq_zero.mp h with h1 | h2
  · left; ext; simpa using sub_eq_zero.mp h1
  · right; ext; simpa using add_eq_zero_iff_eq_neg.mp h2

private theorem sg_Order4P_not_dvd_p_sub_one_of_mod_four_three {p : ℕ} (hmod : p % 4 = 3) : ¬ 4 ∣ p - 1 := by
  omega

private theorem sg_Order4P_units_pow_four_eq_one_iff {p : ℕ} [Fact p.Prime] (hmod : p % 4 = 3) (u : (ZMod p)ˣ)
    (hu : u ^ 4 = 1) : u = 1 ∨ u = -1 := by
  have hp_prime := Fact.out (p := p.Prime)
  haveI : NeZero p := NeZero.of_pos hp_prime.pos
  have h_neg1_ne_one : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have h_eq_mod : (-1 : ZMod p) = (1 : ZMod p) := by
      simpa using congrArg Units.val h
    have h2 : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = (1 : ZMod p) - (-1 : ZMod p) := by ring
        _ = (1 : ZMod p) - (1 : ZMod p) := by rw [h_eq_mod]
        _ = 0 := by ring
    have hp_dvd_2 : p ∣ 2 := ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
    have h_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_dvd_2
    have := hp_prime.two_le
    omega
  by_cases hu1 : u = 1
  · exact Or.inl hu1
  · by_cases hun1 : u = -1
    · exact Or.inr hun1
    · have hsq : u ^ 2 = -1 := sg_Order4P_sq_eq_neg_one_of_pow_four (p := p) u hu hu1 hun1
      have h_dvd_4 : orderOf u ∣ 4 := by
        rw [orderOf_dvd_iff_pow_eq_one]; exact hu
      have h_ne_1 : orderOf u ≠ 1 := mt orderOf_eq_one_iff.mp hu1
      have h_ne_2 : orderOf u ≠ 2 := by
        intro h_eq2
        have h2 : u ^ 2 = 1 := by rw [← h_eq2]; exact pow_orderOf_eq_one u
        rw [hsq] at h2
        exact h_neg1_ne_one h2
      have hord : orderOf u = 4 := by
        have h_pos : 0 < orderOf u := orderOf_pos u
        have h_le : orderOf u ≤ 4 := Nat.le_of_dvd (by norm_num) h_dvd_4
        have h_cases : orderOf u = 1 ∨ orderOf u = 2 ∨ orderOf u = 3 ∨ orderOf u = 4 := by
          omega
        rcases h_cases with (h | h | h | h)
        · exact absurd h h_ne_1
        · exact absurd h h_ne_2
        · rw [h] at h_dvd_4; norm_num at h_dvd_4
        · exact h
      have h_dvd_card : orderOf u ∣ Fintype.card ((ZMod p)ˣ) := orderOf_dvd_card
      rw [hord] at h_dvd_card
      have h_card : Fintype.card ((ZMod p)ˣ) = p - 1 :=
        ZMod.card_units p
      rw [h_card] at h_dvd_card
      have h_not_4_dvd : ¬ 4 ∣ p - 1 := sg_Order4P_not_dvd_p_sub_one_of_mod_four_three hmod
      exact absurd h_dvd_card h_not_4_dvd

private theorem sg_Order4P_mulEquiv_eq_unitAutHom (σ : MulAut (Multiplicative (ZMod p))) :
    ∃ u : (ZMod p)ˣ, σ = unitAutHom u := by
  let u_val : ZMod p := (σ (Multiplicative.ofAdd (1 : ZMod p))).toAdd
  have hu_ne_zero : u_val ≠ 0 := by
    intro hz
    have h0 : σ (Multiplicative.ofAdd (0 : ZMod p)) = Multiplicative.ofAdd (0 : ZMod p) := by
      calc
        σ (Multiplicative.ofAdd (0 : ZMod p)) = σ 1 := by simp
        _ = 1 := map_one σ
        _ = Multiplicative.ofAdd (0 : ZMod p) := by simp
    have h1 : σ (Multiplicative.ofAdd (1 : ZMod p)) = Multiplicative.ofAdd (0 : ZMod p) := by
      calc
        σ (Multiplicative.ofAdd (1 : ZMod p)) = Multiplicative.ofAdd u_val := rfl
        _ = Multiplicative.ofAdd (0 : ZMod p) := by rw [hz]
    have h01 : Multiplicative.ofAdd (0 : ZMod p) ≠ Multiplicative.ofAdd (1 : ZMod p) := by
      intro h
      apply_fun Multiplicative.toAdd at h
      simp at h
    apply h01
    exact σ.injective (h0.trans h1.symm)
  have h_inv : u_val⁻¹ * u_val = 1 := by field_simp [hu_ne_zero]
  have h_mul : u_val * u_val⁻¹ = 1 := by field_simp [hu_ne_zero]
  let u : (ZMod p)ˣ := Units.mk u_val (u_val⁻¹) h_mul h_inv
  refine ⟨u, ?_⟩
  apply MulEquiv.ext
  intro x
  let n := Multiplicative.toAdd x
  have hx : Multiplicative.ofAdd n = x := by
    exact ofAdd_toAdd x
  rw [← hx]
  calc
    σ (Multiplicative.ofAdd n) = σ ((Multiplicative.ofAdd (1 : ZMod p)) ^ n.val) := by
      rw [show (Multiplicative.ofAdd n : Multiplicative (ZMod p)) =
          (Multiplicative.ofAdd (1 : ZMod p)) ^ n.val from by
        calc
          Multiplicative.ofAdd n = Multiplicative.ofAdd ((n.val : ZMod p)) := by
            rw [ZMod.natCast_zmod_val]
          _ = Multiplicative.ofAdd (n.val • (1 : ZMod p)) := by simp
          _ = (Multiplicative.ofAdd (1 : ZMod p)) ^ n.val := by
            rw [ofAdd_nsmul]
      ]
    _ = (σ (Multiplicative.ofAdd (1 : ZMod p))) ^ n.val := by rw [map_pow]
    _ = (Multiplicative.ofAdd u_val) ^ n.val := rfl
    _ = Multiplicative.ofAdd (n.val • u_val) := by
      rw [← ofAdd_nsmul]
    _ = Multiplicative.ofAdd (u_val * (n.val : ZMod p)) := by
      rw [nsmul_eq_mul, mul_comm]
    _ = Multiplicative.ofAdd (u_val * n) := by rw [ZMod.natCast_zmod_val]
    _ = unitAutHom u (Multiplicative.ofAdd n) := by
      rw [unitAutHom_apply]

private theorem sg_Order4P_action_trivial_of_abelian {N H : Type*} [Group N] [Group H]
    (φ : H →* MulAut N) (hcomm : ∀ a b : SemidirectProduct N H φ, a * b = b * a) :
    φ = 1 := by
  ext h n
  have h_comm := hcomm (SemidirectProduct.inr h) (SemidirectProduct.inl n)
  have h_left := congrArg (·.left) h_comm
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, mul_one, one_mul] at h_left
  simpa using h_left


/-- Core of the mod-3 classification: given a non-cyclic group of order `4p` with a
semidirect product decomposition, classifies the group as one of the four types.
Does NOT require `5 ≤ p`, only `p.Prime` and `p ≠ 2`. -/
theorem fourP_classification_mod3_aux {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p % 4 = 3) {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 4 * p) (hcyc : ¬ IsCyclic G)
    (N H : Subgroup G) (φ : H →* MulAut N)
    (hcardN : Nat.card N = p) (hcardH : Nat.card H = 4)
    (e : G ≃* SemidirectProduct N H φ) :
    Nonempty (G ≃* fourP_I p) ∨
    Nonempty (G ≃* fourP_II p) ∨
    Nonempty (G ≃* fourP_III p) ∨
    Nonempty (G ≃* fourP_V p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_two_le : 2 ≤ p := hp.two_le
  have hiN : Nonempty (N ≃* Multiplicative (ZMod p)) := prime_classification hp hcardN
  have hp_cop_2 : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      have := hp.eq_one_or_self_of_dvd 2 h
      this.elim (fun h1 => by omega) (fun h2 => hp2 h2.symm)
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hcardH_sq : Nat.card H = 2 ^ 2 := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, hcardH]
  rcases prime_sq_classification (p := 2) hcardH_sq with (hHcyc | hHk4)
  · -- H ≅ C₄
    obtain ⟨iH_cyc⟩ := hHcyc
    have iH : H ≃* Multiplicative (ZMod 4) := by simpa [CyclicRep] using iH_cyc
    obtain ⟨iN⟩ := hiN
    have hN_cyc : IsCyclic N := isCyclic_of_card_eq_prime hp hcardN
    have hh₀_ord : orderOf (iH.symm (Multiplicative.ofAdd (1 : ZMod 4))) = 4 := by
      rw [MulEquiv.orderOf_eq iH.symm, orderOf_ofAdd_eq_addOrderOf,
        ZMod.addOrderOf_one 4]
    have hn₀_ord : orderOf (iN.symm (Multiplicative.ofAdd (1 : ZMod p))) = p := by
      haveI : NeZero p := ⟨hp.ne_zero⟩
      rw [MulEquiv.orderOf_eq iN.symm, orderOf_ofAdd_eq_addOrderOf,
        ZMod.addOrderOf_one p]
    set h₀ := iH.symm (Multiplicative.ofAdd (1 : ZMod 4)) with hh₀_def
    set n₀ := iN.symm (Multiplicative.ofAdd (1 : ZMod p)) with hn₀_def
    by_cases hcomm : ∀ a b : G, a * b = b * a
    · -- Abelian C₄: φ trivial → G ≅ N×H ≅ Z/p×C₄ ≅ Z/(4p) → cyclic, contradiction with hcyc
      haveI : CommGroup G := { mul_comm := hcomm }
      have h_sd_comm : ∀ a b : SemidirectProduct N H φ, a * b = b * a := by
        intro a b
        have h_eq := hcomm (e.symm a) (e.symm b)
        apply_fun e at h_eq
        simpa [map_mul e, MulEquiv.apply_symm_apply] using h_eq
      have hφ : φ = 1 := sg_Order4P_action_trivial_of_abelian φ h_sd_comm
      subst hφ
      have hH_cyc : IsCyclic H :=
        iH.isCyclic.mpr inferInstance
      have h_cop : (Nat.card N).Coprime (Nat.card H) := by
        rw [hcardN, hcardH]
        have htemp := (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) p 2).mpr hp_cop_2.symm
        simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using htemp
      have h_prod_cyc : IsCyclic (N × H) :=
        (Group.isCyclic_prod_iff.2 ⟨hN_cyc, hH_cyc, h_cop⟩)
      have hG_cyc : IsCyclic G :=
        isCyclic_of_surjective ((e.trans SemidirectProduct.mulEquivProd).symm.toMonoidHom)
          (MulEquiv.surjective _)
      exact absurd hG_cyc hcyc
    · -- Non-abelian C₄ → Type III
      have hh₀4 : h₀ ^ 4 = 1 := by
        rw [← hh₀_ord]; exact pow_orderOf_eq_one h₀
      have hφh₀4 : (φ h₀) ^ 4 = 1 := by
        rw [← map_pow, hh₀4, map_one]
      -- Conjugate φ h₀ by iN to get an automorphism of Multiplicative (ZMod p)
      let ψ : MulAut (Multiplicative (ZMod p)) :=
        (iN.symm.trans (φ h₀)).trans iN
      let conj_iN : MulAut N →* MulAut (Multiplicative (ZMod p)) :=
        { toFun := fun σ => (iN.symm.trans σ).trans iN
          map_one' := by ext x; simp
          map_mul' := fun σ τ => by ext x; simp }
      have hψ_eq : ψ = conj_iN (φ h₀) := rfl
      have h_ord_ψ : orderOf ψ ∣ 4 := by
        rw [hψ_eq]
        apply orderOf_dvd_of_pow_eq_one
        rw [← map_pow, hφh₀4, map_one]
      obtain ⟨u, hu⟩ := sg_Order4P_mulEquiv_eq_unitAutHom (p := p) ψ
      have hu4 : u ^ 4 = 1 := by
        have hinj : Function.Injective (unitAutHom (p := p)) := by
          intro u v h
          have h1 : unitAutHom u (Multiplicative.ofAdd (1 : ZMod p)) =
                   unitAutHom v (Multiplicative.ofAdd (1 : ZMod p)) := by rw [h]
          simp only [unitAutHom_apply, mul_one, EmbeddingLike.apply_eq_iff_eq] at h1
          apply Units.ext
          exact congrArg Multiplicative.toAdd h1
        have h_ord_u : orderOf u ∣ 4 := by
          have h_eq : orderOf (unitAutHom u) = orderOf u :=
            orderOf_injective (unitAutHom (p := p)) hinj u
          rw [← h_eq, ← hu]
          exact h_ord_ψ
        apply (orderOf_dvd_iff_pow_eq_one (x := u) (n := 4)).mp
        exact h_ord_u
      have hu_cases := sg_Order4P_units_pow_four_eq_one_iff hmod u hu4
      rcases hu_cases with (hu1 | hun1)
      · -- u = 1, so ψ = 1, so φ h₀ = 1
        have hψ1 : ψ = 1 := by rw [hu, hu1, map_one]
        have hφh₀1 : φ h₀ = 1 := by
          apply MulEquiv.ext; intro n
          apply iN.injective
          have hψ1_eq : ∀ x, ψ x = x := by rw [hψ1]; simp
          have htemp := hψ1_eq (iN n)
          dsimp [ψ] at htemp
          simpa using htemp
        -- h₀ generates H since orderOf h₀ = 4 = card H
        have hgen : ∀ h : H, h ∈ Subgroup.zpowers h₀ := by
          have hcz : Nat.card (Subgroup.zpowers h₀ : Subgroup H) = Nat.card H := by
            rw [Nat.card_zpowers, hh₀_ord, hcardH]
          have hz_eq : Subgroup.zpowers h₀ = ⊤ :=
            Subgroup.eq_top_of_card_eq _ hcz
          intro h; rw [hz_eq]; trivial
        have hφ1 : φ = 1 := by
          ext h n
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen h)
          have hφh_eq_one : φ h = 1 := by
            calc
              φ h = φ (h₀ ^ k) := by rw [hk]
              _ = (φ h₀) ^ k := by rw [map_zpow]
              _ = 1 ^ k := by rw [hφh₀1]
              _ = 1 := by simp
          simp [hφh_eq_one]
        -- φ = 1 implies SemidirectProduct is direct product, which is abelian
        have h_sd_comm : ∀ a b : SemidirectProduct N H φ, a * b = b * a := by
          rw [hφ1]
          intro a b
          apply (SemidirectProduct.mulEquivProd).injective
          have hN_comm : ∀ n1 n2 : N, n1 * n2 = n2 * n1 := by
            intro n1 n2; apply iN.injective; simp [mul_comm]
          have hH_comm : ∀ h1 h2 : H, h1 * h2 = h2 * h1 := by
            intro h1 h2; apply iH.injective; simp [mul_comm]
          simp only [map_mul, SemidirectProduct.mulEquivProd_apply]
          simp [hN_comm a.left b.left, hH_comm a.right b.right]
        have hG_comm : ∀ a b : G, a * b = b * a := by
          intro a b
          have h_eq := h_sd_comm (e a) (e b)
          apply_fun e.symm at h_eq
          simpa using h_eq
        exact absurd hG_comm hcomm
      · -- u = -1, so ψ = unitAutHom (-1) acts as inversion
        -- Then φ h₀ n₀ = n₀⁻¹
        have hψ_eq : ψ = unitAutHom (-1) := by rw [hu, hun1]
        have hφh₀_inv : ∀ n : N, φ h₀ n = n⁻¹ := by
          intro n
          apply iN.injective
          calc
            iN (φ h₀ n) = ψ (iN n) := by dsimp [ψ]; simp
            _ = unitAutHom (-1) (iN n) := by rw [hψ_eq]
            _ = (iN n)⁻¹ := by
              let m := Multiplicative.toAdd (iN n)
              have hm : iN n = Multiplicative.ofAdd m :=
                (ofAdd_toAdd _).symm
              rw [hm]
              simp [unitAutHom_apply]
            _ = iN (n⁻¹) := by simp
        -- Now construct a, b in G and apply nonempty_mulEquiv_nonabRep
        set a := e.symm (SemidirectProduct.inl n₀) with ha_def
        set b := e.symm (SemidirectProduct.inr h₀) with hb_def
        have ha : orderOf a = p := by
          rw [ha_def, MulEquiv.orderOf_eq e.symm,
            orderOf_injective (SemidirectProduct.inl : N →* SemidirectProduct N H φ)
              SemidirectProduct.inl_injective n₀, hn₀_ord]
        have hb : orderOf b = 4 := by
          rw [hb_def, MulEquiv.orderOf_eq e.symm,
            orderOf_injective (SemidirectProduct.inr : H →* SemidirectProduct N H φ)
              SemidirectProduct.inr_injective h₀, hh₀_ord]
        have ha_pow_p : a ^ p = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
        have ha_inv_eq_pow_sub : a⁻¹ = a ^ (p - 1) := by
          apply (eq_inv_of_mul_eq_one_left ?_).symm
          calc
            a ^ (p - 1) * a = a ^ ((p - 1) + 1) := by rw [pow_succ]
            _ = a ^ p := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
            _ = 1 := ha_pow_p
        have h_val_neg_one : ((-1 : (ZMod p)ˣ).val : ZMod p).val = p - 1 := by
          have hp_eq : ((p - 1 : ℕ).succ : ℕ) = p := by omega
          have htemp : ((-1 : (ZMod p)ˣ).val : ZMod p) = (-1 : ZMod p) := by simp
          rw [htemp]
          have h := ZMod.val_neg_one (p - 1)
          rw [hp_eq] at h
          simpa using h
        have hconj : b * a * b⁻¹ = a ^ (((-1 : (ZMod p)ˣ).val : ZMod p).val) := by
          calc
            b * a * b⁻¹ = e.symm (SemidirectProduct.inr h₀ * SemidirectProduct.inl n₀ *
              (SemidirectProduct.inr h₀)⁻¹) := by simp [ha_def, hb_def]
            _ = e.symm (SemidirectProduct.inl (φ h₀ n₀)) := by
              simp [SemidirectProduct.inl_aut]
            _ = e.symm (SemidirectProduct.inl (n₀⁻¹)) := by rw [hφh₀_inv n₀]
            _ = e.symm ((SemidirectProduct.inl n₀)⁻¹) := by simp
            _ = a⁻¹ := by simp [ha_def]
            _ = a ^ (p - 1) := by rw [ha_inv_eq_pow_sub]
            _ = a ^ (((-1 : (ZMod p)ˣ).val : ZMod p).val) := by rw [h_val_neg_one]
        have hcop : Nat.Coprime p 4 := by
          have htemp := (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) p 2).mpr hp_cop_2.symm
          simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using htemp
        have hcardG : Nat.card G = p * 4 := by
          rw [hG]; ring
        haveI : NeZero p := ⟨hp.ne_zero⟩
        haveI : NeZero 4 := ⟨by norm_num⟩
        have h_nonab : Nonempty (G ≃* NonabRep (-1 : (ZMod p)ˣ) (sg_Order4P_neg_one_pow_four_units p)) :=
          nonempty_mulEquiv_nonabRep a b ha hb (-1 : (ZMod p)ˣ) (sg_Order4P_neg_one_pow_four_units p)
            hconj hcop hcardG
        right; right; left
        simpa [fourP_III] using h_nonab
  · -- H ≅ K₄
    by_cases hcomm : ∀ a b : G, a * b = b * a
    · -- Abelian K₄ → Type II: G ≅ Z/2 × Z/(2p) = fourP_II p
      haveI : CommGroup G := { mul_comm := hcomm }
      have h_sd_comm : ∀ a b : SemidirectProduct N H φ, a * b = b * a := by
        intro a b
        have h_eq := hcomm (e.symm a) (e.symm b)
        apply_fun e at h_eq
        simpa [map_mul e, MulEquiv.apply_symm_apply] using h_eq
      have hφ : φ = 1 := sg_Order4P_action_trivial_of_abelian φ h_sd_comm
      subst hφ
      -- G ≃* N × H via SemidirectProduct.mulEquivProd
      have hG_NH : Nonempty (G ≃* (N × H)) :=
        ⟨e.trans SemidirectProduct.mulEquivProd⟩
      obtain ⟨eG_NH⟩ := hG_NH
      -- N ≅ Z/p, H ≅ Z/2 × Z/2
      obtain ⟨iN⟩ := hiN
      obtain ⟨iH⟩ := hHk4
      let iH' : H ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
        simpa [ElemAbelianRep, CyclicRep] using iH
      right; left
      let A := Multiplicative (ZMod p)
      let B := Multiplicative (ZMod 2)
      let C := Multiplicative (ZMod 2)
      let D := Multiplicative (ZMod (2 * p))
      have h_crt : C × A ≃* D := crtProd 2 p hp_cop_2
      have h_prod_iso : (N × H) ≃* (B × D) :=
        let e1 := MulEquiv.prodCongr iN iH'
        let e2 := (MulEquiv.prodAssoc (M := A) (N := B) (P := C)).symm
        let e3 := MulEquiv.prodCongr (MulEquiv.prodComm (M := A) (N := B))
          (MulEquiv.refl (M := C))
        let e4 := MulEquiv.prodAssoc (M := B) (N := A) (P := C)
        let e5 := MulEquiv.prodCongr (MulEquiv.refl (M := B))
          (MulEquiv.prodComm (M := A) (N := C))
        let e6 := MulEquiv.prodCongr (MulEquiv.refl (M := B)) h_crt
        (e1.trans e2).trans e3 |>.trans e4 |>.trans e5 |>.trans e6
      refine ⟨eG_NH.trans h_prod_iso⟩
    · -- Non-abelian K₄ → Type V: G ≅ ℤ/2 × D_{2p}
      -- Each generator of K₄ acts on N ≅ ℤ/p by ±1.
      -- Since G non-abelian, at least one acts by -1.
      -- If both act by -1, replace one generator to get one trivial / one inversion.
      -- Result: G ≅ ℤ/2 × D_{2p}.
      obtain ⟨iN⟩ := hiN
      obtain ⟨iH⟩ := hHk4
      let iH' : H ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
        simpa [ElemAbelianRep, CyclicRep] using iH
      -- generators of H
      set u₁ := iH'.symm (Multiplicative.ofAdd 1, 1) with hu₁_def
      set u₂ := iH'.symm (1, Multiplicative.ofAdd 1) with hu₂_def
      have hzmod2_add : (1 : ZMod 2) + 1 = 0 := by
        have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
        calc (1 : ZMod 2) + 1 = 2 := by ring
          _ = 0 := h2
      have hu₁_sq : u₁ ^ 2 = 1 := by
        have h : iH' u₁ = (Multiplicative.ofAdd 1, (1 : Multiplicative (ZMod 2))) :=
          MulEquiv.apply_symm_apply iH' _
        apply iH'.injective; simp only [map_pow, map_one, h]
        ext <;> simp [sq, hzmod2_add]
      have hu₂_sq : u₂ ^ 2 = 1 := by
        have h : iH' u₂ = ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd 1) :=
          MulEquiv.apply_symm_apply iH' _
        apply iH'.injective; simp only [map_pow, map_one, h]
        ext <;> simp [sq, hzmod2_add]
      -- φ(u₁)² = 1 and φ(u₂)² = 1 in Aut(N)
      have hφu₁_sq : (φ u₁) ^ 2 = 1 := by rw [← map_pow, hu₁_sq, map_one]
      have hφu₂_sq : (φ u₂) ^ 2 = 1 := by rw [← map_pow, hu₂_sq, map_one]
      -- Conjugate to automorphisms of Multiplicative (ZMod p)
      let ψ₁ := (iN.symm.trans (φ u₁)).trans iN
      let ψ₂ := (iN.symm.trans (φ u₂)).trans iN
      have hψ₁_sq : ψ₁ ^ 2 = 1 := by
        have key : ∀ n : N, ψ₁ (ψ₁ (iN n)) = iN n := by
          intro n; dsimp only [ψ₁, MulEquiv.trans_apply]
          simp only [MulEquiv.symm_apply_apply]
          congr 1
          rw [← MulAut.mul_apply, ← sq, hφu₁_sq, MulAut.one_apply]
        ext x
        obtain ⟨n, rfl⟩ := iN.surjective x
        simp only [MulAut.one_apply, pow_succ, pow_zero, MulAut.mul_apply, key]
      have hψ₂_sq : ψ₂ ^ 2 = 1 := by
        have key : ∀ n : N, ψ₂ (ψ₂ (iN n)) = iN n := by
          intro n; dsimp only [ψ₂, MulEquiv.trans_apply]
          simp only [MulEquiv.symm_apply_apply]
          congr 1
          rw [← MulAut.mul_apply, ← sq, hφu₂_sq, MulAut.one_apply]
        ext x
        obtain ⟨n, rfl⟩ := iN.surjective x
        simp only [MulAut.one_apply, pow_succ, pow_zero, MulAut.mul_apply, key]
      -- Each ψᵢ = unitAutHom(uᵢ) for some unit uᵢ with uᵢ² = 1
      obtain ⟨v₁, hv₁⟩ := sg_Order4P_mulEquiv_eq_unitAutHom (p := p) ψ₁
      obtain ⟨v₂, hv₂⟩ := sg_Order4P_mulEquiv_eq_unitAutHom (p := p) ψ₂
      have hv₁_sq : v₁ ^ 2 = 1 := by
        have hinj : Function.Injective (unitAutHom (p := p)) := by
          intro u v h
          have h1 : unitAutHom u (Multiplicative.ofAdd (1 : ZMod p)) =
                   unitAutHom v (Multiplicative.ofAdd (1 : ZMod p)) := by rw [h]
          simp only [unitAutHom_apply, mul_one, EmbeddingLike.apply_eq_iff_eq] at h1
          exact Units.ext (congrArg Multiplicative.toAdd h1)
        have := hinj (by rw [map_pow, ← hv₁, hψ₁_sq, map_one] :
          unitAutHom (v₁ ^ 2) = unitAutHom 1)
        exact this
      have hv₂_sq : v₂ ^ 2 = 1 := by
        have hinj : Function.Injective (unitAutHom (p := p)) := by
          intro u v h
          have h1 : unitAutHom u (Multiplicative.ofAdd (1 : ZMod p)) =
                   unitAutHom v (Multiplicative.ofAdd (1 : ZMod p)) := by rw [h]
          simp only [unitAutHom_apply, mul_one, EmbeddingLike.apply_eq_iff_eq] at h1
          exact Units.ext (congrArg Multiplicative.toAdd h1)
        have := hinj (by rw [map_pow, ← hv₂, hψ₂_sq, map_one] :
          unitAutHom (v₂ ^ 2) = unitAutHom 1)
        exact this
      -- v₁, v₂ ∈ {1, -1} since x² = 1 in (ZMod p)ˣ iff x = ±1
      have hv₁_cases : v₁ = 1 ∨ v₁ = -1 :=
        sg_Order4P_units_sq_eq_one_of_prime v₁ hv₁_sq
      have hv₂_cases : v₂ = 1 ∨ v₂ = -1 :=
        sg_Order4P_units_sq_eq_one_of_prime v₂ hv₂_sq
      -- φ(u) acts by inversion when the corresponding unit is -1
      have unitAutHom_neg1_inv : ∀ x : Multiplicative (ZMod p),
          unitAutHom (-1 : (ZMod p)ˣ) x = x⁻¹ := by
        intro x
        let m := Multiplicative.toAdd x
        have hm : x = Multiplicative.ofAdd m := (ofAdd_toAdd _).symm
        rw [hm]; simp [unitAutHom_apply]
      have hφ_inv_of_neg1 : ∀ (u : H) (v : (ZMod p)ˣ),
          (iN.symm.trans (φ u)).trans iN = unitAutHom v → v = -1 →
          ∀ n : N, φ u n = n⁻¹ := by
        intro u v hψ hv n
        apply iN.injective
        have h := MulEquiv.ext_iff.mp hψ (iN n)
        simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
        rw [h, hv, unitAutHom_neg1_inv]; simp
      have hφ_triv_of_1 : ∀ (u : H) (v : (ZMod p)ˣ),
          (iN.symm.trans (φ u)).trans iN = unitAutHom v → v = 1 →
          φ u = 1 := by
        intro u v hψ hv
        apply MulEquiv.ext; intro n
        have h := MulEquiv.ext_iff.mp hψ (iN n)
        simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
        have h2 : iN ((φ u) n) = iN n := by
          rw [h, hv]; simp
        exact iN.injective h2
      -- Since G is non-abelian, φ ≠ 1. So at least one of v₁, v₂ is -1.
      -- Find h_inv (inverts N) and h_triv (acts trivially).
      -- If both invert: u₁u₂ acts trivially, so use h_inv = u₁, h_triv = u₁ * u₂.
      -- Product u₁ * u₂ in H maps to (ofAdd 1, ofAdd 1) in K₄.
      have hu₁u₂ : iH' (u₁ * u₂) = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
        simp [hu₁_def, hu₂_def, map_mul, MulEquiv.apply_symm_apply]
      have hu₁_comm_u₂ : Commute u₁ u₂ := by
        change u₁ * u₂ = u₂ * u₁
        apply iH'.injective; simp [map_mul, mul_comm]
      have hu₁u₂_sq : (u₁ * u₂) ^ 2 = 1 := by
        rw [hu₁_comm_u₂.mul_pow, hu₁_sq, hu₂_sq, one_mul]
      have hφu₁u₂ : φ (u₁ * u₂) = φ u₁ * φ u₂ := map_mul φ u₁ u₂
      -- Obtain h_inv (inverts) and h_triv (trivial), both order 2, h_triv ≠ 1
      obtain ⟨h_inv, h_triv, hφ_inv, hφ_triv, h_inv_sq, h_triv_sq, h_triv_ne_1⟩ :
          ∃ (h_inv h_triv : H),
            (∀ n : N, φ h_inv n = n⁻¹) ∧ (φ h_triv = 1) ∧
            h_inv ^ 2 = 1 ∧ h_triv ^ 2 = 1 ∧ h_triv ≠ 1 := by
        rcases hv₁_cases with hv₁1 | hv₁neg1 <;> rcases hv₂_cases with hv₂1 | hv₂neg1
        · -- v₁ = 1, v₂ = 1: both trivial → φ = 1 → G abelian, contradiction
          exfalso; apply hcomm
          have hφu₁_1 := hφ_triv_of_1 u₁ v₁ hv₁ hv₁1
          have hφu₂_1 := hφ_triv_of_1 u₂ v₂ hv₂ hv₂1
          -- φ u = 1 for all u since u₁, u₂ generate H
          have hφ_all : ∀ h : H, φ h = 1 := by
            intro h
            have hu₁_im : iH' u₁ = (Multiplicative.ofAdd 1, 1) :=
              MulEquiv.apply_symm_apply iH' _
            have hu₂_im : iH' u₂ = (1, Multiplicative.ofAdd 1) :=
              MulEquiv.apply_symm_apply iH' _
            have hh_decomp : h = u₁ ^ (Multiplicative.toAdd (iH' h).1).val *
                u₂ ^ (Multiplicative.toAdd (iH' h).2).val := by
              apply iH'.injective
              rw [map_mul, map_pow, map_pow, hu₁_im, hu₂_im]
              ext
              · simp
              · simp
            rw [hh_decomp, map_mul, map_pow, map_pow, hφu₁_1, hφu₂_1]; simp
          have hφ1 : φ = 1 := by
            ext h n; have := hφ_all h; simp [this]
          -- φ = 1 → semidirect product is abelian → G is abelian
          have h_sd_comm : ∀ a b : SemidirectProduct N H φ, a * b = b * a := by
            intro a b
            have hl : a.left * b.left = b.left * a.left := by
              apply iN.injective; simp [mul_comm]
            have hr : a.right * b.right = b.right * a.right := by
              apply iH'.injective; simp [mul_comm]
            apply SemidirectProduct.ext
            · simp [SemidirectProduct.mul_left, hφ_all, hl]
            · simp [SemidirectProduct.mul_right, hr]
          intro x y
          have := h_sd_comm (e x) (e y)
          apply_fun e.symm at this; simpa using this
        · -- v₁ = 1, v₂ = -1
          have hu₁_ne_1 : u₁ ≠ 1 := by
            intro h; have := congrArg iH' h; simp [hu₁_def] at this
          exact ⟨u₂, u₁, hφ_inv_of_neg1 u₂ v₂ hv₂ hv₂neg1,
            hφ_triv_of_1 u₁ v₁ hv₁ hv₁1, hu₂_sq, hu₁_sq, hu₁_ne_1⟩
        · -- v₁ = -1, v₂ = 1
          have hu₂_ne_1 : u₂ ≠ 1 := by
            intro h; have := congrArg iH' h; simp [hu₂_def] at this
          exact ⟨u₁, u₂, hφ_inv_of_neg1 u₁ v₁ hv₁ hv₁neg1,
            hφ_triv_of_1 u₂ v₂ hv₂ hv₂1, hu₁_sq, hu₂_sq, hu₂_ne_1⟩
        · -- v₁ = -1, v₂ = -1: u₁u₂ acts trivially
          have hφu₁u₂_triv : φ (u₁ * u₂) = 1 := by
            apply MulEquiv.ext; intro n
            rw [hφu₁u₂, MulAut.mul_apply,
              hφ_inv_of_neg1 u₂ v₂ hv₂ hv₂neg1 n,
              hφ_inv_of_neg1 u₁ v₁ hv₁ hv₁neg1 n⁻¹]
            simp
          have hu₁u₂_ne_1 : u₁ * u₂ ≠ 1 := by
            intro h; have := congrArg iH' h; simp [map_mul, hu₁_def, hu₂_def] at this
          exact ⟨u₁, u₁ * u₂, hφ_inv_of_neg1 u₁ v₁ hv₁ hv₁neg1,
            hφu₁u₂_triv, hu₁_sq, hu₁u₂_sq, hu₁u₂_ne_1⟩
      -- Now we have h_inv (inverts N) and h_triv (acts trivially), both order 2.
      -- Build elements in G.
      haveI : NeZero p := ⟨hp.ne_zero⟩
      set n₀ := iN.symm (Multiplicative.ofAdd (1 : ZMod p)) with hn₀_def
      have hn₀_ord : orderOf n₀ = p := by
        rw [MulEquiv.orderOf_eq iN.symm, orderOf_ofAdd_eq_addOrderOf,
          ZMod.addOrderOf_one p]
      set a := e.symm (SemidirectProduct.inl n₀) with ha_def
      set b := e.symm (SemidirectProduct.inr h_inv) with hb_def
      set z := e.symm (SemidirectProduct.inr h_triv) with hz_def
      -- orderOf a = p
      have ha_ord : orderOf a = p := by
        rw [ha_def, MulEquiv.orderOf_eq e.symm,
          orderOf_injective SemidirectProduct.inl
            SemidirectProduct.inl_injective n₀, hn₀_ord]
      -- b² = 1
      have hb_sq : b ^ 2 = 1 := by
        apply e.injective; simp only [hb_def, map_pow, map_one, MulEquiv.apply_symm_apply]
        rw [← map_pow]; simp [h_inv_sq]
      -- b ≠ 1 (since φ h_inv ≠ 1, the action is non-trivial)
      have hb_ne_1 : b ≠ 1 := by
        intro hb1
        -- φ h_inv is inversion but if b = 1, then h_inv = 1, so φ h_inv = 1
        have hinv1 : h_inv = 1 := by
          have hb1' := congrArg e hb1
          simp only [hb_def, MulEquiv.apply_symm_apply, map_one] at hb1'
          exact SemidirectProduct.inr_injective hb1'
        have hφ_hinv_1 : φ h_inv = 1 := by rw [hinv1, map_one]
        have h_n₀_sq : n₀ ^ 2 = 1 := by
          have h1 : n₀ = n₀⁻¹ := by
            have := hφ_inv n₀; rw [hφ_hinv_1] at this; simpa using this
          rw [sq]; conv_lhs => lhs; rw [h1]
          exact inv_mul_cancel n₀
        have h_ord_dvd : orderOf n₀ ∣ 2 := orderOf_dvd_of_pow_eq_one h_n₀_sq
        rw [hn₀_ord] at h_ord_dvd
        exact absurd (Nat.le_of_dvd (by norm_num) h_ord_dvd) (by omega)
      -- b * a * b⁻¹ = a⁻¹ (the dihedral relation)
      have hba_inv : b * a * b⁻¹ = a⁻¹ := by
        apply e.injective
        have heb : e b = SemidirectProduct.inr h_inv := by
          simp only [hb_def, MulEquiv.apply_symm_apply]
        have hea : e a = SemidirectProduct.inl n₀ := by
          simp only [ha_def, MulEquiv.apply_symm_apply]
        have lhs_eq : e (b * a * b⁻¹) = SemidirectProduct.inl (φ h_inv n₀) := by
          rw [map_mul, map_mul, map_inv, heb, hea]
          simp [SemidirectProduct.inl_aut]
        have rhs_eq : e (a⁻¹) = SemidirectProduct.inl (n₀⁻¹) := by
          rw [map_inv, hea, map_inv]
        rw [lhs_eq, rhs_eq, hφ_inv n₀]
      -- z² = 1
      have hz_sq : z ^ 2 = 1 := by
        apply e.injective; simp only [hz_def, map_pow, map_one, MulEquiv.apply_symm_apply]
        rw [← map_pow]; simp [h_triv_sq]
      -- z commutes with a
      have hza : z * a = a * z := by
        apply e.injective
        rw [map_mul, map_mul]
        simp only [ha_def, hz_def, MulEquiv.apply_symm_apply]
        apply SemidirectProduct.ext
        · simp [SemidirectProduct.mul_left, hφ_triv]
        · simp [SemidirectProduct.mul_right]
      -- z commutes with b (both come from H, which is abelian)
      have hzb : z * b = b * z := by
        apply e.injective
        rw [map_mul, map_mul]
        simp only [hb_def, hz_def, MulEquiv.apply_symm_apply]
        rw [← map_mul, ← map_mul]
        congr 1
        apply iH'.injective; simp [map_mul, mul_comm]
      -- Now build the isomorphism G ≃* Multiplicative (ZMod 2) × DihedralGroup p
      -- Use nonempty_mulEquiv_dihedral to get ⟨a, b⟩ → D_{2p} on a subgroup,
      -- then extend with z.
      -- Build the map fourP_V p → G
      have ha_pow_p : a ^ p = 1 := by rw [← ha_ord]; exact pow_orderOf_eq_one a
      have hodd : Odd p := hp.odd_of_ne_two (by omega)
      -- The map DihedralGroup p → G sending r i ↦ a^i.val, sr i ↦ b * a^i.val
      -- is a MonoidHom (reuse infrastructure from PrimePairDihedral)
      -- Combined map: (j, d) ↦ z^j.val * f_dih(d)
      -- where f_dih : DihedralGroup p → G is the dihedral embedding
      -- First build f_dih using the same approach as nonempty_mulEquiv_dihedral
      have hab : a * b = b * a⁻¹ := by
        have h2 : b * a = a⁻¹ * b := by rw [← hba_inv]; group
        calc a * b = a * b * a * a⁻¹ := by group
          _ = a * (a⁻¹ * b) * a⁻¹ := by rw [← h2]; group
          _ = b * a⁻¹ := by group
      have hak : ∀ k : ℕ, a ^ k * b = b * (a⁻¹) ^ k := by
        intro k; induction k with
        | zero => simp
        | succ n ih => rw [pow_succ, mul_assoc, hab, ← mul_assoc, ih, mul_assoc, ← pow_succ]
      have hbb : b * b = 1 := by rw [← pow_two]; exact hb_sq
      have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbb
      have hcom : ∀ m n : ℕ, (a ^ m)⁻¹ * a ^ n = a ^ n * (a ^ m)⁻¹ :=
        fun m n => ((((Commute.refl a).pow_pow n m).inv_right).eq).symm
      have hc_add : ∀ i j : ZMod p, a ^ (i + j).val = a ^ i.val * a ^ j.val := by
        intro i j; rw [← pow_add]; apply pow_eq_pow_iff_modEq.mpr
        rw [ha_ord, ZMod.val_add]; exact Nat.mod_modEq _ _
      have hc_sub : ∀ i j : ZMod p, a ^ (j - i).val = a ^ j.val * (a ^ i.val)⁻¹ := by
        intro i j; have h := hc_add (j - i) i
        rw [sub_add_cancel] at h; exact eq_mul_inv_iff_mul_eq.mpr h.symm
      have hrsr : ∀ m n : ℕ, a ^ m * (b * a ^ n) = b * (a ^ n * (a ^ m)⁻¹) := by
        intro m n; rw [← mul_assoc, hak, mul_assoc, inv_pow, hcom]
      have hsrsr : ∀ m n : ℕ, b * a ^ m * (b * a ^ n) = a ^ n * (a ^ m)⁻¹ := by
        intro m n; rw [mul_assoc, hrsr, ← mul_assoc, ← pow_two, hb_sq, one_mul]
      let f_dih_fn : DihedralGroup p → G := fun x => match x with
        | .r i => a ^ i.val
        | .sr i => b * a ^ i.val
      have hf_dih_mul : ∀ x y, f_dih_fn (x * y) = f_dih_fn x * f_dih_fn y := by
        rintro (i | i) (j | j)
        · exact hc_add i j
        · change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
          rw [hc_sub, hrsr]
        · change b * a ^ (i + j).val = b * a ^ i.val * a ^ j.val
          rw [hc_add, mul_assoc]
        · change a ^ (j - i).val = b * a ^ i.val * (b * a ^ j.val)
          rw [hc_sub, hsrsr]
      let f_dih : DihedralGroup p →* G := MonoidHom.mk' f_dih_fn hf_dih_mul
      -- z commutes with everything in range of f_dih
      have hza_pow : ∀ k : ℕ, z * a ^ k = a ^ k * z := by
        intro k; induction k with
        | zero => simp
        | succ n ih =>
          calc z * a ^ (n + 1) = z * (a ^ n * a) := by rw [pow_succ]
            _ = (z * a ^ n) * a := by rw [mul_assoc]
            _ = (a ^ n * z) * a := by rw [ih]
            _ = a ^ n * (z * a) := by rw [mul_assoc]
            _ = a ^ n * (a * z) := by rw [hza]
            _ = a ^ (n + 1) * z := by rw [← mul_assoc, ← pow_succ]
      have hz_comm_dih : ∀ d : DihedralGroup p, z * f_dih d = f_dih d * z := by
        rintro (i | i)
        · exact hza_pow i.val
        · change z * (b * a ^ i.val) = (b * a ^ i.val) * z
          calc z * (b * a ^ i.val) = (z * b) * a ^ i.val := by rw [mul_assoc]
            _ = (b * z) * a ^ i.val := by rw [hzb]
            _ = b * (z * a ^ i.val) := by rw [mul_assoc]
            _ = b * (a ^ i.val * z) := by rw [hza_pow]
            _ = (b * a ^ i.val) * z := by rw [mul_assoc]
      -- Build the combined map fourP_V p → G: (j, d) ↦ z^j.val * f_dih(d)
      let f_fn : fourP_V p → G := fun ⟨j, d⟩ => z ^ (Multiplicative.toAdd j).val * f_dih d
      have hz_comm_f_dih : ∀ (k : ℕ) (d : DihedralGroup p),
          z ^ k * f_dih d = f_dih d * z ^ k := by
        intro k d; induction k with
        | zero => simp
        | succ n ih =>
          calc z ^ (n + 1) * f_dih d = z ^ n * z * f_dih d := by rw [pow_succ]
            _ = z ^ n * (z * f_dih d) := by rw [mul_assoc]
            _ = z ^ n * (f_dih d * z) := by rw [hz_comm_dih]
            _ = z ^ n * f_dih d * z := by rw [mul_assoc]
            _ = f_dih d * z ^ n * z := by rw [ih]
            _ = f_dih d * (z ^ n * z) := by rw [mul_assoc]
            _ = f_dih d * z ^ (n + 1) := by rw [← pow_succ]
      have hf_mul : ∀ x y, f_fn (x * y) = f_fn x * f_fn y := by
        intro ⟨j₁, d₁⟩ ⟨j₂, d₂⟩
        change z ^ (Multiplicative.toAdd (j₁ * j₂)).val * f_dih (d₁ * d₂) =
          (z ^ (Multiplicative.toAdd j₁).val * f_dih d₁) *
          (z ^ (Multiplicative.toAdd j₂).val * f_dih d₂)
        rw [f_dih.map_mul d₁ d₂]
        have hz_pow_eq : z ^ (Multiplicative.toAdd (j₁ * j₂)).val =
            z ^ ((Multiplicative.toAdd j₁).val + (Multiplicative.toAdd j₂).val) := by
          apply pow_eq_pow_iff_modEq.mpr
          have hz_ord : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz_sq
          apply Nat.ModEq.of_dvd hz_ord
          rw [toAdd_mul, ZMod.val_add]; exact Nat.mod_modEq _ _
        rw [hz_pow_eq, pow_add]
        calc z ^ (Multiplicative.toAdd j₁).val * z ^ (Multiplicative.toAdd j₂).val *
            (f_dih d₁ * f_dih d₂)
          = z ^ (Multiplicative.toAdd j₁).val *
            (z ^ (Multiplicative.toAdd j₂).val * (f_dih d₁ * f_dih d₂)) := by
              rw [mul_assoc]
          _ = z ^ (Multiplicative.toAdd j₁).val *
            (z ^ (Multiplicative.toAdd j₂).val * f_dih d₁ * f_dih d₂) := by
              rw [mul_assoc]
          _ = z ^ (Multiplicative.toAdd j₁).val *
            (f_dih d₁ * z ^ (Multiplicative.toAdd j₂).val * f_dih d₂) := by
              rw [hz_comm_f_dih _ d₁]
          _ = z ^ (Multiplicative.toAdd j₁).val *
            (f_dih d₁ * (z ^ (Multiplicative.toAdd j₂).val * f_dih d₂)) := by
              rw [mul_assoc]
          _ = (z ^ (Multiplicative.toAdd j₁).val * f_dih d₁) *
            (z ^ (Multiplicative.toAdd j₂).val * f_dih d₂) := by
              rw [← mul_assoc]
      let f : fourP_V p →* G := MonoidHom.mk' f_fn hf_mul
      haveI : Fintype G := Fintype.ofFinite G
      -- Key semidirect product facts (computed once, avoiding simp timeouts)
      have ez_eq : e z = SemidirectProduct.inr h_triv := by
        simp only [hz_def, MulEquiv.apply_symm_apply]
      have ea_eq : e a = SemidirectProduct.inl n₀ := by
        simp only [ha_def, MulEquiv.apply_symm_apply]
      have eb_eq : e b = SemidirectProduct.inr h_inv := by
        simp only [hb_def, MulEquiv.apply_symm_apply]
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_one]
        intro ⟨j, d⟩ hx
        change z ^ (Multiplicative.toAdd j).val * f_dih d = 1 at hx
        have hx' : e (z ^ (Multiplicative.toAdd j).val * f_dih d) = 1 := by
          rw [hx, map_one]
        rw [map_mul] at hx'
        -- Extract the right component
        have hright := congrArg SemidirectProduct.right hx'
        rw [SemidirectProduct.one_right] at hright
        -- e(z^k).right = h_triv^k
        have hezr : (e (z ^ (Multiplicative.toAdd j).val)).right =
            h_triv ^ (Multiplicative.toAdd j).val := by
          rw [map_pow, ez_eq, ← map_pow, SemidirectProduct.right_inr]
        rw [SemidirectProduct.mul_right] at hright
        rw [hezr] at hright
        rcases d with (i | i)
        · -- d = r i: e(a^i.val).right = 1
          have hefr : (e (f_dih (DihedralGroup.r i))).right = 1 := by
            change (e (a ^ i.val)).right = 1
            rw [map_pow, ea_eq, ← map_pow, SemidirectProduct.right_inl]
          rw [hefr, mul_one] at hright
          have hjv : (Multiplicative.toAdd j).val = 0 := by
            by_contra hjv_ne
            have hjv_lt : (Multiplicative.toAdd j).val < 2 := ZMod.val_lt _
            have hjv1 : (Multiplicative.toAdd j).val = 1 := by omega
            rw [hjv1, pow_one] at hright
            exact h_triv_ne_1 hright
          rw [hjv] at hx; simp only [pow_zero, one_mul] at hx
          change a ^ i.val = 1 at hx
          have hi0 : i = 0 := by
            rw [← ZMod.val_eq_zero]
            have h_dvd : orderOf a ∣ i.val := orderOf_dvd_of_pow_eq_one hx
            rw [ha_ord] at h_dvd
            exact Nat.eq_zero_of_dvd_of_lt h_dvd (ZMod.val_lt i)
          ext
          · change j = 1
            have hj_zero : Multiplicative.toAdd j = (0 : ZMod 2) := by
              rwa [← ZMod.val_eq_zero]
            change j = Multiplicative.ofAdd 0
            rw [← hj_zero, ofAdd_toAdd]
          · rw [hi0]; exact DihedralGroup.one_def.symm
        · -- d = sr i: e(b * a^i.val).right = h_inv
          have hefr : (e (f_dih (DihedralGroup.sr i))).right = h_inv := by
            change (e (b * a ^ i.val)).right = h_inv
            rw [map_mul, map_pow, eb_eq, ea_eq, ← map_pow,
              SemidirectProduct.mul_right, SemidirectProduct.right_inr,
              SemidirectProduct.right_inl, mul_one]
          rw [hefr] at hright
          exfalso
          have h_inv_eq : h_inv = (h_triv ^ (Multiplicative.toAdd j).val)⁻¹ := by
            have := mul_left_cancel (a := h_triv ^ (Multiplicative.toAdd j).val)
              (b := h_inv) (c := (h_triv ^ (Multiplicative.toAdd j).val)⁻¹)
              (by rw [hright, mul_inv_cancel])
            exact this
          have hφ_hinv_1 : φ h_inv = 1 := by
            rw [h_inv_eq, map_inv, map_pow, hφ_triv]; simp
          have h1 : n₀ = n₀⁻¹ := by
            have := hφ_inv n₀; rw [hφ_hinv_1] at this; simpa using this
          have h_n₀_sq : n₀ ^ 2 = 1 := by
            rw [sq]; conv_lhs => lhs; rw [h1]
            exact inv_mul_cancel n₀
          have h_ord_dvd : orderOf n₀ ∣ 2 := orderOf_dvd_of_pow_eq_one h_n₀_sq
          rw [hn₀_ord] at h_ord_dvd
          exact absurd (Nat.le_of_dvd (by norm_num) h_ord_dvd) (by omega)
      -- f bijective by cardinality
      have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hinj, by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              card_fourP_V, hG]⟩
      right; right; right
      exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

/-- When `p ≡ 3 [MOD 4]` and `p ≥ 5`, every group of order `4p` falls into one of 4 classes. -/
theorem fourP_classification_mod3 {p : ℕ} (hp : p.Prime) (hpge : 5 ≤ p)
    (hmod : p % 4 = 3) {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 4 * p) :
    Nonempty (G ≃* fourP_I p) ∨
    Nonempty (G ≃* fourP_II p) ∨
    Nonempty (G ≃* fourP_III p) ∨
    Nonempty (G ≃* fourP_V p) := by
  have hp_ne_zero : 4 * p ≠ 0 := by
    have := hp.pos; positivity
  have hp2 : p ≠ 2 := by omega
  by_cases hcyc : IsCyclic G
  · haveI := hcyc
    have hI : Nonempty (G ≃* CyclicRep (4 * p)) := cyclicRep_classification hp_ne_zero hG
    left
    simpa [fourP_I, CyclicRep] using hI
  · obtain ⟨N, H, φ, _, hcardN, hcardH, ⟨e⟩⟩ := fourP_semidirectProduct hp hpge hG
    exact fourP_classification_mod3_aux hp hp2 hmod hG hcyc N H φ hcardN hcardH e


/-- `IsClassif` packaging for `p ≡ 3 [MOD 4]`, `p ≥ 5`. -/
theorem fourP_isClassif_mod3 {p : ℕ} (hp : p.Prime) (hpge : 5 ≤ p) (hmod : p % 4 = 3) :
    IsClassif (4 * p) (rep4 (fourP_I p) (fourP_II p) (fourP_III p) (fourP_V p)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp1 : 2 < p := by
    have := hp.two_le; omega
  let hcomplete3 : ∀ (G : Type) [Group G], Nat.card G = 4 * p → Nonempty (G ≃* fourP_I p) ∨
      Nonempty (G ≃* fourP_II p) ∨ Nonempty (G ≃* fourP_III p) ∨ Nonempty (G ≃* fourP_V p) := by
    intro G _ hG
    haveI : Finite G := Nat.finite_of_card_ne_zero (by
      rw [hG]; exact mul_ne_zero (by norm_num) hp.pos.ne')
    exact fourP_classification_mod3 hp hpge hmod hG
  exact isClassif_four (fourP_I p) (fourP_II p) (fourP_III p) (fourP_V p)
    (card_fourP_I (p := p)) (card_fourP_II (p := p))
    (card_fourP_III (p := p) hp2) (card_fourP_V (p := p))
    hcomplete3
    (fourP_I_ne_II (p := p) hp2) (fourP_I_ne_III (p := p) hp2)
    (fourP_I_ne_V (p := p) hp1)
    (fourP_II_ne_III (p := p) hp2) (fourP_II_ne_V (p := p) hp1)
    (fourP_III_ne_V (p := p) hp2)

/-! ### Exhaustiveness (5 classes, p ≡ 1 mod 4) -/

/-- When `p ≡ 1 [MOD 4]`, if a unit `u` satisfies `u ^ 4 = 1` in `(ZMod p)ˣ`,
then `u = 1` or `u = -1` or `u ^ 2 = -1`. -/
private theorem sg_Order4P_units_pow_four_eq_one_iff_mod1 {p : ℕ} [Fact p.Prime] (_ : p % 4 = 1)
    (u : (ZMod p)ˣ) (hu : u ^ 4 = 1) : u = 1 ∨ u = -1 ∨ u ^ 2 = -1 := by
  have hp_prime := Fact.out (p := p.Prime)
  haveI : NeZero p := NeZero.of_pos hp_prime.pos
  by_cases hu1 : u = 1
  · exact Or.inl hu1
  · by_cases hun1 : u = -1
    · exact Or.inr (Or.inl hun1)
    · exact Or.inr (Or.inr (sg_Order4P_sq_eq_neg_one_of_pow_four (p := p) u hu hu1 hun1))

/-- When `p ≡ 1 [MOD 4]`, every group of order `4p` falls into one of 5 classes. -/
theorem fourP_classification_mod1 {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (c : (ZMod p)ˣ) (hcsq : c ^ 2 = -1)
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 4 * p) :
    Nonempty (G ≃* fourP_I p) ∨
    Nonempty (G ≃* fourP_II p) ∨
    Nonempty (G ≃* fourP_III p) ∨
    Nonempty (G ≃* fourP_IV p c (by rw [show (4 : ℕ) = 2 * 2 from by ring,
      pow_mul, hcsq, neg_one_sq])) ∨
    Nonempty (G ≃* fourP_V p) := by
  -- For p ≡ 1 mod 4, the unit group (Z/p)ˣ is cyclic of order p-1 which is divisible by 4,
  -- so there exist elements c with c² = -1. This enables the additional Type IV.
  -- The classification follows the same pattern as mod3, with the extra Type IV
  -- when the Sylow-2 is cyclic and the action is via c (where c² = -1).
  have hp_ne_zero : 4 * p ≠ 0 := by
    have := hp.pos; positivity
  haveI : Fact p.Prime := ⟨hp⟩
  have hpge : 5 ≤ p := by
    have h3 : p ≠ 3 := by
      intro h; rw [h] at hmod; norm_num at hmod
    have h2 : p ≠ 2 := by
      intro h; rw [h] at hmod; norm_num at hmod
    have := hp.two_le
    omega
  have hp2 : p ≠ 2 := by omega
  by_cases hcyc : IsCyclic G
  · haveI := hcyc
    have hI : Nonempty (G ≃* CyclicRep (4 * p)) := cyclicRep_classification hp_ne_zero hG
    left
    simpa [fourP_I, CyclicRep] using hI
  · -- Not cyclic. Decompose as semidirect product G ≃* N ⋊[φ] H where |N|=p, |H|=4
    obtain ⟨N, H, φ, hnorm, hcardN, hcardH, ⟨e⟩⟩ := fourP_semidirectProduct hp hpge hG
    have hiN : Nonempty (N ≃* Multiplicative (ZMod p)) := prime_classification hp hcardN
    have hp_cop_2 : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        have := hp.eq_one_or_self_of_dvd 2 h
        this.elim (fun h1 => by omega) (fun h2 => hp2 h2.symm)
    have hp_cop_4 : Nat.Coprime 4 p := by
      have htemp := (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) p 2).mpr hp_cop_2.symm
      simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using htemp.symm
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    have hcardH_sq : Nat.card H = 2 ^ 2 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, hcardH]
    rcases prime_sq_classification (p := 2) hcardH_sq with (hHcyc | hHk4)
    · -- H ≅ C₄
      obtain ⟨iH_cyc⟩ := hHcyc
      have iH : H ≃* Multiplicative (ZMod 4) := by simpa [CyclicRep] using iH_cyc
      obtain ⟨iN⟩ := hiN
      have hN_cyc : IsCyclic N := isCyclic_of_card_eq_prime hp hcardN
      have hh₀_ord : orderOf (iH.symm (Multiplicative.ofAdd (1 : ZMod 4))) = 4 := by
        rw [MulEquiv.orderOf_eq iH.symm, orderOf_ofAdd_eq_addOrderOf,
          ZMod.addOrderOf_one 4]
      have hn₀_ord : orderOf (iN.symm (Multiplicative.ofAdd (1 : ZMod p))) = p := by
        haveI : NeZero p := ⟨hp.ne_zero⟩
        rw [MulEquiv.orderOf_eq iN.symm, orderOf_ofAdd_eq_addOrderOf,
          ZMod.addOrderOf_one p]
      set h₀ := iH.symm (Multiplicative.ofAdd (1 : ZMod 4)) with hh₀_def
      set n₀ := iN.symm (Multiplicative.ofAdd (1 : ZMod p)) with hn₀_def
      by_cases hcomm : ∀ a b : G, a * b = b * a
      · -- Abelian C₄: φ trivial → G ≅ N×H ≅ Z/p×C₄ ≅ Z/(4p) → cyclic, contradiction with hcyc
        haveI : CommGroup G := { mul_comm := hcomm }
        have h_sd_comm : ∀ a b : SemidirectProduct N H φ, a * b = b * a := by
          intro a b
          have h_eq := hcomm (e.symm a) (e.symm b)
          apply_fun e at h_eq
          simpa [map_mul e, MulEquiv.apply_symm_apply] using h_eq
        have hφ : φ = 1 := sg_Order4P_action_trivial_of_abelian φ h_sd_comm
        subst hφ
        have hH_cyc : IsCyclic H :=
          iH.isCyclic.mpr inferInstance
        have h_cop : (Nat.card N).Coprime (Nat.card H) := by
          rw [hcardN, hcardH]
          have htemp := (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) p 2).mpr hp_cop_2.symm
          simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using htemp
        have h_prod_cyc : IsCyclic (N × H) :=
          (Group.isCyclic_prod_iff.2 ⟨hN_cyc, hH_cyc, h_cop⟩)
        have hG_cyc : IsCyclic G :=
          isCyclic_of_surjective ((e.trans SemidirectProduct.mulEquivProd).symm.toMonoidHom)
            (MulEquiv.surjective _)
        exact absurd hG_cyc hcyc
      · -- Non-abelian C₄
        have hh₀4 : h₀ ^ 4 = 1 := by
          rw [← hh₀_ord]; exact pow_orderOf_eq_one h₀
        have hφh₀4 : (φ h₀) ^ 4 = 1 := by
          rw [← map_pow, hh₀4, map_one]
        -- Conjugate φ h₀ by iN to get an automorphism of Multiplicative (ZMod p)
        let ψ : MulAut (Multiplicative (ZMod p)) :=
          (iN.symm.trans (φ h₀)).trans iN
        let conj_iN : MulAut N →* MulAut (Multiplicative (ZMod p)) :=
          { toFun := fun σ => (iN.symm.trans σ).trans iN
            map_one' := by ext x; simp
            map_mul' := fun σ τ => by ext x; simp }
        have hψ_eq : ψ = conj_iN (φ h₀) := rfl
        have h_ord_ψ : orderOf ψ ∣ 4 := by
          rw [hψ_eq]
          apply orderOf_dvd_of_pow_eq_one
          rw [← map_pow, hφh₀4, map_one]
        obtain ⟨u, hu⟩ := sg_Order4P_mulEquiv_eq_unitAutHom (p := p) ψ
        have hu4 : u ^ 4 = 1 := by
          have hinj : Function.Injective (unitAutHom (p := p)) := by
            intro u v h
            have h1 : unitAutHom u (Multiplicative.ofAdd (1 : ZMod p)) =
                     unitAutHom v (Multiplicative.ofAdd (1 : ZMod p)) := by rw [h]
            simp only [unitAutHom_apply, mul_one, EmbeddingLike.apply_eq_iff_eq] at h1
            apply Units.ext
            exact congrArg Multiplicative.toAdd h1
          have h_ord_u : orderOf u ∣ 4 := by
            have h_eq : orderOf (unitAutHom u) = orderOf u :=
              orderOf_injective (unitAutHom (p := p)) hinj u
            rw [← h_eq, ← hu]
            exact h_ord_ψ
          apply (orderOf_dvd_iff_pow_eq_one (x := u) (n := 4)).mp
          exact h_ord_u
        have hu_cases := sg_Order4P_units_pow_four_eq_one_iff_mod1 hmod u hu4
        rcases hu_cases with (hu1 | hun1 | husq_neg)
        · -- u = 1
          have hψ1 : ψ = 1 := by rw [hu, hu1, map_one]
          have hφh₀1 : φ h₀ = 1 := by
            apply MulEquiv.ext; intro n
            apply iN.injective
            have hψ1_eq : ∀ x, ψ x = x := by rw [hψ1]; simp
            have htemp := hψ1_eq (iN n)
            dsimp [ψ] at htemp
            simpa using htemp
          -- h₀ generates H since orderOf h₀ = 4 = card H
          have hgen : ∀ h : H, h ∈ Subgroup.zpowers h₀ := by
            have hcz : Nat.card (Subgroup.zpowers h₀ : Subgroup H) = Nat.card H := by
              rw [Nat.card_zpowers, hh₀_ord, hcardH]
            have hz_eq : Subgroup.zpowers h₀ = ⊤ :=
              Subgroup.eq_top_of_card_eq _ hcz
            intro h; rw [hz_eq]; trivial
          have hφ1 : φ = 1 := by
            ext h n
            obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen h)
            have hφh_eq_one : φ h = 1 := by
              calc
                φ h = φ (h₀ ^ k) := by rw [hk]
                _ = (φ h₀) ^ k := by rw [map_zpow]
                _ = 1 ^ k := by rw [hφh₀1]
                _ = 1 := by simp
            simp [hφh_eq_one]
          -- φ = 1 implies SemidirectProduct is direct product, which is abelian
          have h_sd_comm : ∀ a b : SemidirectProduct N H φ, a * b = b * a := by
            rw [hφ1]
            intro a b
            apply (SemidirectProduct.mulEquivProd).injective
            have hN_comm : ∀ n1 n2 : N, n1 * n2 = n2 * n1 := by
              intro n1 n2; apply iN.injective; simp [mul_comm]
            have hH_comm : ∀ h1 h2 : H, h1 * h2 = h2 * h1 := by
              intro h1 h2; apply iH.injective; simp [mul_comm]
            simp only [map_mul, SemidirectProduct.mulEquivProd_apply]
            simp [hN_comm a.left b.left, hH_comm a.right b.right]
          have hG_comm : ∀ a b : G, a * b = b * a := by
            intro a b
            have h_eq := h_sd_comm (e a) (e b)
            apply_fun e.symm at h_eq
            simpa using h_eq
          exact absurd hG_comm hcomm
        · -- u = -1
          have hψ_eq : ψ = unitAutHom (-1) := by rw [hu, hun1]
          have hφh₀_inv : ∀ n : N, φ h₀ n = n⁻¹ := by
            intro n
            apply iN.injective
            calc
              iN (φ h₀ n) = ψ (iN n) := by dsimp [ψ]; simp
              _ = unitAutHom (-1) (iN n) := by rw [hψ_eq]
              _ = (iN n)⁻¹ := by
                let m := Multiplicative.toAdd (iN n)
                have hm : iN n = Multiplicative.ofAdd m :=
                  (ofAdd_toAdd _).symm
                rw [hm]
                simp [unitAutHom_apply]
              _ = iN (n⁻¹) := by simp
          -- Now construct a, b in G and apply nonempty_mulEquiv_nonabRep
          set a := e.symm (SemidirectProduct.inl n₀) with ha_def
          set b := e.symm (SemidirectProduct.inr h₀) with hb_def
          have ha : orderOf a = p := by
            rw [ha_def, MulEquiv.orderOf_eq e.symm,
              orderOf_injective (SemidirectProduct.inl : N →* SemidirectProduct N H φ)
                SemidirectProduct.inl_injective n₀, hn₀_ord]
          have hb : orderOf b = 4 := by
            rw [hb_def, MulEquiv.orderOf_eq e.symm,
              orderOf_injective (SemidirectProduct.inr : H →* SemidirectProduct N H φ)
                SemidirectProduct.inr_injective h₀, hh₀_ord]
          have ha_pow_p : a ^ p = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
          have ha_inv_eq_pow_sub : a⁻¹ = a ^ (p - 1) := by
            apply (eq_inv_of_mul_eq_one_left ?_).symm
            calc
              a ^ (p - 1) * a = a ^ ((p - 1) + 1) := by rw [pow_succ]
              _ = a ^ p := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
              _ = 1 := ha_pow_p
          have h_val_neg_one : ((-1 : (ZMod p)ˣ).val : ZMod p).val = p - 1 := by
            have hp_eq : ((p - 1 : ℕ).succ : ℕ) = p := by omega
            have htemp : ((-1 : (ZMod p)ˣ).val : ZMod p) = (-1 : ZMod p) := by simp
            rw [htemp]
            have h := ZMod.val_neg_one (p - 1)
            rw [hp_eq] at h
            simpa using h
          have hconj : b * a * b⁻¹ = a ^ (((-1 : (ZMod p)ˣ).val : ZMod p).val) := by
            calc
              b * a * b⁻¹ = e.symm (SemidirectProduct.inr h₀ * SemidirectProduct.inl n₀ *
                (SemidirectProduct.inr h₀)⁻¹) := by simp [ha_def, hb_def]
              _ = e.symm (SemidirectProduct.inl (φ h₀ n₀)) := by
                simp [SemidirectProduct.inl_aut]
              _ = e.symm (SemidirectProduct.inl (n₀⁻¹)) := by rw [hφh₀_inv n₀]
              _ = e.symm ((SemidirectProduct.inl n₀)⁻¹) := by simp
              _ = a⁻¹ := by simp [ha_def]
              _ = a ^ (p - 1) := by rw [ha_inv_eq_pow_sub]
              _ = a ^ (((-1 : (ZMod p)ˣ).val : ZMod p).val) := by rw [h_val_neg_one]
          have hcop : Nat.Coprime p 4 := hp_cop_4.symm
          have hcardG : Nat.card G = p * 4 := by
            rw [hG]; ring
          haveI : NeZero p := ⟨hp.ne_zero⟩
          haveI : NeZero 4 := ⟨by norm_num⟩
          have h_nonab : Nonempty (G ≃* NonabRep (-1 : (ZMod p)ˣ) (sg_Order4P_neg_one_pow_four_units p)) :=
            nonempty_mulEquiv_nonabRep a b ha hb (-1 : (ZMod p)ˣ) (sg_Order4P_neg_one_pow_four_units p)
              hconj hcop hcardG
          right; right; left
          simpa [fourP_III] using h_nonab
        · -- u ^ 2 = -1
          -- Derive conjugation relation: b * a * b⁻¹ = a ^ (u : ZMod p).val
          have hψ_eq : ψ = unitAutHom u := hu
          have hφh₀_act : ∀ n : N, iN (φ h₀ n) = unitAutHom u (iN n) := by
            intro n
            calc
              iN (φ h₀ n) = ψ (iN n) := by dsimp [ψ]; simp
              _ = unitAutHom u (iN n) := by rw [hψ_eq]
          set a := e.symm (SemidirectProduct.inl n₀) with ha_def
          set b := e.symm (SemidirectProduct.inr h₀) with hb_def
          have ha : orderOf a = p := by
            rw [ha_def, MulEquiv.orderOf_eq e.symm,
              orderOf_injective (SemidirectProduct.inl : N →* SemidirectProduct N H φ)
                SemidirectProduct.inl_injective n₀, hn₀_ord]
          have hb : orderOf b = 4 := by
            rw [hb_def, MulEquiv.orderOf_eq e.symm,
              orderOf_injective (SemidirectProduct.inr : H →* SemidirectProduct N H φ)
                SemidirectProduct.inr_injective h₀, hh₀_ord]
          have hconj_u : b * a * b⁻¹ = a ^ (u : ZMod p).val := by
            have hn₀_pow : n₀ ^ (u : ZMod p).val = φ h₀ n₀ := by
              apply iN.injective
              calc
                iN (n₀ ^ (u : ZMod p).val) = (iN n₀) ^ (u : ZMod p).val := by simp
                _ = (Multiplicative.ofAdd (1 : ZMod p)) ^ (u : ZMod p).val := by
                  simp [hn₀_def]
                _ = Multiplicative.ofAdd ((u : ZMod p).val • (1 : ZMod p)) := by
                  simpa using (ofAdd_nsmul (n := (u : ZMod p).val)
                    (a := (1 : ZMod p))).symm
                _ = Multiplicative.ofAdd (u : ZMod p) := by simp
                _ = unitAutHom u (Multiplicative.ofAdd (1 : ZMod p)) := by
                  simp [unitAutHom_apply]
                _ = unitAutHom u (iN n₀) := by simp [hn₀_def]
                _ = iN (φ h₀ n₀) := by rw [← hφh₀_act n₀]
            calc
              b * a * b⁻¹ = e.symm (SemidirectProduct.inr h₀ * SemidirectProduct.inl n₀ *
                (SemidirectProduct.inr h₀)⁻¹) := by simp [ha_def, hb_def]
              _ = e.symm (SemidirectProduct.inl (φ h₀ n₀)) := by
                simp [SemidirectProduct.inl_aut]
              _ = e.symm (SemidirectProduct.inl (n₀ ^ (u : ZMod p).val)) := by rw [hn₀_pow]
              _ = e.symm ((SemidirectProduct.inl n₀) ^ (u : ZMod p).val) := by simp
              _ = a ^ (u : ZMod p).val := by simp [ha_def]
          have hcop : Nat.Coprime p 4 := hp_cop_4.symm
          have hcardG : Nat.card G = p * 4 := by
            rw [hG]; ring
          haveI : NeZero p := ⟨hp.ne_zero⟩
          haveI : NeZero 4 := ⟨by norm_num⟩
          have hc4 : c ^ 4 = 1 := by
            rw [show (4 : ℕ) = 2 * 2 from by ring, pow_mul, hcsq, neg_one_sq]
          by_cases hcu : c = u
          · -- c = u
            have h_nonab : Nonempty (G ≃* NonabRep u hu4) :=
              nonempty_mulEquiv_nonabRep a b ha hb u hu4 hconj_u hcop hcardG
            right; right; right; left
            subst hcu
            simpa [fourP_IV] using h_nonab
          · -- c ≠ u, so c = u^3 (both have order 4 and c^2 = u^2 = -1)
            have hcu3 : c = u ^ 3 := by
              have h_prod_sq : (c⁻¹ * u) ^ 2 = 1 := by
                calc
                  (c⁻¹ * u) ^ 2 = (c⁻¹ * u) * (c⁻¹ * u) := by rw [sq]
                  _ = c⁻¹ * u * (c⁻¹ * u) := rfl
                  _ = c⁻¹ * (u * c⁻¹) * u := by group
                  _ = c⁻¹ * (c⁻¹ * u) * u := by rw [mul_comm u c⁻¹]
                  _ = (c⁻¹ * c⁻¹) * (u * u) := by group
                  _ = (c ^ 2)⁻¹ * (u ^ 2) := by simp [sq]
                  _ = (-1)⁻¹ * (-1) := by rw [hcsq, husq_neg]
                  _ = 1 := by simp
              have h_cases := sg_Order4P_units_sq_eq_one_of_prime (c⁻¹ * u) h_prod_sq
              rcases h_cases with (h1 | h1)
              · -- c⁻¹ * u = 1 → c = u, contradiction
                exfalso
                have hcu_eq : c = u := by
                  calc
                    c = c * 1 := by simp
                    _ = c * (c⁻¹ * u) := by rw [← h1]
                    _ = (c * c⁻¹) * u := by group
                    _ = 1 * u := by simp
                    _ = u := by simp
                exact hcu hcu_eq
              · -- c⁻¹ * u = -1 → u = -c → c = -u = u² * u = u³
                have htemp : u = -c := by
                  calc
                    u = c * (c⁻¹ * u) := by group
                    _ = c * (-1) := by rw [h1]
                    _ = -c := by simp
                calc
                  c = -(-c) := by simp
                  _ = -u := by rw [← htemp]
                  _ = (-1) * u := by simp
                  _ = u ^ 2 * u := by rw [← husq_neg]
                  _ = u ^ 3 := by simp [pow_succ]
            have hb3_ord : orderOf (b ^ 3) = 4 := by
              rw [orderOf_pow' b (by norm_num : 3 ≠ 0), hb]
              have hgcd : Nat.gcd 4 3 = 1 := by decide
              rw [hgcd, Nat.div_one]
            have hconj_b3 : b ^ 3 * a * (b ^ 3)⁻¹ = a ^ (c : ZMod p).val := by
              have hconj_bk : ∀ (k : ℕ), b ^ k * a * (b ^ k)⁻¹ =
                  a ^ (((u ^ k : (ZMod p)ˣ) : ZMod p)).val := by
                intro k
                induction k with
                | zero => simp [ZMod.val_one]
                | succ n ih =>
                  have hsplit : b ^ (n + 1) * a * (b ^ (n + 1))⁻¹
                      = b * (b ^ n * a * (b ^ n)⁻¹) * b⁻¹ := by
                    rw [pow_succ, mul_inv_rev]; group
                  rw [hsplit, ih, ← conj_pow, hconj_u, ← pow_mul]
                  apply pow_eq_pow_iff_modEq.mpr
                  rw [ha, show (((u ^ (n + 1) : (ZMod p)ˣ) : ZMod p)).val
                        = ((u : ZMod p).val * (((u ^ n : (ZMod p)ˣ) : ZMod p)).val) % p from by
                      rw [pow_succ', Units.val_mul, ZMod.val_mul]]
                  exact (Nat.mod_modEq _ _).symm
              rw [hconj_bk 3, hcu3]
            have h_nonab : Nonempty (G ≃* NonabRep c hc4) :=
              nonempty_mulEquiv_nonabRep a (b ^ 3) ha hb3_ord c hc4 hconj_b3 hcop hcardG
            right; right; right; left
            simpa [fourP_IV] using h_nonab
    · -- H ≅ K₄
      by_cases hcomm : ∀ a b : G, a * b = b * a
      · -- Abelian K₄ → Type II: G ≅ Z/2 × Z/(2p) = fourP_II p
        haveI : CommGroup G := { mul_comm := hcomm }
        have h_sd_comm : ∀ a b : SemidirectProduct N H φ, a * b = b * a := by
          intro a b
          have h_eq := hcomm (e.symm a) (e.symm b)
          apply_fun e at h_eq
          simpa [map_mul e, MulEquiv.apply_symm_apply] using h_eq
        have hφ : φ = 1 := sg_Order4P_action_trivial_of_abelian φ h_sd_comm
        subst hφ
        -- G ≃* N × H via SemidirectProduct.mulEquivProd
        have hG_NH : Nonempty (G ≃* (N × H)) :=
          ⟨e.trans SemidirectProduct.mulEquivProd⟩
        obtain ⟨eG_NH⟩ := hG_NH
        -- N ≅ Z/p, H ≅ Z/2 × Z/2
        obtain ⟨iN⟩ := hiN
        obtain ⟨iH⟩ := hHk4
        let iH' : H ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
          simpa [ElemAbelianRep, CyclicRep] using iH
        right; left
        let A := Multiplicative (ZMod p)
        let B := Multiplicative (ZMod 2)
        let C := Multiplicative (ZMod 2)
        let D := Multiplicative (ZMod (2 * p))
        have h_crt : C × A ≃* D := crtProd 2 p hp_cop_2
        have h_prod_iso : (N × H) ≃* (B × D) :=
          let e1 := MulEquiv.prodCongr iN iH'
          let e2 := (MulEquiv.prodAssoc (M := A) (N := B) (P := C)).symm
          let e3 := MulEquiv.prodCongr (MulEquiv.prodComm (M := A) (N := B))
            (MulEquiv.refl (M := C))
          let e4 := MulEquiv.prodAssoc (M := B) (N := A) (P := C)
          let e5 := MulEquiv.prodCongr (MulEquiv.refl (M := B))
            (MulEquiv.prodComm (M := A) (N := C))
          let e6 := MulEquiv.prodCongr (MulEquiv.refl (M := B)) h_crt
          (e1.trans e2).trans e3 |>.trans e4 |>.trans e5 |>.trans e6
        refine ⟨eG_NH.trans h_prod_iso⟩
      · -- Non-abelian K₄ → Type V: G ≅ ℤ/2 × D_{2p}
        obtain ⟨iN⟩ := hiN
        obtain ⟨iH⟩ := hHk4
        let iH' : H ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
          simpa [ElemAbelianRep, CyclicRep] using iH
        -- generators of H
        set u₁ := iH'.symm (Multiplicative.ofAdd 1, 1) with hu₁_def
        set u₂ := iH'.symm (1, Multiplicative.ofAdd 1) with hu₂_def
        have hzmod2_add : (1 : ZMod 2) + 1 = 0 := by
          have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
          calc (1 : ZMod 2) + 1 = 2 := by ring
            _ = 0 := h2
        have hu₁_sq : u₁ ^ 2 = 1 := by
          have h : iH' u₁ = (Multiplicative.ofAdd 1, (1 : Multiplicative (ZMod 2))) :=
            MulEquiv.apply_symm_apply iH' _
          apply iH'.injective; simp only [map_pow, map_one, h]
          ext <;> simp [sq, hzmod2_add]
        have hu₂_sq : u₂ ^ 2 = 1 := by
          have h : iH' u₂ = ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd 1) :=
            MulEquiv.apply_symm_apply iH' _
          apply iH'.injective; simp only [map_pow, map_one, h]
          ext <;> simp [sq, hzmod2_add]
        -- φ(u₁)² = 1 and φ(u₂)² = 1 in Aut(N)
        have hφu₁_sq : (φ u₁) ^ 2 = 1 := by rw [← map_pow, hu₁_sq, map_one]
        have hφu₂_sq : (φ u₂) ^ 2 = 1 := by rw [← map_pow, hu₂_sq, map_one]
        -- Conjugate to automorphisms of Multiplicative (ZMod p)
        let ψ₁ := (iN.symm.trans (φ u₁)).trans iN
        let ψ₂ := (iN.symm.trans (φ u₂)).trans iN
        have hψ₁_sq : ψ₁ ^ 2 = 1 := by
          have key : ∀ n : N, ψ₁ (ψ₁ (iN n)) = iN n := by
            intro n; dsimp only [ψ₁, MulEquiv.trans_apply]
            simp only [MulEquiv.symm_apply_apply]
            congr 1
            rw [← MulAut.mul_apply, ← sq, hφu₁_sq, MulAut.one_apply]
          ext x
          obtain ⟨n, rfl⟩ := iN.surjective x
          simp only [MulAut.one_apply, pow_succ, pow_zero, MulAut.mul_apply, key]
        have hψ₂_sq : ψ₂ ^ 2 = 1 := by
          have key : ∀ n : N, ψ₂ (ψ₂ (iN n)) = iN n := by
            intro n; dsimp only [ψ₂, MulEquiv.trans_apply]
            simp only [MulEquiv.symm_apply_apply]
            congr 1
            rw [← MulAut.mul_apply, ← sq, hφu₂_sq, MulAut.one_apply]
          ext x
          obtain ⟨n, rfl⟩ := iN.surjective x
          simp only [MulAut.one_apply, pow_succ, pow_zero, MulAut.mul_apply, key]
        -- Each ψᵢ = unitAutHom(uᵢ) for some unit uᵢ with uᵢ² = 1
        obtain ⟨v₁, hv₁⟩ := sg_Order4P_mulEquiv_eq_unitAutHom (p := p) ψ₁
        obtain ⟨v₂, hv₂⟩ := sg_Order4P_mulEquiv_eq_unitAutHom (p := p) ψ₂
        have hv₁_sq : v₁ ^ 2 = 1 := by
          have hinj : Function.Injective (unitAutHom (p := p)) := by
            intro u v h
            have h1 : unitAutHom u (Multiplicative.ofAdd (1 : ZMod p)) =
                     unitAutHom v (Multiplicative.ofAdd (1 : ZMod p)) := by rw [h]
            simp only [unitAutHom_apply, mul_one, EmbeddingLike.apply_eq_iff_eq] at h1
            exact Units.ext (congrArg Multiplicative.toAdd h1)
          have := hinj (by rw [map_pow, ← hv₁, hψ₁_sq, map_one] :
            unitAutHom (v₁ ^ 2) = unitAutHom 1)
          exact this
        have hv₂_sq : v₂ ^ 2 = 1 := by
          have hinj : Function.Injective (unitAutHom (p := p)) := by
            intro u v h
            have h1 : unitAutHom u (Multiplicative.ofAdd (1 : ZMod p)) =
                     unitAutHom v (Multiplicative.ofAdd (1 : ZMod p)) := by rw [h]
            simp only [unitAutHom_apply, mul_one, EmbeddingLike.apply_eq_iff_eq] at h1
            exact Units.ext (congrArg Multiplicative.toAdd h1)
          have := hinj (by rw [map_pow, ← hv₂, hψ₂_sq, map_one] :
            unitAutHom (v₂ ^ 2) = unitAutHom 1)
          exact this
        -- v₁, v₂ ∈ {1, -1} since x² = 1 in (ZMod p)ˣ iff x = ±1
        have hv₁_cases : v₁ = 1 ∨ v₁ = -1 :=
          sg_Order4P_units_sq_eq_one_of_prime v₁ hv₁_sq
        have hv₂_cases : v₂ = 1 ∨ v₂ = -1 :=
          sg_Order4P_units_sq_eq_one_of_prime v₂ hv₂_sq
        -- φ(u) acts by inversion when the corresponding unit is -1
        have unitAutHom_neg1_inv : ∀ x : Multiplicative (ZMod p),
            unitAutHom (-1 : (ZMod p)ˣ) x = x⁻¹ := by
          intro x
          let m := Multiplicative.toAdd x
          have hm : x = Multiplicative.ofAdd m := (ofAdd_toAdd _).symm
          rw [hm]; simp [unitAutHom_apply]
        have hφ_inv_of_neg1 : ∀ (u : H) (v : (ZMod p)ˣ),
            (iN.symm.trans (φ u)).trans iN = unitAutHom v → v = -1 →
            ∀ n : N, φ u n = n⁻¹ := by
          intro u v hψ hv n
          apply iN.injective
          have h := MulEquiv.ext_iff.mp hψ (iN n)
          simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
          rw [h, hv, unitAutHom_neg1_inv]; simp
        have hφ_triv_of_1 : ∀ (u : H) (v : (ZMod p)ˣ),
            (iN.symm.trans (φ u)).trans iN = unitAutHom v → v = 1 →
            φ u = 1 := by
          intro u v hψ hv
          apply MulEquiv.ext; intro n
          have h := MulEquiv.ext_iff.mp hψ (iN n)
          simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
          have h2 : iN ((φ u) n) = iN n := by
            rw [h, hv]; simp
          exact iN.injective h2
        -- Since G is non-abelian, φ ≠ 1. So at least one of v₁, v₂ is -1.
        -- Find h_inv (inverts N) and h_triv (acts trivially).
        -- If both invert: u₁u₂ acts trivially, so use h_inv = u₁, h_triv = u₁ * u₂.
        -- Product u₁ * u₂ in H maps to (ofAdd 1, ofAdd 1) in K₄.
        have hu₁u₂ : iH' (u₁ * u₂) = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
          simp [hu₁_def, hu₂_def, map_mul, MulEquiv.apply_symm_apply]
        have hu₁_comm_u₂ : Commute u₁ u₂ := by
          change u₁ * u₂ = u₂ * u₁
          apply iH'.injective; simp [map_mul, mul_comm]
        have hu₁u₂_sq : (u₁ * u₂) ^ 2 = 1 := by
          rw [hu₁_comm_u₂.mul_pow, hu₁_sq, hu₂_sq, one_mul]
        have hφu₁u₂ : φ (u₁ * u₂) = φ u₁ * φ u₂ := map_mul φ u₁ u₂
        -- Obtain h_inv (inverts) and h_triv (trivial), both order 2, h_triv ≠ 1
        obtain ⟨h_inv, h_triv, hφ_inv, hφ_triv, h_inv_sq, h_triv_sq, h_triv_ne_1⟩ :
            ∃ (h_inv h_triv : H),
              (∀ n : N, φ h_inv n = n⁻¹) ∧ (φ h_triv = 1) ∧
              h_inv ^ 2 = 1 ∧ h_triv ^ 2 = 1 ∧ h_triv ≠ 1 := by
          rcases hv₁_cases with hv₁1 | hv₁neg1 <;> rcases hv₂_cases with hv₂1 | hv₂neg1
          · -- v₁ = 1, v₂ = 1: both trivial → φ = 1 → G abelian, contradiction
            exfalso; apply hcomm
            have hφu₁_1 := hφ_triv_of_1 u₁ v₁ hv₁ hv₁1
            have hφu₂_1 := hφ_triv_of_1 u₂ v₂ hv₂ hv₂1
            -- φ u = 1 for all u since u₁, u₂ generate H
            have hφ_all : ∀ h : H, φ h = 1 := by
              intro h
              have hu₁_im : iH' u₁ = (Multiplicative.ofAdd 1, 1) :=
                MulEquiv.apply_symm_apply iH' _
              have hu₂_im : iH' u₂ = (1, Multiplicative.ofAdd 1) :=
                MulEquiv.apply_symm_apply iH' _
              have hh_decomp : h = u₁ ^ (Multiplicative.toAdd (iH' h).1).val *
                  u₂ ^ (Multiplicative.toAdd (iH' h).2).val := by
                apply iH'.injective
                rw [map_mul, map_pow, map_pow, hu₁_im, hu₂_im]
                ext
                · simp
                · simp
              rw [hh_decomp, map_mul, map_pow, map_pow, hφu₁_1, hφu₂_1]; simp
            have hφ1 : φ = 1 := by
              ext h n; have := hφ_all h; simp [this]
            -- φ = 1 → semidirect product is abelian → G is abelian
            have h_sd_comm : ∀ a b : SemidirectProduct N H φ, a * b = b * a := by
              intro a b
              have hl : a.left * b.left = b.left * a.left := by
                apply iN.injective; simp [mul_comm]
              have hr : a.right * b.right = b.right * a.right := by
                apply iH'.injective; simp [mul_comm]
              apply SemidirectProduct.ext
              · simp [SemidirectProduct.mul_left, hφ_all, hl]
              · simp [SemidirectProduct.mul_right, hr]
            intro x y
            have := h_sd_comm (e x) (e y)
            apply_fun e.symm at this; simpa using this
          · -- v₁ = 1, v₂ = -1
            have hu₁_ne_1 : u₁ ≠ 1 := by
              intro h; have := congrArg iH' h; simp [hu₁_def] at this
            exact ⟨u₂, u₁, hφ_inv_of_neg1 u₂ v₂ hv₂ hv₂neg1,
              hφ_triv_of_1 u₁ v₁ hv₁ hv₁1, hu₂_sq, hu₁_sq, hu₁_ne_1⟩
          · -- v₁ = -1, v₂ = 1
            have hu₂_ne_1 : u₂ ≠ 1 := by
              intro h; have := congrArg iH' h; simp [hu₂_def] at this
            exact ⟨u₁, u₂, hφ_inv_of_neg1 u₁ v₁ hv₁ hv₁neg1,
              hφ_triv_of_1 u₂ v₂ hv₂ hv₂1, hu₁_sq, hu₂_sq, hu₂_ne_1⟩
          · -- v₁ = -1, v₂ = -1: u₁u₂ acts trivially
            have hφu₁u₂_triv : φ (u₁ * u₂) = 1 := by
              apply MulEquiv.ext; intro n
              rw [hφu₁u₂, MulAut.mul_apply,
                hφ_inv_of_neg1 u₂ v₂ hv₂ hv₂neg1 n,
                hφ_inv_of_neg1 u₁ v₁ hv₁ hv₁neg1 n⁻¹]
              simp
            have hu₁u₂_ne_1 : u₁ * u₂ ≠ 1 := by
              intro h; have := congrArg iH' h; simp [map_mul, hu₁_def, hu₂_def] at this
            exact ⟨u₁, u₁ * u₂, hφ_inv_of_neg1 u₁ v₁ hv₁ hv₁neg1,
              hφu₁u₂_triv, hu₁_sq, hu₁u₂_sq, hu₁u₂_ne_1⟩
        -- Now we have h_inv (inverts N) and h_triv (acts trivially), both order 2.
        -- Build elements in G.
        haveI : NeZero p := ⟨hp.ne_zero⟩
        set n₀ := iN.symm (Multiplicative.ofAdd (1 : ZMod p)) with hn₀_def
        have hn₀_ord : orderOf n₀ = p := by
          rw [MulEquiv.orderOf_eq iN.symm, orderOf_ofAdd_eq_addOrderOf,
            ZMod.addOrderOf_one p]
        set a := e.symm (SemidirectProduct.inl n₀) with ha_def
        set b := e.symm (SemidirectProduct.inr h_inv) with hb_def
        set z := e.symm (SemidirectProduct.inr h_triv) with hz_def
        -- orderOf a = p
        have ha_ord : orderOf a = p := by
          rw [ha_def, MulEquiv.orderOf_eq e.symm,
            orderOf_injective SemidirectProduct.inl
              SemidirectProduct.inl_injective n₀, hn₀_ord]
        -- b² = 1
        have hb_sq : b ^ 2 = 1 := by
          apply e.injective; simp only [hb_def, map_pow, map_one, MulEquiv.apply_symm_apply]
          rw [← map_pow]; simp [h_inv_sq]
        -- b ≠ 1 (since φ h_inv ≠ 1, the action is non-trivial)
        have hb_ne_1 : b ≠ 1 := by
          intro hb1
          -- φ h_inv is inversion but if b = 1, then h_inv = 1, so φ h_inv = 1
          have hinv1 : h_inv = 1 := by
            have hb1' := congrArg e hb1
            simp only [hb_def, MulEquiv.apply_symm_apply, map_one] at hb1'
            exact SemidirectProduct.inr_injective hb1'
          have hφ_hinv_1 : φ h_inv = 1 := by rw [hinv1, map_one]
          have h_n₀_sq : n₀ ^ 2 = 1 := by
            have h1 : n₀ = n₀⁻¹ := by
              have := hφ_inv n₀; rw [hφ_hinv_1] at this; simpa using this
            rw [sq]; conv_lhs => lhs; rw [h1]
            exact inv_mul_cancel n₀
          have h_ord_dvd : orderOf n₀ ∣ 2 := orderOf_dvd_of_pow_eq_one h_n₀_sq
          rw [hn₀_ord] at h_ord_dvd
          exact absurd (Nat.le_of_dvd (by norm_num) h_ord_dvd) (by omega)
        -- b * a * b⁻¹ = a⁻¹ (the dihedral relation)
        have hba_inv : b * a * b⁻¹ = a⁻¹ := by
          apply e.injective
          have heb : e b = SemidirectProduct.inr h_inv := by
            simp only [hb_def, MulEquiv.apply_symm_apply]
          have hea : e a = SemidirectProduct.inl n₀ := by
            simp only [ha_def, MulEquiv.apply_symm_apply]
          have lhs_eq : e (b * a * b⁻¹) = SemidirectProduct.inl (φ h_inv n₀) := by
            rw [map_mul, map_mul, map_inv, heb, hea]
            simp [SemidirectProduct.inl_aut]
          have rhs_eq : e (a⁻¹) = SemidirectProduct.inl (n₀⁻¹) := by
            rw [map_inv, hea, map_inv]
          rw [lhs_eq, rhs_eq, hφ_inv n₀]
        -- z² = 1
        have hz_sq : z ^ 2 = 1 := by
          apply e.injective; simp only [hz_def, map_pow, map_one, MulEquiv.apply_symm_apply]
          rw [← map_pow]; simp [h_triv_sq]
        -- z commutes with a
        have hza : z * a = a * z := by
          apply e.injective
          rw [map_mul, map_mul]
          simp only [ha_def, hz_def, MulEquiv.apply_symm_apply]
          apply SemidirectProduct.ext
          · simp [SemidirectProduct.mul_left, hφ_triv]
          · simp [SemidirectProduct.mul_right]
        -- z commutes with b (both come from H, which is abelian)
        have hzb : z * b = b * z := by
          apply e.injective
          rw [map_mul, map_mul]
          simp only [hb_def, hz_def, MulEquiv.apply_symm_apply]
          rw [← map_mul, ← map_mul]
          congr 1
          apply iH'.injective; simp [map_mul, mul_comm]
        -- Now build the isomorphism G ≃* Multiplicative (ZMod 2) × DihedralGroup p
        have ha_pow_p : a ^ p = 1 := by rw [← ha_ord]; exact pow_orderOf_eq_one a
        have hodd : Odd p := hp.odd_of_ne_two (by omega)
        -- The map DihedralGroup p → G sending r i ↦ a^i.val, sr i ↦ b * a^i.val
        -- Combined map: (j, d) ↦ z^j.val * f_dih(d)
        -- First build f_dih using the same approach as nonempty_mulEquiv_dihedral
        have hab : a * b = b * a⁻¹ := by
          have h2 : b * a = a⁻¹ * b := by rw [← hba_inv]; group
          calc a * b = a * b * a * a⁻¹ := by group
            _ = a * (a⁻¹ * b) * a⁻¹ := by rw [← h2]; group
            _ = b * a⁻¹ := by group
        have hak : ∀ k : ℕ, a ^ k * b = b * (a⁻¹) ^ k := by
          intro k; induction k with
          | zero => simp
          | succ n ih => rw [pow_succ, mul_assoc, hab, ← mul_assoc, ih, mul_assoc, ← pow_succ]
        have hbb : b * b = 1 := by rw [← pow_two]; exact hb_sq
        have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbb
        have hcom : ∀ m n : ℕ, (a ^ m)⁻¹ * a ^ n = a ^ n * (a ^ m)⁻¹ :=
          fun m n => ((((Commute.refl a).pow_pow n m).inv_right).eq).symm
        have hc_add : ∀ i j : ZMod p, a ^ (i + j).val = a ^ i.val * a ^ j.val := by
          intro i j; rw [← pow_add]; apply pow_eq_pow_iff_modEq.mpr
          rw [ha_ord, ZMod.val_add]; exact Nat.mod_modEq _ _
        have hc_sub : ∀ i j : ZMod p, a ^ (j - i).val = a ^ j.val * (a ^ i.val)⁻¹ := by
          intro i j; have h := hc_add (j - i) i
          rw [sub_add_cancel] at h; exact eq_mul_inv_iff_mul_eq.mpr h.symm
        have hrsr : ∀ m n : ℕ, a ^ m * (b * a ^ n) = b * (a ^ n * (a ^ m)⁻¹) := by
          intro m n; rw [← mul_assoc, hak, mul_assoc, inv_pow, hcom]
        have hsrsr : ∀ m n : ℕ, b * a ^ m * (b * a ^ n) = a ^ n * (a ^ m)⁻¹ := by
          intro m n; rw [mul_assoc, hrsr, ← mul_assoc, ← pow_two, hb_sq, one_mul]
        let f_dih_fn : DihedralGroup p → G := fun x => match x with
          | .r i => a ^ i.val
          | .sr i => b * a ^ i.val
        have hf_dih_mul : ∀ x y, f_dih_fn (x * y) = f_dih_fn x * f_dih_fn y := by
          rintro (i | i) (j | j)
          · exact hc_add i j
          · change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
            rw [hc_sub, hrsr]
          · change b * a ^ (i + j).val = b * a ^ i.val * a ^ j.val
            rw [hc_add, mul_assoc]
          · change a ^ (j - i).val = b * a ^ i.val * (b * a ^ j.val)
            rw [hc_sub, hsrsr]
        let f_dih : DihedralGroup p →* G := MonoidHom.mk' f_dih_fn hf_dih_mul
        -- z commutes with everything in range of f_dih
        have hza_pow : ∀ k : ℕ, z * a ^ k = a ^ k * z := by
          intro k; induction k with
          | zero => simp
          | succ n ih =>
            calc z * a ^ (n + 1) = z * (a ^ n * a) := by rw [pow_succ]
              _ = (z * a ^ n) * a := by rw [mul_assoc]
              _ = (a ^ n * z) * a := by rw [ih]
              _ = a ^ n * (z * a) := by rw [mul_assoc]
              _ = a ^ n * (a * z) := by rw [hza]
              _ = a ^ (n + 1) * z := by rw [← mul_assoc, ← pow_succ]
        have hz_comm_dih : ∀ d : DihedralGroup p, z * f_dih d = f_dih d * z := by
          rintro (i | i)
          · exact hza_pow i.val
          · change z * (b * a ^ i.val) = (b * a ^ i.val) * z
            calc z * (b * a ^ i.val) = (z * b) * a ^ i.val := by rw [mul_assoc]
              _ = (b * z) * a ^ i.val := by rw [hzb]
              _ = b * (z * a ^ i.val) := by rw [mul_assoc]
              _ = b * (a ^ i.val * z) := by rw [hza_pow]
              _ = (b * a ^ i.val) * z := by rw [mul_assoc]
        -- Build the combined map fourP_V p → G: (j, d) ↦ z^j.val * f_dih(d)
        let f_fn : fourP_V p → G := fun ⟨j, d⟩ => z ^ (Multiplicative.toAdd j).val * f_dih d
        have hz_comm_f_dih : ∀ (k : ℕ) (d : DihedralGroup p),
            z ^ k * f_dih d = f_dih d * z ^ k := by
          intro k d; induction k with
          | zero => simp
          | succ n ih =>
            calc z ^ (n + 1) * f_dih d = z ^ n * z * f_dih d := by rw [pow_succ]
              _ = z ^ n * (z * f_dih d) := by rw [mul_assoc]
              _ = z ^ n * (f_dih d * z) := by rw [hz_comm_dih]
              _ = z ^ n * f_dih d * z := by rw [mul_assoc]
              _ = f_dih d * z ^ n * z := by rw [ih]
              _ = f_dih d * (z ^ n * z) := by rw [mul_assoc]
              _ = f_dih d * z ^ (n + 1) := by rw [← pow_succ]
        have hf_mul : ∀ x y, f_fn (x * y) = f_fn x * f_fn y := by
          intro ⟨j₁, d₁⟩ ⟨j₂, d₂⟩
          change z ^ (Multiplicative.toAdd (j₁ * j₂)).val * f_dih (d₁ * d₂) =
            (z ^ (Multiplicative.toAdd j₁).val * f_dih d₁) *
            (z ^ (Multiplicative.toAdd j₂).val * f_dih d₂)
          rw [f_dih.map_mul d₁ d₂]
          have hz_pow_eq : z ^ (Multiplicative.toAdd (j₁ * j₂)).val =
              z ^ ((Multiplicative.toAdd j₁).val + (Multiplicative.toAdd j₂).val) := by
            apply pow_eq_pow_iff_modEq.mpr
            have hz_ord : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz_sq
            apply Nat.ModEq.of_dvd hz_ord
            rw [toAdd_mul, ZMod.val_add]; exact Nat.mod_modEq _ _
          rw [hz_pow_eq, pow_add]
          calc z ^ (Multiplicative.toAdd j₁).val * z ^ (Multiplicative.toAdd j₂).val *
              (f_dih d₁ * f_dih d₂)
            = z ^ (Multiplicative.toAdd j₁).val *
              (z ^ (Multiplicative.toAdd j₂).val * (f_dih d₁ * f_dih d₂)) := by
                rw [mul_assoc]
            _ = z ^ (Multiplicative.toAdd j₁).val *
              (z ^ (Multiplicative.toAdd j₂).val * f_dih d₁ * f_dih d₂) := by
                rw [mul_assoc]
            _ = z ^ (Multiplicative.toAdd j₁).val *
              (f_dih d₁ * z ^ (Multiplicative.toAdd j₂).val * f_dih d₂) := by
                rw [hz_comm_f_dih _ d₁]
            _ = z ^ (Multiplicative.toAdd j₁).val *
              (f_dih d₁ * (z ^ (Multiplicative.toAdd j₂).val * f_dih d₂)) := by
                rw [mul_assoc]
            _ = (z ^ (Multiplicative.toAdd j₁).val * f_dih d₁) *
              (z ^ (Multiplicative.toAdd j₂).val * f_dih d₂) := by
                rw [← mul_assoc]
        let f : fourP_V p →* G := MonoidHom.mk' f_fn hf_mul
        haveI : Fintype G := Fintype.ofFinite G
        -- Key semidirect product facts (computed once, avoiding simp timeouts)
        have ez_eq : e z = SemidirectProduct.inr h_triv := by
          simp only [hz_def, MulEquiv.apply_symm_apply]
        have ea_eq : e a = SemidirectProduct.inl n₀ := by
          simp only [ha_def, MulEquiv.apply_symm_apply]
        have eb_eq : e b = SemidirectProduct.inr h_inv := by
          simp only [hb_def, MulEquiv.apply_symm_apply]
        have hinj : Function.Injective f := by
          rw [injective_iff_map_eq_one]
          intro ⟨j, d⟩ hx
          change z ^ (Multiplicative.toAdd j).val * f_dih d = 1 at hx
          have hx' : e (z ^ (Multiplicative.toAdd j).val * f_dih d) = 1 := by
            rw [hx, map_one]
          rw [map_mul] at hx'
          -- Extract the right component
          have hright := congrArg SemidirectProduct.right hx'
          rw [SemidirectProduct.one_right] at hright
          -- e(z^k).right = h_triv^k
          have hezr : (e (z ^ (Multiplicative.toAdd j).val)).right =
              h_triv ^ (Multiplicative.toAdd j).val := by
            rw [map_pow, ez_eq, ← map_pow, SemidirectProduct.right_inr]
          rw [SemidirectProduct.mul_right] at hright
          rw [hezr] at hright
          rcases d with (i | i)
          · -- d = r i: e(a^i.val).right = 1
            have hefr : (e (f_dih (DihedralGroup.r i))).right = 1 := by
              change (e (a ^ i.val)).right = 1
              rw [map_pow, ea_eq, ← map_pow, SemidirectProduct.right_inl]
            rw [hefr, mul_one] at hright
            have hjv : (Multiplicative.toAdd j).val = 0 := by
              by_contra hjv_ne
              have hjv_lt : (Multiplicative.toAdd j).val < 2 := ZMod.val_lt _
              have hjv1 : (Multiplicative.toAdd j).val = 1 := by omega
              rw [hjv1, pow_one] at hright
              exact h_triv_ne_1 hright
            rw [hjv] at hx; simp only [pow_zero, one_mul] at hx
            change a ^ i.val = 1 at hx
            have hi0 : i = 0 := by
              rw [← ZMod.val_eq_zero]
              have h_dvd : orderOf a ∣ i.val := orderOf_dvd_of_pow_eq_one hx
              rw [ha_ord] at h_dvd
              exact Nat.eq_zero_of_dvd_of_lt h_dvd (ZMod.val_lt i)
            ext
            · change j = 1
              have hj_zero : Multiplicative.toAdd j = (0 : ZMod 2) := by
                rwa [← ZMod.val_eq_zero]
              change j = Multiplicative.ofAdd 0
              rw [← hj_zero, ofAdd_toAdd]
            · rw [hi0]; exact DihedralGroup.one_def.symm
          · -- d = sr i: e(b * a^i.val).right = h_inv
            have hefr : (e (f_dih (DihedralGroup.sr i))).right = h_inv := by
              change (e (b * a ^ i.val)).right = h_inv
              rw [map_mul, map_pow, eb_eq, ea_eq, ← map_pow,
                SemidirectProduct.mul_right, SemidirectProduct.right_inr,
                SemidirectProduct.right_inl, mul_one]
            rw [hefr] at hright
            exfalso
            have h_inv_eq : h_inv = (h_triv ^ (Multiplicative.toAdd j).val)⁻¹ := by
              have := mul_left_cancel (a := h_triv ^ (Multiplicative.toAdd j).val)
                (b := h_inv) (c := (h_triv ^ (Multiplicative.toAdd j).val)⁻¹)
                (by rw [hright, mul_inv_cancel])
              exact this
            have hφ_hinv_1 : φ h_inv = 1 := by
              rw [h_inv_eq, map_inv, map_pow, hφ_triv]; simp
            have h1 : n₀ = n₀⁻¹ := by
              have := hφ_inv n₀; rw [hφ_hinv_1] at this; simpa using this
            have h_n₀_sq : n₀ ^ 2 = 1 := by
              rw [sq]; conv_lhs => lhs; rw [h1]
              exact inv_mul_cancel n₀
            have h_ord_dvd : orderOf n₀ ∣ 2 := orderOf_dvd_of_pow_eq_one h_n₀_sq
            rw [hn₀_ord] at h_ord_dvd
            exact absurd (Nat.le_of_dvd (by norm_num) h_ord_dvd) (by omega)
        -- f bijective by cardinality
        have hbij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hinj, by
              rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
                card_fourP_V, hG]⟩
        right; right; right; right
        exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

/-- `IsClassif` packaging for `p ≡ 1 [MOD 4]`. -/
theorem fourP_isClassif_mod1 {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (c : (ZMod p)ˣ) (hcsq : c ^ 2 = -1) :
    IsClassif (4 * p) (rep5 (fourP_I p) (fourP_II p) (fourP_III p)
      (fourP_IV p c (by rw [show (4 : ℕ) = 2 * 2 from by ring, pow_mul, hcsq, neg_one_sq]))
      (fourP_V p)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  have hp2 : p ≠ 2 := by
    intro h; rw [h] at hmod; norm_num at hmod
  have hp1 : 2 < p := by
    have := hp.two_le; omega
  have h_neg1_ne_one : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have h_eq_mod : (-1 : ZMod p) = (1 : ZMod p) := by
      simpa using congrArg Units.val h
    have h2 : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = (1 : ZMod p) - (-1 : ZMod p) := by ring
        _ = (1 : ZMod p) - (1 : ZMod p) := by rw [h_eq_mod]
        _ = 0 := by ring
    have hp_dvd_2 : p ∣ 2 := ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
    have h_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_dvd_2
    have := hp.two_le
    omega
  let hc : c ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from by ring, pow_mul, hcsq, neg_one_sq]
  have hc1 : c ≠ 1 := by
    intro hc1
    rw [hc1, one_pow] at hcsq
    exact h_neg1_ne_one hcsq.symm
  have hcne : c ≠ -1 := by
    intro hcne
    rw [hcne, show ((-1 : (ZMod p)ˣ) ^ 2) = (1 : (ZMod p)ˣ) by simp] at hcsq
    exact h_neg1_ne_one hcsq.symm
  let hcomplete1 : ∀ (G : Type) [Group G], Nat.card G = 4 * p → Nonempty (G ≃* fourP_I p) ∨
      Nonempty (G ≃* fourP_II p) ∨ Nonempty (G ≃* fourP_III p) ∨
      Nonempty (G ≃* fourP_IV p c hc) ∨ Nonempty (G ≃* fourP_V p) := by
    intro G _ hG
    haveI : Finite G := Nat.finite_of_card_ne_zero (by
      rw [hG]; exact mul_ne_zero (by norm_num) hp.pos.ne')
    exact fourP_classification_mod1 hp hmod c hcsq hG
  exact isClassif_five (fourP_I p) (fourP_II p) (fourP_III p)
    (fourP_IV p c hc) (fourP_V p)
    (card_fourP_I (p := p)) (card_fourP_II (p := p)) (card_fourP_III (p := p) hp2)
    (card_fourP_IV (p := p) c hc) (card_fourP_V (p := p))
    hcomplete1
    (fourP_I_ne_II (p := p) hp2) (fourP_I_ne_III (p := p) hp2)
    (fourP_I_ne_IV (p := p) c hc hc1) (fourP_I_ne_V (p := p) hp1)
    (fourP_II_ne_III (p := p) hp2) (fourP_II_ne_IV (p := p) c hc hc1) (fourP_II_ne_V (p := p) hp1)
    (fourP_III_ne_IV (p := p) c hc hcne)
    (fourP_III_ne_V (p := p) hp2) (fourP_IV_ne_V (p := p) c hc hc1 hp2)

end Smallgroups.UsefulTheorems

end


section

/- Original module Smallgroups.Classifications.Classifications_71_to_80.Order76 -/
/-
Copyright (c) 2026 Smallgroups contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smallgroups contributors
-/



/-!
# Classification of groups of order 76

`76 = 4 · 19`, so there are exactly **four** groups of order `76` up to isomorphism:
the cyclic group `ℤ/76`, `ℤ/2 × ℤ/38`, `ℤ/19 ⋊_{-1} ℤ/4`, and `ℤ/2 × D₃₈`.
This is the `p = 19` (p ≡ 3 mod 4) instance of the order-`4p` classification in
`Smallgroups.UsefulTheorems.Order4P`.
-/

namespace Smallgroups.Classifications.Order76

open Smallgroups.UsefulTheorems

/-- `ℤ/76`. -/
abbrev RA : Type := fourP_I 19
/-- `ℤ/2 × ℤ/38`. -/
abbrev RB : Type := fourP_II 19
/-- `ℤ/19 ⋊_{-1} ℤ/4`. -/
abbrev RC : Type := fourP_III 19
/-- `ℤ/2 × D₃₈`. -/
abbrev RD : Type := fourP_V 19

variable {G : Type*} [Group G]

/-- **(1) Exhaustiveness.** Every group of order `76` is isomorphic to one of the four groups. -/
theorem classification (h : Nat.card G = 76) :
    Nonempty (G ≃* RA) ∨ Nonempty (G ≃* RB) ∨ Nonempty (G ≃* RC) ∨
    Nonempty (G ≃* RD) := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  simpa [RA, RB, RC, RD, show (4 : ℕ) * 19 = 76 by norm_num] using
    fourP_classification_mod3 (by norm_num : Nat.Prime 19) (by omega)
      (by norm_num : 19 % 4 = 3) (h.trans (by norm_num))

private theorem sg_Order76_classif_bundle : IsClassif 76 (rep4 RA RB RC RD) := by
  simpa [RA, RB, RC, RD, show (4 : ℕ) * 19 = 76 by norm_num] using
    fourP_isClassif_mod3 (by norm_num : Nat.Prime 19) (by omega)
      (by norm_num : 19 % 4 = 3)

/-- **(2) Distinctness.** The four groups are pairwise non-isomorphic. -/
theorem distinct : ∀ i j, Nonempty (rep4 RA RB RC RD i ≃* rep4 RA RB RC RD j) → i = j :=
  sg_Order76_classif_bundle.distinct

/-- **(3) Counting.** The four groups are a complete, non-redundant list of
representatives of the groups of order `76`. -/
theorem isClassif : IsClassif 76 (rep4 RA RB RC RD) := sg_Order76_classif_bundle

/-- **The number of isomorphism classes of groups of order `76` is exactly `4`.** -/
theorem numIsoClasses_eq {k : ℕ} {rep : Fin k → Type} [∀ i, Group (rep i)]
    (h : IsClassif 76 rep) : k = 4 :=
  (isClassif.card_unique h).symm

end Smallgroups.Classifications.Order76

end

namespace A373650

open OMA.S_oeis_a373650

private def composeIso {A B C : Type} {a : Mul A} {b : Mul B} {c : Mul C}
    (e : @MulEquiv A B a b) (f : @MulEquiv B C b c) : @MulEquiv A C a c :=
  @MulEquiv.trans A B C a b c e f

private def reverseIso {A B : Type} {a : Mul A} {b : Mul B}
    (e : @MulEquiv A B a b) : @MulEquiv B A b a := @MulEquiv.symm A B a b e

/-- A complete family of pairwise nonisomorphic groups counts the quotient
of group structures on `Fin N` used in the A373650 statement. -/
theorem numGroups_of_classification {N k : ℕ} (hN : 0<N) (rep : Fin k → Type)
    [∀i,Group (rep i)] (hcard : ∀i,Nat.card (rep i)=N)
    (complete : ∀(G : Type) [Group G],Nat.card G=N → ∃i,Nonempty (G ≃* rep i))
    (distinct : ∀i j, Nonempty (rep i ≃* rep j) → i=j) : numGroups N=k := by
  classical
  let _ (i : Fin k) : Finite (rep i) := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  let _ (i : Fin k) : Fintype (rep i) := Fintype.ofFinite _
  let e (i : Fin k) : Fin N ≃ rep i := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,←Nat.card_eq_fintype_card,hcard])
  let g (i : Fin k) : Group (Fin N) := (e i).group
  let iso (i : Fin k) : @MulEquiv (Fin N) (rep i) (g i).toMul inferInstance := (e i).mulEquiv
  let q (i : Fin k) : Quotient (groupIsoSetoid N) := Quotient.mk _ (g i)
  have hi : Function.Injective q := by
    intro i j h
    have hr : Nonempty (@MulEquiv (Fin N) (Fin N) (g i).toMul (g j).toMul) := Quotient.exact h
    exact distinct i j ⟨composeIso (composeIso (reverseIso (iso i)) (Classical.choice hr)) (iso j)⟩
  have hs : Function.Surjective q := by
    intro v
    refine Quotient.inductionOn v ?_
    intro h
    obtain ⟨i,he⟩ := @complete (Fin N) h (by simp)
    refine ⟨i,Quotient.sound ?_⟩
    change Nonempty (@MulEquiv (Fin N) (Fin N) (g i).toMul h.toMul)
    exact ⟨composeIso (iso i) (reverseIso (Classical.choice he))⟩
  exact (Nat.card_congr (Equiv.ofBijective q ⟨hi,hs⟩)).symm.trans (Nat.card_fin k)

end A373650

#print axioms A373650.numGroups_of_classification

namespace A373650

open OMA.S_oeis_a373650 Smallgroups.UsefulTheorems Smallgroups.Classifications

private theorem counted {N k : ℕ} {rep : Fin k → Type} [∀i,Group (rep i)]
    (hN : 0<N) (h : IsClassif N rep) : numGroups N=k :=
  numGroups_of_classification hN rep h.card h.complete h.distinct

/-- The four orders after 72 have exactly one, two, three and four isomorphism classes. -/
theorem firstTerm : isTerm 72 := by
  exact ⟨counted (by decide) Order73.isClassif, counted (by decide) Order74.isClassif,
      counted (by decide) Order75.isClassif, counted (by decide) Order76.isClassif⟩

/-- The first term and the prime 37 refute the all-primes residue conjecture. -/
theorem refutation : ¬ (∀ k p : ℕ, isTerm k → p.Prime → 3 < p → k % p ≠ p-2) := by
  intro h
  exact (h 72 37 firstTerm (by decide) (by decide)) (by decide)

end A373650

#print axioms A373650.firstTerm
#print axioms A373650.refutation
