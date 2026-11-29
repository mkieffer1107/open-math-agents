import Mathlib

/-! Integer capacities of two-tree pieces with no three-tree subgraph in
the semiprime interval-product problem. -/
namespace Erdos708Small

def capacityTable : List Nat :=
  [0,0,0,6,8,10,12,14,16,19,22,25,28,31,34]

/-- For a piece with saved sites S, v vertices, s small bases, L loops and
h loopless small vertices of degree at least three, upper-bound its inputs.
Zero represents an infeasible tuple. -/
def pieceBound (S v s L h : Nat) : Nat :=
  let a := h + L
  let e := min (3*(v-1)-1) (min (v*(v-1)/2)
    (min (a*(v-s) + a*(a-1)/2 + 2*(s-a)) (3*S-L-s-a)))
  if v < 4 ∨ 2*(v-1+L)+h > 2*S ∨ e < 2*(v-1) then 0 else e+L

def checkAt (S : Nat) : Bool :=
  (List.range (S+2)).all fun v =>
    (List.range (v+1)).all fun s =>
      (List.range (s+1)).all fun L =>
        (List.range (s-L+1)).all fun h =>
          decide (pieceBound S v s L h ≤ capacityTable[S]!)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finiteCheck : (List.range 15).all checkAt = true := by decide +kernel

theorem piece_table {S v s L h : Nat} (hS : S ≤ 14) (hv : v ≤ S+1)
    (hs : s ≤ v) (hL : L ≤ s) (hh : h ≤ s-L) :
    pieceBound S v s L h ≤ capacityTable[S]! := by
  have H := List.all_eq_true.mp finiteCheck S (List.mem_range.mpr (by omega))
  unfold checkAt at H
  have H1 := List.all_eq_true.mp H v (List.mem_range.mpr (by omega))
  have H2 := List.all_eq_true.mp H1 s (List.mem_range.mpr (by omega))
  have H3 := List.all_eq_true.mp H2 L (List.mem_range.mpr (by omega))
  have H4 := List.all_eq_true.mp H3 h (List.mem_range.mpr (by omega))
  exact of_decide_eq_true H4

end Erdos708Small
#print axioms Erdos708Small.piece_table
