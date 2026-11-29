import Mathlib

/-! Integer estimates for the semiprime case of the Erdős–Surányi
interval-product problem. A piece with s small support primes and t large
ones contains at most s*t+s*(s+1)/2 semiprimes. The estimates account for
edge cuts between pieces, singleton vertices, and the exact integer inverse
of this capacity. -/

namespace Erdos708Semiprimes

def capacity (s t : ℕ) := s*t+s*(s+1)/2

theorem capacity_bound (s t : ℕ) :
    24 * capacity s t ≤ (2*(2*s+t)+1)^2 := by
  unfold capacity
  have h := Nat.div_mul_le_self (s*(s+1)) 2
  nlinarith only [h, sq_nonneg ((2*s:ℤ)-(2*t:ℤ)-1)]

/-- At fixed cost k=2s+t, rounding the continuous optimizer gives the
exact integer capacity. -/
theorem optimal_capacity (k : ℕ) :
    let s := (k+1)/3
    let t := k-2*s
    2*s+t=k ∧ 24*capacity s t ≤ (2*k+1)^2 ∧
      (2*k+1)^2 < 24*(capacity s t+1) := by
  let m := k/3
  have rem : k=3*m ∨ k=3*m+1 ∨ k=3*m+2 := by dsimp [m]; omega
  rcases rem with h|h|h
  all_goals
    rw [h]
    dsimp
  · have hs : (3*m+1)/3=m := by omega
    have ht : 3*m-2*m=m := by omega
    rw [hs,ht]
    unfold capacity
    have he : m*(m+1)%2=0 := by
      exact Nat.mod_eq_zero_of_dvd (Nat.two_dvd_mul_add_one _)
    have hd := Nat.mod_add_div (m*(m+1)) 2
    rw [he] at hd
    constructor
    · omega
    · constructor <;> nlinarith
  · have hs : (3*m+1+1)/3=m := by omega
    have ht : 3*m+1-2*m=m+1 := by omega
    rw [hs,ht]
    unfold capacity
    have he : m*(m+1)%2=0 := by
      exact Nat.mod_eq_zero_of_dvd (Nat.two_dvd_mul_add_one _)
    have hd := Nat.mod_add_div (m*(m+1)) 2
    rw [he] at hd
    constructor
    · omega
    · constructor <;> nlinarith
  · have hs : (3*m+2+1)/3=m+1 := by omega
    have ht : 3*m+2-2*(m+1)=m := by omega
    rw [hs,ht]
    unfold capacity
    have he : (m+1)*(m+1+1)%2=0 := by
      exact Nat.mod_eq_zero_of_dvd (Nat.two_dvd_mul_add_one _)
    have hd := Nat.mod_add_div ((m+1)*(m+1+1)) 2
    rw [he] at hd
    constructor
    · omega
    · constructor <;> nlinarith

private theorem combine {a b e f : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (he : 24*e ≤ (2*a+3)^2) (hf : 24*f ≤ (2*b+3)^2) :
    24*(e+f) ≤ (2*(a+b)+3)^2 := by
  have hab : 2*2 ≤ a*b := Nat.mul_le_mul ha hb
  nlinarith

/-- Combining pieces with three edge-disjoint spanning trees adds their savings. -/
theorem merge_pieces (ps : List (ℕ × ℕ)) {a e : ℕ} (ha : 2 ≤ a)
    (he : 24*e ≤ (2*a+3)^2)
    (hp : ∀ p∈ps, 2≤p.1 ∧ 24*p.2 ≤ (2*p.1+3)^2) :
    24*(e + (ps.map Prod.snd).sum) ≤ (2*(a+(ps.map Prod.fst).sum)+3)^2 := by
  induction ps generalizing a e with
  | nil => simpa using he
  | cons p ps ih =>
    have hb := hp p (by simp)
    have h := ih (a:=a+p.1) (e:=e+p.2) (by omega) (combine ha hb.1 he hb.2)
      (fun x hx => hp x (by simp [hx]))
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using h

theorem all_piece_capacity (ps : List (ℕ × ℕ))
    (hp : ∀ p∈ps, 2≤p.1 ∧ 24*p.2 ≤ (2*p.1+3)^2) :
    24*(ps.map Prod.snd).sum ≤ (2*(ps.map Prod.fst).sum+3)^2 := by
  cases ps with
  | nil => decide
  | cons p ps =>
    have h := hp p (by simp)
    exact merge_pieces ps h.1 h.2 (fun x hx => hp x (by simp [hx]))

/-- Each additional forest edge pays for up to three crossing products.
Each isolated loop pays for itself. Once there are 43 inputs the discrete
capacity of the guaranteed saving controls all products. -/
theorem total_capacity {n a e cross loops saved : ℕ} (hn : 43 ≤ n)
    (hp : 24*e ≤ (2*a+3)^2) (inputs : n ≤ e+3*cross+loops)
    (saving : a+cross+loops ≤ saved) : 24*n ≤ (2*saved+3)^2 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le saving
  by_cases hs : 15 ≤ saved
  · have hu : 15 ≤ saved+a := by omega
    have m := Nat.mul_le_mul_left (cross+loops+k) hu
    rw [hk] at m ⊢
    nlinarith
  · have ha : a ≤ 15 := by omega
    have ma := Nat.mul_le_mul_left a ha
    have hsmall : 72*saved ≤ 72*14 := Nat.mul_le_mul_left _ (by omega)
    rw [hk] at hsmall
    nlinarith

def requiredCost (n : ℕ) : ℕ :=
  Nat.find (show ∃ k : ℕ, 24*n ≤ (2*k+1)^2 from ⟨12*n,by nlinarith⟩)

theorem optimal_parameters (n : ℕ) (hn : 2 ≤ n) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ 2*s+t=requiredCost n ∧ n≤capacity s t := by
  let k := requiredCost n
  have h : 24*n ≤ (2*k+1)^2 := by
    dsimp only [k,requiredCost]
    exact Nat.find_spec (p:=fun z => 24*n ≤ (2*z+1)^2) _
  have hk : 3 ≤ k := by
    by_contra! hlt
    have hs := Nat.pow_le_pow_left (show 2*k+1 ≤ 5 by omega) 2
    omega
  obtain ⟨he,_,hub⟩ := optimal_capacity k
  exact ⟨(k+1)/3,k-2*((k+1)/3),by omega,by omega,he,by omega⟩

/-- A saving of u sites satisfying the capacity inequality matches the
two-group lower construction. -/
theorem saving_matches_lower {n u : ℕ} (h : 24*n ≤ (2*u+3)^2) :
    requiredCost n ≤ u+1 := by
  apply Nat.find_min'
  simpa only [show 2*(u+1)+1=2*u+3 by omega] using h

end Erdos708Semiprimes

#print axioms Erdos708Semiprimes.optimal_parameters
#print axioms Erdos708Semiprimes.merge_pieces
#print axioms Erdos708Semiprimes.total_capacity
#print axioms Erdos708Semiprimes.all_piece_capacity
#print axioms Erdos708Semiprimes.saving_matches_lower
