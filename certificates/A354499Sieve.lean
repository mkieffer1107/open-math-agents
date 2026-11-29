import OMAStatements.S_oeis_a354499

namespace OddSquareRun

/-- The first `L` odd integers contain a representative of every square mod `p`
when `p` is odd and `p < 2*L`. The residue zero is represented by `p`. -/
lemma prefix_represents_squares {p L : ℕ} (ho : Odd p) (hL : p < 2 * L)
    (x : ZMod p) : ∃ k < L, ((2 * k + 1 : ℕ) : ZMod p) ^ 2 = x ^ 2 := by
  have hp : 0 < p := ho.pos
  let _ : NeZero p := ⟨hp.ne'⟩
  have hx := x.val_lt
  obtain ⟨b, hb⟩ := ho
  by_cases h : x.val % 2 = 1
  · refine ⟨x.val / 2, by omega, ?_⟩
    rw [show 2 * (x.val / 2) + 1 = x.val by omega, ZMod.natCast_zmod_val]
  · refine ⟨(p - x.val) / 2, by omega, ?_⟩
    rw [show 2 * ((p - x.val) / 2) + 1 = p - x.val by omega,
      Nat.cast_sub hx.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring

/-- Exact local obstruction to a prime run. -/
theorem prefix_divisor_iff_square {p L : ℕ} (ho : Odd p) (hL : p < 2 * L) (n : ℕ) :
    (∃ k < L, p ∣ (2 * k + 1) ^ 2 + 2 * n) ↔ IsSquare (-(2 * n : ZMod p)) := by
  constructor
  · rintro ⟨k, _, hk⟩
    refine ⟨(2 * k + 1 : ℕ), ?_⟩
    have hh := (ZMod.natCast_eq_zero_iff _ p).mpr hk
    push_cast at hh ⊢
    linear_combination -hh
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk, h⟩ := prefix_represents_squares ho hL x
    refine ⟨k, hk, (ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
    push_cast at h ⊢
    linear_combination h - hx

/-- A prime run beyond the small primes forces quadratic nonresidues at all of them. -/
theorem nonsquare_of_prime_prefix {p L n : ℕ} (hp : p.Prime) (ho : Odd p)
    (hL : p < 2 * L) (hn : p ≤ 2 * n)
    (hprime : ∀ k < L, ((2 * k + 1) ^ 2 + 2 * n).Prime) :
    ¬ IsSquare (-(2 * n : ZMod p)) := by
  intro hs
  obtain ⟨k, hk, hd⟩ := (prefix_divisor_iff_square ho hL n).mpr hs
  have hpos : 0 < (2 * k + 1) ^ 2 := by positivity
  have hlt : p < (2 * k + 1) ^ 2 + 2 * n := by omega
  exact (Nat.prime_def_lt'.mp (hprime k hk)).2 p hp.two_le hlt hd

/-- Every counterexample with `n ≥ 19` must pass every odd prime up to 37. -/
theorem nonsquares_of_record {n p : ℕ} (hn : 19 ≤ n) (hrecord : 18 < OMA.S_oeis_a354499.a n)
    (hp : p.Prime) (hodd : Odd p) (hsmall : p ≤ 37) : ¬ IsSquare (-(2 * n : ZMod p)) := by
  apply nonsquare_of_prime_prefix (L := 19) hp hodd (by omega) (by omega)
  intro k hk
  by_contra hcomp
  have hle : OMA.S_oeis_a354499.a n ≤ k := Nat.sInf_le hcomp
  omega

/-- The numerator and denominator of the sieve density before cancellation.
The Chinese remainder theorem makes the local residue choices independent. -/
theorem local_class_counts :
    let primes : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37}
    (∏ p ∈ primes, ((Finset.range p).filter (fun n => ∀ r ∈ Finset.range p,
      (r ^ 2 + 2 * n) % p ≠ 0)).card) = 538876800 ∧
    (∏ p ∈ primes, p) = 3710369067405 := by decide +kernel

end OddSquareRun

#print axioms OddSquareRun.nonsquares_of_record
#print axioms OddSquareRun.local_class_counts
