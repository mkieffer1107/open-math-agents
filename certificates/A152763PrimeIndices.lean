import OMAReductions.R_oeis_a152763_R1

namespace CatalanPrimeIndices
open Finset

/-- A prime divisor q of a divisor count forces an exponent of at least q-1. -/
lemma forced_exponent (m q : ℕ) (hm : m ≠ 0) (hq : q.Prime) (hd : q ∣ m.divisors.card) :
    ∃ p ∈ m.primeFactors, p^(q-1) ≤ m := by
  rw [OMA.R_oeis_a152763_R1.cardinal_on m hm m.primeFactors (by rfl)] at hd
  have find (s : Finset ℕ) (dv : q ∣ ∏ p ∈ s, (m.factorization p+1)) :
      ∃ p ∈ s, q ∣ m.factorization p+1 := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty] at dv; exact False.elim (hq.not_dvd_one dv)
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp] at dv
      rcases hq.dvd_mul.mp dv with a | b
      · exact ⟨p,Finset.mem_insert_self _ _,a⟩
      · obtain ⟨r,hr,dr⟩ := ih b
        exact ⟨r,Finset.mem_insert_of_mem hr,dr⟩
  obtain ⟨p,hp,dv⟩ := find _ hd
  have prime := Nat.prime_of_mem_primeFactors hp
  have le := Nat.le_of_dvd (Nat.succ_pos _) dv
  have pw := (prime.pow_dvd_iff_le_factorization hm (k := q-1)).mpr (by omega)
  exact ⟨p,hp,Nat.le_of_dvd (Nat.pos_of_ne_zero hm) pw⟩

lemma exponential_bound (c B start q : ℕ) (pos : 0<start) (le : start≤q)
    (base : 2^(c*start+1) ≤ B^(start-1)) (step : 2^c≤B) :
    2^(c*q+1) ≤ B^(q-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  calc
    _ = 2^(c*start+1)*(2^c)^t := by rw [←pow_mul, ←pow_add]; congr 1; ring
    _ ≤ B^(start-1)*B^t := Nat.mul_le_mul base (Nat.pow_le_pow_left step t)
    _ = _ := by rw [←pow_add]; congr 1; omega

lemma min_five (k p : ℕ) (hk : 3≤k) (ip : p ∈ (2^(k+1)-3).primeFactors) : 5≤p := by
  obtain ⟨pp,dm,_⟩ := Nat.mem_primeFactors.mp ip
  have size : 2^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have n2 : p≠2 := by rintro rfl; rw [pow_succ] at dm; omega
  have n3 : p≠3 := by
    rintro rfl
    have h := dvd_add dm (dvd_refl 3)
    rw [Nat.sub_add_cancel (by rw [pow_succ]; omega)] at h
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  by_contra! lt
  interval_cases p <;> norm_num at *

/-- The progression k=4t avoids every odd prime below 19. -/
lemma min_nineteen (t p : ℕ) (ht : 0<t) (ip : p ∈ (2^(4*t+1)-3).primeFactors) : 19≤p := by
  have lo := min_five (4*t) p (by omega) ip
  have prime := Nat.prime_of_mem_primeFactors ip
  by_contra! hi
  have cert : 16^30 ≡ 1 [MOD p] ∧ ∀ r : Fin 30, (2*16^r.val)%p ≠ 3%p := by
    interval_cases p <;> first | decide +kernel | norm_num at prime
  have period : 2*16^t ≡ 2*16^(t%30) [MOD p] := by
    have h := ((cert.1.pow (t/30)).mul_right (16^(t%30))).mul_left 2
    simpa only [←pow_mul, ←pow_add, Nat.div_add_mod, one_pow, one_mul] using h
  have eq : 2^(4*t+1)=2*16^t := by rw [pow_add, pow_mul]; ring
  have pos : 16 ≤ 16^t := le_trans (by decide : 16 ≤ 16^1) (Nat.pow_le_pow_right (by decide) ht)
  have dv := Nat.dvd_of_mem_primeFactors ip
  rw [eq] at dv
  have h := (Nat.modEq_iff_dvd' (by omega : 3≤2*16^t)).mpr dv
  exact cert.2 ⟨t%30,Nat.mod_lt _ (by decide)⟩ (period.symm.trans h.symm)

theorem twice_prime (q : ℕ) (hq : q.Prime) (lo : 11≤q) :
    (2^(2*q+1)-3).divisors.card ≠ 2*q := by
  intro eq
  have size : 2^3 ≤ 2^(2*q+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have dvd : q ∣ (2^(2*q+1)-3).divisors.card := by rw [eq]; exact dvd_mul_left _ _
  obtain ⟨p,ip,hp⟩ := forced_exponent _ q (by omega) hq dvd
  have ge := min_five (2*q) p (by omega) ip
  have growth := exponential_bound 2 5 11 q (by decide) lo (by decide) (by decide)
  have bound := Nat.pow_le_pow_left ge (q-1)
  omega

theorem four_times_prime (q : ℕ) (hq : q.Prime) (lo : 23≤q) :
    (2^(4*q+1)-3).divisors.card ≠ 4*q := by
  intro eq
  have size : 2^3 ≤ 2^(4*q+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have dvd : q ∣ (2^(4*q+1)-3).divisors.card := by rw [eq]; exact dvd_mul_left _ _
  obtain ⟨p,ip,hp⟩ := forced_exponent _ q (by omega) hq dvd
  have ge := min_nineteen q p (by omega) ip
  have growth := exponential_bound 4 19 23 q (by decide) lo (by decide) (by decide)
  have bound := Nat.pow_le_pow_left ge (q-1)
  omega

end CatalanPrimeIndices
