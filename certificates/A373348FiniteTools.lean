import Mathlib

/-! Exact integer certificate tools for the semiprime digit condition in OEIS A373348. -/

namespace SemiprimeBounds

private lemma positive_block {q d n t : ℕ} (ht : 0 < t) (h : q ≤ n*t) :
    (n+d)*q^t ≤ n*(q+d)^t := by
  have bern := pow_add_mul_le_add_pow (a:=q) (b:=d) (Nat.zero_le _) (Nat.zero_le _) t
  have h1 := Nat.mul_le_mul_right (q^(t-1)*d) h
  have h2 := Nat.mul_le_mul_left n bern
  have e : q^(t-1)*q = q^t := by rw [←pow_succ, Nat.sub_add_cancel ht]
  have h3 : d*q^t ≤ n*t*(q^(t-1)*d) := by simpa only [←e, mul_comm, mul_left_comm, mul_assoc] using h1
  nlinarith only [h3,h2]

private lemma difference_upper (a d t : ℕ) :
    (a+d)^(t+1) ≤ a^(t+1) + (t+1)*d*(a+d)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpow := Nat.pow_le_pow_left (Nat.le_add_right a d) (t+1)
    have hm := Nat.mul_le_mul_right (a+d) ih
    have hd := Nat.mul_le_mul_right d hpow
    simp only [pow_succ] at hm hd ⊢
    nlinarith only [hm,hd]

private lemma negative_block {a d n t : ℕ} (ht : 0 < t) (hd : d ≤ n) (hn : n*t ≤ a+d) :
    (n-d)*(a+d)^t ≤ n*a^t := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have h1 := Nat.mul_le_mul_left n (difference_upper a d v)
  have h2 := Nat.mul_le_mul_right (d*(a+d)^v) hn
  have e : (n-d + d)*(a+d)^(v+1) = n*(a+d)^(v+1) := by rw [Nat.sub_add_cancel hd]
  simp only [pow_succ] at h1 e ⊢
  nlinarith only [h1,h2,e]

/-- A bound valid on a block can be raised to r blocks and extended to the desired exponent. -/
private lemma repeat_blocks {x y a b r t s : ℕ} (hb : 0 < b) (h : x*b^t ≤ y*a^t)
    (dir : (b ≤ a ∧ t*r ≤ s) ∨ (a ≤ b ∧ s ≤ t*r)) :
    x^r*b^s ≤ y^r*a^s := by
  have hh := Nat.pow_le_pow_left h r
  rw [mul_pow, mul_pow, ←pow_mul, ←pow_mul] at hh
  rcases dir with ⟨hba,hs⟩ | ⟨hab,hs⟩
  · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hs
    have hh' := Nat.mul_le_mul hh (Nat.pow_le_pow_left hba v)
    simpa only [hv,pow_add,Nat.mul_assoc] using hh'
  · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hs
    rw [hv,pow_add,pow_add] at hh
    have hh' := hh.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab v)))
    rw [←mul_assoc,←mul_assoc] at hh'
    exact Nat.le_of_mul_le_mul_right hh' (pow_pos hb _)

def W (p q : ℕ) := p^(p-1)*q^(q-1)

/-- Certify that a number just below 10^p produces too few digits. -/
theorem lower_cert {p q d n r t : ℕ} (hp : 0 < p) (hq : 0 < q) (he : q+d = 10^p)
    (_hn : 0 < n) (ht : 0 < t) (hb : q ≤ n*t) (hs : t*r ≤ q-1)
    (hc : p^(p-1)*n^r < 10^(p-1)*(n+d)^r) : W p q < 10^(p*q-1) := by
  have h := repeat_blocks hq (positive_block (d:=d) ht hb) (Or.inl ⟨Nat.le_add_right _ _,hs⟩)
  rw [he] at h
  have ha := Nat.mul_lt_mul_of_pos_right hc (pow_pos hq (q-1))
  have hb' := Nat.mul_le_mul_left (10^(p-1)) h
  have hex : p-1+p*(q-1) = p*q-1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    simp only [Nat.succ_sub_one, Nat.mul_succ]; omega
  have hp' : 10^(p-1)*(10^p)^(q-1) = 10^(p*q-1) := by rw [←pow_mul,←pow_add,hex]
  suffices W p q * n^r < 10^(p*q-1)*n^r from Nat.lt_of_mul_lt_mul_right this
  rw [←hp',W]
  nlinarith only [ha,hb']

/-- Certify that a number just below 10^p produces too many digits. -/
theorem upper_cert {p q d n r t : ℕ} (hq : 0 < q) (he : q+d = 10^p)
    (hn : 0 < n) (ht : 0 < t) (hd : d ≤ n) (hb : n*t ≤ q+d) (hs : q-1 ≤ t*r)
    (hc : 10^p*n^r ≤ p^(p-1)*(n-d)^r) : 10^(p*q) ≤ W p q := by
  have h := repeat_blocks (a:=q) (b:=q+d) (show 0 < q+d by omega) (negative_block ht hd hb)
    (Or.inr ⟨Nat.le_add_right _ _,hs⟩)
  rw [he] at h
  have ha := Nat.mul_le_mul_right ((10^p)^(q-1)) hc
  have hh := Nat.mul_le_mul_left (p^(p-1)) h
  have e : (10^p)*(10^p)^(q-1) = 10^(p*q) := by rw [←pow_succ', Nat.sub_add_cancel hq, ←pow_mul]
  suffices 10^(p*q)*n^r ≤ W p q*n^r from Nat.le_of_mul_le_mul_right this (pow_pos hn _)
  rw [←e,W]
  nlinarith only [ha,hh]

/-- Fixed-point lower bound for (a/b)^(2^k). -/
def floorPow (a b S : ℕ) : ℕ → ℕ
  | 0 => a*S/b
  | k+1 => (floorPow a b S k)^2/S

theorem floorPow_bound (a b S k : ℕ) (hS : 0 < S) :
    floorPow a b S k * b^(2^k) ≤ S*a^(2^k) := by
  induction k with
  | zero => simpa [floorPow,mul_comm] using Nat.div_mul_le_self (a*S) b
  | succ k ih =>
    have square := Nat.pow_le_pow_left ih 2
    have div := Nat.div_mul_le_self ((floorPow a b S k)^2) S
    have hmul := Nat.mul_le_mul_right ((b^(2^k))^2) div
    simp only [mul_pow] at square
    change (floorPow a b S k)^2/S * b^(2^(k+1)) ≤ S*a^(2^(k+1))
    rw [pow_succ 2 k,pow_mul,pow_mul]
    suffices (floorPow a b S k)^2/S*(b^(2^k))^2*S ≤ S*(a^(2^k))^2*S from
      Nat.le_of_mul_le_mul_right this hS
    nlinarith only [square,hmul]

theorem certify_lt {a b S k C D : ℕ} (hS : 0 < S) (hb : 0 < b)
    (h : C*S < D*floorPow a b S k) : C*b^(2^k) < D*a^(2^k) := by
  have h1 := Nat.mul_lt_mul_of_pos_right h (pow_pos hb (2^k))
  have h2 := Nat.mul_le_mul_left D (floorPow_bound a b S k hS)
  suffices C*b^(2^k)*S < D*a^(2^k)*S from Nat.lt_of_mul_lt_mul_right this
  nlinarith only [h1,h2]

theorem certify_le {a b S k C D : ℕ} (hS : 0 < S)
    (h : C*S ≤ D*floorPow a b S k) : C*b^(2^k) ≤ D*a^(2^k) := by
  have h1 := Nat.mul_le_mul_right (b^(2^k)) h
  have h2 := Nat.mul_le_mul_left D (floorPow_bound a b S k hS)
  suffices C*b^(2^k)*S ≤ D*a^(2^k)*S from Nat.le_of_mul_le_mul_right this hS
  nlinarith only [h1,h2]

/-- A modular exponent test for proving compositeness with Fermat's theorem. -/
theorem not_prime_fermat (p a : ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    0 < p → a < p → power p ≠ a → ¬ p.Prime := by
  intro power hpos ha hfail hprime
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero]; exact Nat.mod_lt _ hpos
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ hpos
  let _ : Fact p.Prime := ⟨hprime⟩
  have hcast : (power p : ZMod p) = (a : ZMod p) := (cast_power p).trans (ZMod.pow_card _)
  exact hfail (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt ha] using
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast)

/-- All arithmetic premises of the endpoint certificate can be checked on small integers. -/
theorem lower_fixed {p q d n k t S : ℕ} (hp : 0 < p) (hq : 0 < q) (eqn : q+d = 10^p)
    (hn : 0 < n) (ht : 0 < t) (hb : q ≤ n*t) (hs : t*2^k ≤ q-1) (hS : 0 < S)
    (hc : p^(p-1)*S < 10^(p-1)*floorPow (n+d) n S k) : W p q < 10^(p*q-1) :=
  lower_cert hp hq eqn hn ht hb hs (certify_lt hS hn hc)

theorem upper_fixed {p q d n k t S : ℕ} (hq : 0 < q) (eqn : q+d = 10^p)
    (hn : 0 < n) (ht : 0 < t) (hd : d ≤ n) (hb : n*t ≤ q+d) (hs : q-1 ≤ t*2^k) (hS : 0 < S)
    (hc : 10^p*S ≤ p^(p-1)*floorPow (n-d) n S k) : 10^(p*q) ≤ W p q :=
  upper_cert hq eqn hn ht hd hb hs (certify_le hS hc)


def Window (p q : ℕ) : Prop := 10^(p*q-1) ≤ W p q ∧ W p q < 10^(p*q)

/-- A block of t powers gains a factor of two when the base grows by d and td ≥ q. -/
private lemma block_double {q d t : ℕ} (ht : 0 < t) (hd : q ≤ t*d) :
    2 * q^t ≤ (q+d)^t := by
  have b := pow_add_mul_le_add_pow (a:=q) (b:=d) (Nat.zero_le _) (Nat.zero_le _) t
  have e : q^(t-1)*q = q^t := by rw [← pow_succ, Nat.sub_add_cancel ht]
  have h := Nat.mul_le_mul_left (q^(t-1)) hd
  rw [e] at h
  nlinarith only [b, h]

/-- A gap of two units per block yields one doubling per block. -/
private lemma amplified {r q B : ℕ} (hr : 0 < r) (hq : 2*r+2 ≤ q) (hB : q+2*r ≤ B) :
    2^r * q^(q-1) ≤ B^(q-1) := by
  let t := (q-1)/r
  let s := (q-1)%r
  have hs : s < r := Nat.mod_lt _ hr
  have he : s+r*t = q-1 := Nat.mod_add_div (q-1) r
  have htd : q ≤ t*(2*r) := by rw [show t*(2*r) = 2*(r*t) by ring]; omega
  have ht : 0 < t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at htd; omega
  have hb := (block_double ht htd).trans (Nat.pow_le_pow_left hB t)
  have qB : q ≤ B := by omega
  rw [←he, pow_add, pow_add]
  calc
    _ = q^s * (2*q^t)^r := by rw [mul_pow, ←pow_mul, Nat.mul_comm r t]; ring
    _ ≤ B^s * (B^t)^r := Nat.mul_le_mul (Nat.pow_le_pow_left qB s) (Nat.pow_le_pow_left hb r)
    _ = _ := by rw [←pow_mul, Nat.mul_comm r t]

private lemma quadratic_le_three_pow {p : ℕ} (hp : 5 ≤ p) : 2*p^2+2 ≤ 3^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih => rw [pow_succ 3]; nlinarith [Nat.mul_le_mul_left p hp]

private lemma small_q {p q : ℕ} (hp : 5 ≤ p) (hpq : p < q) (hq : q < 2*p^2+2) :
    p^(p-1)*q^(q-1) < 10^(p*q-1) := by
  have hq3 := hq.le.trans (quadratic_le_three_pow hp)
  have hp3 := hpq.le.trans hq3
  have ex : p*(q-1) < p*q-1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    simp only [Nat.succ_sub_one, Nat.mul_succ]; omega
  calc
    _ ≤ (3^p)^(q-1) * (3^p)^(q-1) := Nat.mul_le_mul
      ((Nat.pow_le_pow_left hp3 _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
      (Nat.pow_le_pow_left hq3 _)
    _ = 9^(p*(q-1)) := by rw [← pow_mul, ← mul_pow]; norm_num
    _ ≤ 10^(p*(q-1)) := Nat.pow_le_pow_left (by decide) _
    _ < _ := (Nat.pow_lt_pow_iff_right (by decide)).mpr ex

private lemma coefficient_bound {p : ℕ} (hp : 1 ≤ p) : p^(p-1) < 2^(p^2) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  simp only [Nat.succ_sub_one]
  calc
    _ ≤ (2^i)^i := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=i)) i
    _ = 2^(i*i) := (pow_mul _ _ _).symm
    _ < _ := (Nat.pow_lt_pow_iff_right (by decide)).mpr (by nlinarith)

/-- The polynomial-width lower bound also applies to the small primes from five onwards. -/
theorem lower_location {p q : ℕ} (hp : 5 ≤ p) (hpq : p < q) (h : Window p q) :
    10^p < q + 2*p^2 := by
  have hq : 1 ≤ q := by omega
  by_contra! hlow
  by_cases hsmall : q < 2*p^2+2
  · exact (small_q (by omega) hpq hsmall).not_ge h.1
  have gain := amplified (show 0 < p^2 by positivity) (by omega : 2*p^2+2 ≤ q) hlow
  have hcoef := Nat.mul_lt_mul_of_pos_right (coefficient_bound (show 1 ≤ p by omega))
    (pow_pos (show 0 < q by omega) (q-1))
  have bound := hcoef.trans_le gain
  rw [←pow_mul] at bound
  have hexp : p*(q-1) ≤ p*q-1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    simp only [Nat.succ_sub_one, Nat.mul_succ]; omega
  exact (bound.trans_le (Nat.pow_le_pow_right (by decide) hexp)).not_ge h.1

/-- Between consecutive possible suffixes, the W grows by at least 10^p once 2q ≥ 10^p. -/
private lemma grow {p q : ℕ} (hq : 0 < q) (h : 10^p ≤ 2*q) :
    W p q * 10^p ≤ W p (q+1) := by
  have hb := block_double (q:=q) (d:=1) (t:=q) hq (by simp)
  have h1 := Nat.mul_le_mul_left (q^(q-1)) h
  have hs : q^(q-1)*q = q^q := by rw [←pow_succ, Nat.sub_add_cancel hq]
  have hh : q^(q-1) * 10^p ≤ (q+1)^q := by
    refine h1.trans (le_trans (le_of_eq ?_) hb)
    rw [show q^(q-1)*(2*q)=2*(q^(q-1)*q) by ring, hs]
  simpa [W, Nat.mul_assoc] using (Nat.mul_le_mul_left (p^(p-1)) hh)

private theorem propagate {p s e : ℕ} (hs : 0 < s) (hm : 10^p ≤ 2*s)
    (he : e ≤ p*s) (h : 10^(p*s-e) ≤ W p s) :
    ∀ q, s ≤ q → 10^(p*q-e) ≤ W p q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => exact h
  | succ q hq ih =>
    have hn : e ≤ p*q := he.trans (Nat.mul_le_mul_left p hq)
    calc
      _ = 10^(p*q-e) * 10^p := by rw [←pow_add, Nat.mul_succ]; congr 1; omega
      _ ≤ W p q * 10^p := Nat.mul_le_mul_right _ ih
      _ ≤ _ := grow (hs.trans_le hq) (hm.trans (Nat.mul_le_mul_left 2 hq))

private lemma margin {p : ℕ} (hp : 5 ≤ p) : 20*p^2 ≤ 10^p := by
  induction p,hp using Nat.le_induction with
  | base => decide
  | succ p hp ih => rw [pow_succ 10]; nlinarith [Nat.mul_le_mul_left p hp]

/-- Two exact endpoint checks confine all possible witnesses to the intervening integers. -/
theorem fit_interval {p q l u : ℕ} (hp : 13 ≤ p) (hpq : p < q) (hu : 0 < u)
    (hnear : 10^p ≤ 2*u) (low : W p l < 10^(p*l-1)) (high : 10^(p*u) ≤ W p u)
    (hw : Window p q) : l < q ∧ q < u := by
  have loc := lower_location (by omega) hpq hw
  have bound := margin (p:=p) (by omega)
  constructor
  · by_contra! hn
    exact low.not_ge (propagate (e:=1) (by omega) (by omega) (by nlinarith) hw.1 l hn)
  · by_contra! hn
    exact hw.2.not_ge (propagate (e:=0) hu hnear (by omega) high q hn)


#print axioms fit_interval

end SemiprimeBounds
