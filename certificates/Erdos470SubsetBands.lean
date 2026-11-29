import Mathlib

/-! Subset sums of divisors and a two-prime sieve for the odd weird number problem. -/

namespace Erdos470SubsetBands
open Finset

/-- An attainable sum of distinct positive divisors. -/
def attainable (m x : ℕ) : Prop := ∃ u ⊆ m.divisors, ∑ i ∈ u, i = x

theorem zero_attainable (m : ℕ) : attainable m 0 := ⟨∅,empty_subset _,by simp⟩

/-- A fixed pseudoperfect divisor certifies every positive multiple. -/
theorem pseudoperfect_multiple {m n : ℕ} (hn : 0<n) (dv : m∣n) (hm : m.Pseudoperfect) :
    n.Pseudoperfect := by
  obtain ⟨c,rfl⟩ := dv
  obtain ⟨mpos,u,sub,total⟩ := hm
  have cp : 0<c := Nat.pos_of_mul_pos_left hn
  refine ⟨hn,u.image (fun j => c*j),?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (sub hj)
    exact Nat.mem_properDivisors.mpr ⟨mul_comm c m ▸ Nat.mul_dvd_mul_left c dv,
      mul_comm c m ▸ Nat.mul_lt_mul_of_pos_left lt cp⟩
  · rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left cp h),
      ←Finset.mul_sum,total,Nat.mul_comm]

/-- Two independent choices of divisors of m remain disjoint after scaling the second by p. -/
theorem lift_pair {m p x y : ℕ} (hm : m ≠ 0) (hp : p.Prime) (newPrime : ¬p∣m)
    (hx : attainable m x) (hy : attainable m y) : attainable (m*p) (x+p*y) := by
  classical
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  let w := v.image (fun j => p*j)
  have disj : Disjoint u w := by
    rw [Finset.disjoint_left]
    intro i hi hwi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hwi
    exact newPrime ((dvd_mul_right p j).trans (Nat.mem_divisors.mp (hu hi)).1)
  refine ⟨u∪w,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hu hi)).1.trans (dvd_mul_right m p),mul_ne_zero hm hp.ne_zero⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨z,hz⟩ := (Nat.mem_divisors.mp (hv hj)).1
      exact Nat.mem_divisors.mpr ⟨⟨z,by rw [hz]; ring⟩,mul_ne_zero hm hp.ne_zero⟩
  · rw [sum_union disj]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)

/-- Overlapping translates of a central interval of attainable sums fill a longer interval.
The bound G controls the gap immediately above every attainable sum below s. -/
theorem lift_offset {m p s B G offset : ℕ} (hm : m ≠ 0) (hp : p.Prime) (newPrime : ¬p∣m)
    (band : ∀ x, B ≤ x → x+B ≤ s → attainable m (x+offset))
    (gap : ∀ x, attainable m x → x < s → ∃ z, attainable m z ∧ x < z ∧ z ≤ s ∧ z ≤ x+G)
    (overlap : G*p+2*B ≤ s+1) :
    ∀ t, B ≤ t → t+B ≤ s*(p+1) → attainable (m*p) (t+offset) := by
  classical
  intro t ht htop
  let candidates := (range (s+1)).filter fun y => attainable m y ∧ p*y+B ≤ t
  have nonempty : candidates.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),zero_attainable _,by simpa using ht⟩⟩
  let y := candidates.max' nonempty
  have mem := Finset.mem_filter.mp (show y∈candidates from candidates.max'_mem nonempty)
  have ys : y ≤ s := by have := mem_range.mp mem.1; omega
  obtain ⟨ya,low⟩ := mem.2
  have high : t+B ≤ p*y+s := by
    by_contra! tooHigh
    have ys' : y<s := by
      by_contra! h
      have eq := le_antisymm ys h
      rw [eq] at tooHigh
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm s p] at htop
      omega
    obtain ⟨z,za,yz,zs,dist⟩ := gap y ya ys'
    have advance := Nat.mul_le_mul_left p dist
    rw [Nat.mul_add,Nat.mul_comm p G] at advance
    have zm : z∈candidates := mem_filter.mpr ⟨mem_range.mpr (by omega),za,by omega⟩
    have := candidates.le_max' z zm
    omega
  have represented := lift_pair hm hp newPrime (band (t-p*y) (by omega) (by omega)) ya
  convert represented using 1
  omega

theorem lift_band {m p s B G : ℕ} (hm : m ≠ 0) (hp : p.Prime) (newPrime : ¬p∣m)
    (band : ∀ x, B ≤ x → x+B ≤ s → attainable m x)
    (gap : ∀ x, attainable m x → x < s → ∃ z, attainable m z ∧ x < z ∧ z ≤ s ∧ z ≤ x+G)
    (overlap : G*p+2*B ≤ s+1) :
    ∀ t, B ≤ t → t+B ≤ s*(p+1) → attainable (m*p) t :=
  lift_offset (offset:=0) hm hp newPrime band gap overlap

theorem attainable_add_self {m x : ℕ} (small : x < m) (repr : attainable m x) :
    attainable m (x+m) := by
  obtain ⟨u,hu,sumU⟩ := repr
  have fresh : m∉u := fun h => by
    have := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) h
    omega
  refine ⟨insert m u,Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩) hu,?_⟩
  rw [Finset.sum_insert fresh,sumU,Nat.add_comm]

/-- For a deficient core, the unscaled choice may additionally use the core itself.
If the untranslated and translated bands overlap, their union is a single band. -/
theorem lift_proper_band {m p t B G : ℕ} (ht : t < m) (hp : p.Prime) (newPrime : ¬p∣m)
    (band : ∀ x, B ≤ x → x+B ≤ t → attainable m x)
    (gap : ∀ x, attainable m x → x<t → ∃ z, attainable m z ∧ x<z ∧ z≤t ∧ z≤x+G)
    (overlap : G*p+2*B≤t+1) (join : m+2*B≤t*(p+1)+1) :
    ∀ v, B≤v → v+B≤t*(p+1)+m → attainable (m*p) v := by
  intro v hv upper
  by_cases low : v+B≤t*(p+1)
  · exact lift_band (by omega) hp newPrime band gap overlap v hv low
  have shifted := lift_offset (offset:=m) (by omega : m≠0) hp newPrime
    (fun x a b => attainable_add_self (by omega) (band x a b)) gap overlap
    (v-m) (by omega) (by omega)
  convert shifted using 1
  omega

/-- A consecutive range of scaled row indices produces one interval. Its endpoints are
affine in p, so chains of such intervals can be verified simultaneously for a range of p. -/
theorem consecutive_rows {m p t B offset l h : ℕ} (hm : m≠0) (hp : p.Prime)
    (newPrime : ¬p∣m) (lh : l≤h) (stride : p+2*B≤t+1)
    (band : ∀ x, B≤x → x+B≤t → attainable m (x+offset))
    (rows : ∀ y, l≤y → y≤h → attainable m y) :
    ∀ v, p*l+offset+B≤v → v+B≤p*h+offset+t → attainable (m*p) v := by
  classical
  intro v lo hi
  let c := (Icc l h).filter fun y => p*y+offset+B≤v
  have ne : c.Nonempty := ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,lh⟩,lo⟩⟩
  let y := c.max' ne
  have mem := mem_filter.mp (show y∈c from c.max'_mem ne)
  have ly := (mem_Icc.mp mem.1).1
  have yh := (mem_Icc.mp mem.1).2
  have up : v+B≤p*y+offset+t := by
    by_contra! outside
    have yh' : y<h := by
      by_contra! hy
      rw [show y=h by omega] at outside
      omega
    have nxt : y+1∈c := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by
      rw [Nat.mul_add,Nat.mul_one]
      omega⟩
    have := c.le_max' (y+1) nxt
    omega
  have z := lift_pair hm hp newPrime
    (band (v-(p*y+offset)) (by omega) (by omega)) (rows y ly yh)
  convert z using 1
  omega

/-- The endpoint tests suffice for every affine comparison in the interval-chain proof. -/
theorem affine_between {a b c d p l h : ℤ} (lp : l≤p) (ph : p≤h)
    (left : a*l+b≤c*l+d) (right : a*h+b≤c*h+d) : a*p+b≤c*p+d := by
  rcases le_total a c with ac|ca
  · nlinarith only [left,mul_nonneg (sub_nonneg.mpr ac) (sub_nonneg.mpr lp)]
  · nlinarith only [right,mul_nonneg (sub_nonneg.mpr ca) (sub_nonneg.mpr ph)]

/-- When qD lies below the second attainable band, one additional attainable
row index moves the product into that band. -/
theorem central_repair {M D B q T : ℕ} (bal : M=T+D) (qfour : 4≤q) (thin : 4*D≤M)
    (large : 10*B+4≤M) (far : 2*(B+1)≤D) (below : q*D<M+B) :
    ∃ y, B≤y ∧ y+B≤T ∧ M+B≤q*(D+y) ∧ q*(D+y)+B≤M+T := by
  let z := (M+B)/q+1
  have modEq := Nat.mod_add_div (M+B) q
  have modSmall := Nat.mod_lt (M+B) (show 0<q by omega)
  have bounds : M+B ≤ q*z ∧ q*z ≤ M+B+q := by
    dsimp [z]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have zD : D≤z := by
    by_contra! h
    have := Nat.mul_le_mul_left q h.le
    omega
  let y := max B (z-D)
  have By : B≤y := le_max_left _ _
  have zy : z≤D+y := by dsimp [y]; omega
  have up : q*(D+y)≤M+B+q*(B+1) := by
    by_cases h : B≤z-D
    · have eq : D+y=z := by dsimp [y]; rw [max_eq_right h]; omega
      rw [eq]
      have := Nat.mul_le_mul_left q (show 1≤B+1 by omega)
      simp only [Nat.mul_one] at this
      omega
    · have eq : y=B := max_eq_left (by omega)
      rw [eq,Nat.mul_add,Nat.mul_add,Nat.mul_one]
      omega
  have budget := Nat.mul_le_mul_left q far
  have reorder : q*(2*(B+1))=2*(q*(B+1)) := by ring
  rw [reorder] at budget
  have finalUpper : q*(D+y)+B≤M+T := by omega
  have yf : 4*y≤q*(D+y) := (Nat.mul_le_mul_right y qfour).trans
      (Nat.mul_le_mul_left q (show y≤D+y by omega))
  exact ⟨y,By,by omega,bounds.1.trans (Nat.mul_le_mul_left q zy),finalUpper⟩

/-- The factor pair corresponding to an abundance E for a deficient core and two new primes. -/
theorem excess_factors (m s d p q E : ℤ) (deficiency : d=2*m-s)
    (excess : E=s*(p+1)*(q+1)-2*m*p*q) :
    (d*p-s)*(d*q-s) = s*(s+d)-d*E := by
  rw [deficiency,excess]
  ring

/-- A positive proper divisor sum representation of the excess proves pseudoperfectness. -/
theorem pseudoperfect_of_excess {n E : ℕ} (hn : 0<n) (small : E<n)
    (balance : ∑ j ∈ n.divisors, j = 2*n+E) (represented : attainable n E) :
    n.Pseudoperfect := by
  obtain ⟨u, hu, sumU⟩ := represented
  have sub : u ⊆ n.properDivisors := by
    intro j hj
    have div := (Nat.mem_divisors.mp (hu hj)).1
    have le : j ≤ ∑ i ∈ u, i := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hj
    exact Nat.mem_properDivisors.mpr ⟨div,by omega⟩
  refine ⟨hn,n.properDivisors \ u,sdiff_subset,?_⟩
  have both := Finset.sum_sdiff sub (f:=fun i : ℕ => i)
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at balance
  omega

/-- For deficient m, a multiple of d+y among its divisor subset sums covers an entire
possible final-prime range.  This criterion applies regardless of the exponents in m. -/
theorem one_prime_certificate {m p s d y z : ℕ} (hm : m≠0) (hp : p.Prime)
    (newPrime : ¬p∣m) (hs : ∑ i∈m.divisors, i = s) (hd : 0<d) (bal : s+d=2*m)
    (hy : attainable m y) (hz : attainable m z) (matchEq : p*(d+y)=z) :
    (m*p).Pseudoperfect := by
  obtain ⟨u,sub,hu⟩ := hz
  have rem := Finset.sum_sdiff (f:=fun i : ℕ => i) sub
  rw [hu,hs] at rem
  let x := ∑ i ∈ m.divisors \ u, i
  have xs : x+z=s := rem
  have hx : attainable m x := ⟨_,Finset.sdiff_subset,rfl⟩
  apply pseudoperfect_of_excess (Nat.mul_pos (Nat.pos_of_ne_zero hm) hp.pos) (E:=x+p*y)
  · have hp2 := Nat.mul_le_mul_left m hp.two_le
    rw [Nat.mul_add] at matchEq
    omega
  · have sm := (ArithmeticFunction.isMultiplicative_sigma (k:=1)).map_mul_of_coprime
      ((hp.coprime_iff_not_dvd.mpr newPrime).symm)
    simp only [ArithmeticFunction.sigma_one_apply] at sm
    rw [sm,hs,hp.divisors]
    simp only [Finset.sum_insert (Finset.notMem_singleton.mpr hp.ne_one.symm),Finset.sum_singleton]
    have scaling := congrArg (fun v : ℕ => p*v) bal
    nlinarith only [scaling,xs,matchEq]
  · exact lift_pair hm hp newPrime hx hy

/-- With the propagated proper-divisor band, every positive abundant excess at least B
is covered; only the missing sums below B need the factor-pair search. -/
theorem large_excess_pseudoperfect {M D B q T E : ℕ} (bal : M=T+D) (qp : q.Prime)
    (newPrime : ¬q∣M) (qfour : 4≤q) (thin : 4*D≤M) (large : 10*B+4≤M)
    (far : 2*(B+1)≤D) (s : ∑ i∈M.divisors, i = M+T)
    (band : ∀ x, B≤x → x+B≤T → attainable M x)
    (excess : E+q*D=M+T) (big : B≤E) (bottom : B≤q*D) : (M*q).Pseudoperfect := by
  have upperBand (z : ℕ) (lb : M+B≤z) (ub : z+B≤M+T) : attainable M z := by
    have h := attainable_add_self (show z-M<M by omega) (band (z-M) (by omega) (by omega))
    convert h using 1
    omega
  have finish (y : ℕ) (ay : attainable M y) (az : attainable M (q*(D+y))) :
      (M*q).Pseudoperfect := one_prime_certificate (by omega) qp newPrime s (by omega)
        (by omega : M+T+D=2*M) ay az rfl
  by_cases lower : q*D+B≤T
  · exact finish 0 (zero_attainable _) (by simpa using band (q*D) bottom lower)
  by_cases upper : M+B≤q*D
  · exact finish 0 (zero_attainable _) (by simpa using upperBand (q*D) upper (by omega))
  obtain ⟨y,lb,ub,lo,hi⟩ := central_repair bal qfour thin large far (by omega)
  exact finish y (band y lb ub) (upperBand _ lo hi)

end Erdos470SubsetBands
#print axioms Erdos470SubsetBands.consecutive_rows
#print axioms Erdos470SubsetBands.affine_between
#print axioms Erdos470SubsetBands.lift_proper_band
#print axioms Erdos470SubsetBands.large_excess_pseudoperfect
#print axioms Erdos470SubsetBands.one_prime_certificate
#print axioms Erdos470SubsetBands.pseudoperfect_multiple
#print axioms Erdos470SubsetBands.lift_band
#print axioms Erdos470SubsetBands.excess_factors
#print axioms Erdos470SubsetBands.pseudoperfect_of_excess
