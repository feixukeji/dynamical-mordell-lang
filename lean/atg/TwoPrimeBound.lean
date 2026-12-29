import InvariantFactors
import FourFactors

/-! For a map with a wandering critical prime at most two distinct
prime curves can be totally invariant under positive iterates.
The three periods need not coincide. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

def ReturningPrime (f : space K ⟶ space K) (x : space K) : Prop :=
  Order.height x = 1 ∧ ∃ n : ℕ, 0 < n ∧ (⇑(morphismIterate f n)) ⁻¹' {x} = {x}

omit [IsAlgClosed K] [CharZero K] in
theorem prime_multiple (f : space K ⟶ space K) {x : space K} {n m : ℕ}
    (hs : (⇑(morphismIterate f n)) ⁻¹' {x} = {x}) (h : n ∣ m) :
    (⇑(morphismIterate f m)) ⁻¹' {x} = {x} := by
  obtain ⟨k,rfl⟩ := h
  have he (z) : (⇑f)^[n] z = x ↔ z = x := by
    simpa only [mem_preimage,mem_singleton_iff,iterate_apply] using Set.ext_iff.mp hs z
  ext z
  rw [mem_preimage,mem_singleton_iff,mem_singleton_iff,iterate_apply]
  exact singleton_return f ((he _).mpr rfl) (fun y => (he y).mp) k z

variable {f : space K ⟶ space K} [IsDominant f] [IsFinite f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {w : space K} (hw : w ∈ primes f) (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] w))

include hf hd hp hw hi

theorem fixed_prime_cap {x y z : space K}
    (hx : Order.height x = 1) (hs : (⇑f) ⁻¹' {x} = {x})
    (hy : Order.height y = 1) (ht : (⇑f) ⁻¹' {y} = {y})
    (hz : Order.height z = 1) (hu : (⇑f) ⁻¹' {z} = {z}) :
    x = y ∨ x = z ∨ y = z := by
  by_contra! h
  obtain ⟨g⟩ := exists_planeForms f hp
  obtain ⟨A,da,aw,_⟩ := invariant_factor g hf hd hp hw hi hx hs
  obtain ⟨B,db,bw,_⟩ := invariant_factor g hf hd hp hw hi hy ht
  obtain ⟨C,dc,cw,_⟩ := invariant_factor g hf hd hp hw hi hz hu
  obtain ⟨T,dt⟩ := critical_factor g hf hd hw
  exact four_factors (cone_det_ne g.F (subst_injective f hf g (by omega)))
    (cone_det_degree g.F g.homogeneous) A.pos B.pos C.pos T.pos
    (A.coprime B h.1) (A.coprime C h.2.1) (A.coprime T aw)
    (B.coprime C h.2.2) (B.coprime T bw) (C.coprime T cw) da db dc dt

omit hd hp [IsAlgClosed K] [CharZero K] [IsDominant f] in
theorem wandering_return (n : ℕ) (hn : 0 < n) :
    IsFinite (morphismIterate f n) ∧ w ∈ primes (morphismIterate f n) ∧
      Function.Injective (fun k : ℕ => (⇑(morphismIterate f n))^[k] w) := by
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  refine ⟨(finite_flat_iterate f n).1,⟨hw.1,critical_iterate hdim hf hw.2 hn⟩,?_⟩
  have e (k : ℕ) : (⇑(morphismIterate f n))^[k] w = (⇑f)^[n*k] w := by
    rw [← iterate_apply,iterate_mul_hom,iterate_apply]
  exact fun i j hh => Nat.eq_of_mul_eq_mul_left hn (hi ((e i).symm.trans (hh.trans (e j))))

theorem returning_prime_cap {x y z : space K}
    (hx : ReturningPrime f x) (hy : ReturningPrime f y) (hz : ReturningPrime f z) :
    x = y ∨ x = z ∨ y = z := by
  obtain ⟨hx,a,ha,hs⟩ := hx
  obtain ⟨hy,b,hb,ht⟩ := hy
  obtain ⟨hz,c,hc,hu⟩ := hz
  let n := a*b*c
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos ha hb) hc
  obtain ⟨_,hw',hi'⟩ := wandering_return hf hw hi n hn
  have := iterate_dominant f n
  exact fixed_prime_cap (iterate_over f _ hf n) (one_lt_pow₀ hd hn.ne')
    (polarized_iterate f hp n) hw' hi'
    hx (prime_multiple f hs (dvd_mul_of_dvd_left (dvd_mul_right ..) _))
    hy (prime_multiple f ht (dvd_mul_of_dvd_left (dvd_mul_left ..) _))
    hz (prime_multiple f hu (dvd_mul_left ..))

end DML.ProjectivePlane
