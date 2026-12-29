import ConicExclusion

/-! Distinct height-one components give coprime homogeneous
equations. The Jacobian also contains the critical factor. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

structure PrimeCut (x : space K) where
  P : Form K
  prime : Prime P
  pos : 0 < P.totalDegree
  cut : ∀ z, Ideal.span {PSpace.poly P z} = (incl x).ker.stalk z
  height : Order.height x = 1

omit [CharZero K] [IsAlgClosed K] in
theorem PrimeCut.incidence {x : space K} (A : PrimeCut x) :
    zeroSet A.P = closure {x} := by
  ext z
  change (¬ IsUnit (PSpace.poly A.P z)) ↔ _
  have sm := rank_two (base K) (surface K)
  rw [← Ideal.span_singleton_eq_top,A.cut,
    (cuts_cartier (prime_cartier sm x A.height)).stalk,Ideal.span_singleton_eq_top]
  rw [prime_equation_unit sm A.height,not_not]

omit [CharZero K] [IsAlgClosed K] in
theorem PrimeCut.coprime {x y : space K} (A : PrimeCut x) (B : PrimeCut y)
    (hne : x ≠ y) : IsRelPrime A.P B.P := by
  rw [A.prime.irreducible.isRelPrime_iff_not_dvd]
  rintro ⟨u,hu⟩
  have h : zeroSet A.P ⊆ zeroSet B.P := by rw [hu]; exact form_zero_mul _ _
  rw [A.incidence,B.incidence] at h
  exact hne (prime_eq_of_mem B.height A.height (h (subset_closure (mem_singleton x))))

variable {f : space K ⟶ space K} [IsDominant f] [IsFinite f] {d : ℕ}
    (g : PlaneForms f d) (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {w : space K} (hw : w ∈ primes f) (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] w))

include hf hd

theorem critical_factor (hw : w ∈ primes f) :
    ∃ T : PrimeCut w, T.P ∣ (coneJac g.F).det := by
  obtain ⟨n,Q,hn,hq,hQ,hcut⟩ := prime_form hw.1
  have hprime := reduced_prime_form hw.1 hq hQ hcut
  exact ⟨⟨Q,hprime,by rw [hq.totalDegree hQ]; exact hn,hcut,hw.1⟩,
    critical_divides_det g hf (by omega) hw hn hq hprime hcut⟩

include hp hw hi

theorem invariant_factor {x : space K} (hx : Order.height x = 1)
    (hs : (⇑f) ⁻¹' {x} = {x}) :
    ∃ A : PrimeCut x, A.P^(d-1) ∣ (coneJac g.F).det ∧ x ≠ w ∧
      ∃ l : Line K, closure {x} = l.carrier := by
  obtain ⟨a,c,ha,_,he,hcut⟩ := invariant_prime_linear hf hd hp hw hi hx hs g
  have hP := linForm_homogeneous a
  have hn := linForm_ne_zero ha
  have h := reduced_prime_form hx hP hn hcut
  let A : PrimeCut x := ⟨linForm a,h,by rw [hP.totalDegree hn]; decide,hcut,hx⟩
  refine ⟨A,invariant_divides_det g hf hP Nat.one_pos h he,?_,?_⟩
  · intro e
    have hfix : f w = w := e ▸ (show f x = x from hs.ge (mem_singleton _))
    exact (by decide : (1:ℕ) ≠ 0) (hi (show (⇑f)^[1] w = (⇑f)^[0] w from hfix))
  obtain ⟨l,hl⟩ := Line.of_combination a ha
  refine ⟨l,?_⟩
  rw [← A.incidence]
  ext z
  change (¬ IsUnit (PSpace.poly (linForm a) z)) ↔ _
  rw [poly_linForm]; exact hl z

end DML.ProjectivePlane
