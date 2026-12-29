import CriticalSquareFactor

/-! A wandering critical curve supplies an additional determinant
factor, excluding every invariant cubic. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

open Matrix
open scoped Matrix
variable {f : space K ⟶ space K} [IsDominant f] [IsFinite f] {d : ℕ}
    (g : PlaneForms f d) (hf : f ≫ base K = base K) (hd : 0 < d)

include hf hd

theorem critical_divides_det {x : space K} (hx : x ∈ primes f)
    {m : ℕ} {P : Form K} (hm : 0 < m) (hp : P.IsHomogeneous m) (h : Prime P)
    (hcut : ∀ z, Ideal.span {PSpace.poly P z} = (incl x).ker.stalk z) :
    P ∣ (coneJac g.F).det := by
  classical
  have hy := (height_image (base K) f x).trans hx.1
  obtain ⟨n,Q,hn,hq,hQ,hcut'⟩ := prime_form hy
  have hprime := reduced_prime_form hy hq hQ hcut'
  obtain ⟨B,hB⟩ := critical_square_factor hf hd g hx hm hp h hcut hq hQ hcut'
  let D := fun i => g.subst (gradient Q i)
  let J := coneJac g.F
  have hder (j) : P ∣ (D ᵥ* J) j := by
    let v : Fin 3 → Form K := Pi.single j 1
    have eq (A : Form K) : dir v A = pderiv j A := by
      simp [v,dir,Pi.single_apply,ite_mul]
    have hdir := dir_aeval v g.F Q
    change dir v (g.subst Q) = ∑ i, dir v (g.F i) * D i at hdir
    have hh : (D ᵥ* J) j = ∑ i, dir v (g.F i) * D i := by
      simp [Matrix.vecMul,dotProduct,J,coneJac,eq,mul_comm]
    rw [hh,← hdir,hB,pow_two,dir_mul,dir_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_right ..) (dvd_mul_right ..)) _)
  have hgrad := prime_gradient hq hn hprime
  have hn' : gradient Q ≠ 0 := fun hz =>
    not_isUnit_zero (hgrad 0 (fun i => by rw [hz]; exact dvd_zero _))
  have hprim : PrimitiveTriple D := primitive_subst g hf _ (fun _ => hq.pderiv) hn' hgrad
  obtain ⟨j,hj⟩ : ∃ j, ¬ P ∣ D j := by
    by_contra! hall
    exact h.not_isUnit (hprim P hall)
  have hdvd : P ∣ (D ᵥ* J ᵥ* J.adjugate) j := by
    rw [vecMul_apply,dotProduct]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hder i) _
  rw [vecMul_vecMul,mul_adjugate,vecMul_smul,vecMul_one,Pi.smul_apply,smul_eq_mul] at hdvd
  exact (h.dvd_or_dvd hdvd).resolve_right hj

theorem two_primes_degree {x y : space K} (hx : Order.height x = 1) (hy : y ∈ primes f)
    (hne : y ≠ x) {m : ℕ} {P : Form K} (hp : P.IsHomogeneous m) (h : Prime P)
    (hcut : ∀ z, Ideal.span {PSpace.poly P z} = (incl x).ker.stalk z)
    (hdiv : P^(d-1) ∣ (coneJac g.F).det) : m*(d-1) < 3*(d-1) := by
  obtain ⟨n,Q,hn,hq,hQ,hcut'⟩ := prime_form hy.1
  have hprime := reduced_prime_form hy.1 hq hQ hcut'
  have hdiv' := critical_divides_det g hf hd hy hn hq hprime hcut'
  have hc : IsRelPrime (P^(d-1)) Q := by
    apply IsRelPrime.pow_left
    rw [h.irreducible.isRelPrime_iff_not_dvd]
    intro hPQ
    have he := Ideal.span_singleton_eq_span_singleton.mpr
      (h.irreducible.associated_of_dvd hprime.irreducible hPQ)
    have eq := congrArg (Ideal.map ((Pi.evalRingHom _ y).comp
      (PSpace.poly (R := K) (ι := Fin 3)))) he
    simp only [Ideal.map_span,image_singleton,RingHom.comp_apply,Pi.evalRingHom_apply] at eq
    have hu := (prime_equation_unit (rank_two (base K) (surface K)) hx y).mpr
      (fun e => hne (prime_eq_of_mem hx hy.1 e))
    have ht := Ideal.span_singleton_eq_top.mpr hu
    have hker := (cuts_cartier (prime_cartier (rank_two (base K) (surface K)) x hx)).stalk y
    rw [hcut,hcut',stalk_at_prime] at eq
    exact (maximalIdeal.isMaximal ((space K).Os y)).ne_top (eq.symm.trans (hker.trans ht))
  have hh := totalDegree_le_of_dvd_of_isDomain (hc.mul_dvd hdiv hdiv')
    (cone_det_ne g.F (subst_injective f hf g hd))
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ h.ne_zero) hQ,
    (hp.pow _).totalDegree (pow_ne_zero _ h.ne_zero),hq.totalDegree hQ] at hh
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hn) (hh.trans (cone_det_degree g.F g.homogeneous))

end DML.ProjectivePlane
