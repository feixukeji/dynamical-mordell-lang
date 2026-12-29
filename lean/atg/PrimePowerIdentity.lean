import ReducedPrimeForm

/-! Turn the pullback of the reduced prime ideal into a polynomial
identity, including its constant scalar. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem constant_ratio {m : ℕ} {P Q : Form K} (hp : P.IsHomogeneous m)
    (hq : Q.IsHomogeneous m) (hne : P ≠ 0)
    (h : ∀ z : space K, PSpace.poly P z ∣ PSpace.poly Q z) :
    ∃ c : K, Q = C c * P := by
  let X := space K
  let a := formValue K Q / formValue K P
  have hn := formValue_ne hp hne
  have hh (z : X) : PSpace.poly P z ≠ 0 := by
    intro he
    have hz := (PSpace.reg_poly hp z).toFn
    rw [he,map_zero] at hz
    exact mul_ne_zero ((hyperplane K^m).coeff_ne_zero z) hn hz.symm
  have hreg (z : X) : (1 : X.Line).Regular z a := by
    have hu := regular_ratio (PSpace.reg_poly hp) (PSpace.reg_poly hq) z (hh z) (h z)
    rw [div_eq_mul_inv,mul_inv_cancel] at hu
    exact hu
  let w := (1 : X.Line).extendFn a
  have hw : (hyperplane K ^ (0:ℕ)).Reg w := by
    rw [pow_zero]
    exact fun z => (hreg z).regAt_extendFn
  have := IsProjective.isProper (base K)
  have := QuasiCompact.compactSpace_of_compactSpace (base K)
  obtain ⟨p,_,hp'⟩ := isClosed_univ.exists_closed_singleton (univ_nonempty (α := space K))
  obtain ⟨u,hu⟩ := Axes.exists_centered p hp'
  obtain ⟨R,hR,he⟩ := section_form hu 0 _ hw
  have he' : formValue K R = a := by
    rw [formValue,RingHom.comp_apply,he]
    exact LineBundle.atGen_extendFn _ _
  refine ⟨R.coeff 0,?_⟩
  have hm : (C (R.coeff 0) * P).IsHomogeneous m := by
    simpa using (isHomogeneous_C (Fin 3) (R.coeff 0)).mul hp
  apply formValue_injective hq hm
  rw [map_mul,← homogeneous_constant hR,he',div_mul_cancel₀ _ hn]

theorem prime_power_identity {f : space K ⟶ space K} [IsDominant f] [IsFinite f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 0 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {x : space K} (hx : Order.height x = 1) (hs : (⇑f) ⁻¹' {x} = {x})
    (g : PlaneForms f d) :
    ∃ (m : ℕ) (P : Form K) (c : K), 0 < m ∧ P.IsHomogeneous m ∧ Prime P ∧ c ≠ 0 ∧
      (∀ z : space K, Ideal.span {PSpace.poly P z} = (incl x).ker.stalk z) ∧
      g.subst P = C c * P^d := by
  obtain ⟨m,P,hm,hP,hn,hcut⟩ := prime_form hx
  have hpow : (P^d).IsHomogeneous (d*m) := by
    simpa [Nat.mul_comm] using hP.pow d
  have hdvd (z : space K) : PSpace.poly (P^d) z ∣ PSpace.poly (g.subst P) z := by
    have he := prime_pullback_ideal f hf hp hx hs z
    rw [← hcut,← hcut,Ideal.map_span,image_singleton,Ideal.span_singleton_pow] at he
    rw [g.pull hf hP,Pi.mul_apply,map_pow,Pi.pow_apply]
    apply dvd_mul_of_dvd_right
    rw [← Ideal.mem_span_singleton,← he]
    exact Ideal.subset_span rfl
  obtain ⟨c,hc⟩ := constant_ratio hpow (g.subst_degree hP) (pow_ne_zero d hn) hdvd
  refine ⟨m,P,c,hm,hP,reduced_prime_form hx hP hn hcut,?_,hcut,hc⟩
  intro hz
  exact hn (subst_injective f hf g hd (by rw [hc,hz,map_zero,zero_mul,map_zero]))

end DML.ProjectivePlane
