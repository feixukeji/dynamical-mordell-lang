module

public import VectorGerm
public import TranslatedOrder
public import IncidentOrder

/-! A constant primitive direction gives a genuine pencil of lines
on the plane. Vanishing to order d is checked at its projective point
by translation along the constant vector. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
open IsLocalRing

variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ} {g : PlaneForms f d}
variable [IsAlgClosed K] [CharZero K] [IsFinite f] {T : Preserved g}
    (v : Direction T) (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

omit [IsDominant f] in
theorem pencil_of_constant_vector (g : PlaneForms f d) (hf : f ≫ base K = base K)
    (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {b : Fin 3 → K} (hb : b ≠ 0) (L : Form K)
    (he : ∀ i, dir (fun i => C (b i)) (g.F i) = L * C (b i)) :
    ∃ p : space K, IsClosed {p} ∧ Pencil f p d := by
  obtain ⟨p,hc,h⟩ := exists_center_of_vector b hb
  obtain ⟨s,hs⟩ := vector_germ hb h
  refine ⟨p,hc,pencil_of_incident_order f hf hd hp hc ?_⟩
  intro a ha
  have hh := linForm_homogeneous a
  have hh' : (g.subst (linForm a)).IsHomogeneous d := by
    simpa only [mul_one] using g.subst_degree hh
  have hzero := constant_pull_dir _ he a ((h a).mp ha)
  have ord : PSpace.poly (g.subst (linForm a)) p ∈ maximalIdeal ((space K).Os p)^d := by
    let := ((base K).spOs p).toAlgebra
    rw [stalk_polynomial]
    exact translated_mem_pow hb hh' hzero _ _ _ s hs
  rw [g.pull hf hh,pow_one,poly_linForm,Pi.mul_apply] at ord
  exact (Ideal.unit_mul_mem_iff_mem _ (g.unit.isUnit.apply p)).mp ord

include hf hd hp in
theorem Direction.constant (hm : v.m = 0) :
    ∃ p : space K, IsClosed {p} ∧ Pencil f p d := by
  let b := fun i => (v.D i).coeff 0
  have e (i) : v.D i = C (b i) := homogeneous_constant (by rw [← hm]; exact v.degree i)
  have hn : b ≠ 0 := by
    intro h
    apply v.ne
    funext i
    rw [e,h,Pi.zero_apply,map_zero,Pi.zero_apply]
  obtain ⟨L,_,he,_⟩ := v.multiplier hf hd
  apply pencil_of_constant_vector g hf hd hp hn L
  intro i
  rw [← show v.D = fun i => C (b i) from funext e,he]
  rw [e,PlaneForms.subst,aeval_C,algebraMap_eq]

end DML.ProjectivePlane
