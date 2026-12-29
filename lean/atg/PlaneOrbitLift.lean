module

public import ConicTransport
public import PlaneEigenInput
public import PrimeGerm
public import StalkCoordinates

/-! Track homogeneous equations, rather than choosing compatible
frames at every iterate. A common scalar does not affect incidence. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] {z : space K} {v : Triple K}

def Represents (z : space K) (v : Triple K) : Prop :=
  ∀ {m : ℕ} (P : Form K), P.IsHomogeneous m →
    (¬ IsUnit (PSpace.poly P z) ↔ eval v P = 0)

theorem represents_closed [IsAlgClosed K] (hz : IsClosed {z}) :
    ∃ v : Triple K, Represents z v := by
  obtain ⟨σ,_,hs⟩ := exists_stalk_coefficient_retraction (base K) z hz
  let w (i : Fin 3) := σ (PSpace.relX (Sp K) i z)
  have he : σ.comp ((Pi.evalRingHom _ z).comp
      (PSpace.poly (R := K) (ι := Fin 3))) = eval w := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [eval_C,RingHom.comp_apply,RingHom.comp_apply,PSpace.poly_C]
      exact hs c
    · intro i; simp [PSpace.poly_X,w]
  refine ⟨w,fun P _ => ?_⟩
  rw [← he,RingHom.comp_apply,RingHom.comp_apply,Pi.evalRingHom_apply,
    ← isUnit_map_iff σ,isUnit_iff_ne_zero,not_not]

theorem Represents.scale (h : Represents z v) {c : K} (hc : c ≠ 0) :
    Represents z (c • v) := by
  intro n P hp
  have he : eval (c • v) P = c^n * eval v P :=
    PSpace.hom_eval_scale hp (eval (c • v)) (eval v) c (by simp) (by simp [Pi.smul_apply])
  rw [he,h P hp,mul_eq_zero,or_iff_right (pow_ne_zero n hc)]

def coneMap (F : Fin 3 → Form K) (v : Triple K) : Triple K := fun i => eval v (F i)

theorem Represents.image {f : space K ⟶ space K} {d : ℕ}
    (h : Represents z v) (g : PlaneForms f d) (hf : f ≫ base K = base K) :
    Represents (f z) (coneMap g.F v) := by
  intro m P hp
  have ht := h _ (g.subst_degree hp)
  rw [g.pull hf hp,Pi.mul_apply,IsUnit.mul_iff,and_iff_right ((g.unit.isUnit.pow m).apply z),
    f.isUnit_rawMap,PlaneForms.subst,eval_plane_subst] at ht
  exact ht

theorem Represents.prime {x : space K} (h : Represents z v) (hx : Order.height x = 1)
    {P : Form K} {m : ℕ} (hp : P.IsHomogeneous m)
    (hcut : ∀ a, Ideal.span {PSpace.poly P a} = (incl x).ker.stalk a) :
    z ∈ closure {x} ↔ eval v P = 0 := by
  have he : Ideal.span {PSpace.poly P z} = Ideal.span {primeEquation x z} :=
    (hcut z).trans ((cuts_cartier (prime_cartier (rank_two (base K) (surface K)) x hx)).stalk z)
  rw [← h _ hp,← Ideal.span_singleton_eq_top,he,Ideal.span_singleton_eq_top,
    prime_equation_unit (rank_two (base K) (surface K)) hx,not_not]

end DML.ProjectivePlane
