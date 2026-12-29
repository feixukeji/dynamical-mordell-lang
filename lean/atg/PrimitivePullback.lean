module

public import PrimitiveTriple
public import PrimitiveReduction
public import ParameterForms
public import ReducedPencil

/-! A finite endomorphism preserves primitivity of a homogeneous
triple. Collinear polynomial vectors with primitive denominator have
a polynomial factor of proportionality. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ} {g : PlaneForms f d}

def PrimitiveTriple (D : Fin 3 → Form K) : Prop :=
  ∀ r : Form K, (∀ i, r ∣ D i) → IsUnit r

theorem primitive_proportional {D W : Fin 3 → Form K} (hD : D ≠ 0)
    (hp : PrimitiveTriple D) (h : ∀ i j, D i * W j = D j * W i) :
    ∃ a : Form K, ∀ j, W j = a * D j := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hD
  change D i ≠ 0 at hi
  obtain ⟨A,B,H,hab,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors (D i) hi (W i)
  have hH : H ≠ 0 := left_ne_zero_of_mul (ha.trans_ne hi)
  have rel (j) : A * W j = D j * B := by
    apply mul_left_cancel₀ hH
    rw [← mul_assoc,ha,mul_left_comm H, hb,h]
  have hu := hp A (fun j => hab.dvd_of_dvd_mul_right (by rw [← rel]; exact dvd_mul_right ..))
  obtain ⟨a,he⟩ := (show A ∣ B from hu.dvd)
  refine ⟨a,fun j => hu.mul_left_cancel ?_⟩
  rw [rel,he]
  ring

variable [IsAlgClosed K] [CharZero K]

theorem subst_nonzero (g : PlaneForms f d) (hf : f ≫ base K = base K)
    (D : Fin 3 → Form K) {m : ℕ} (hD : ∀ i, (D i).IsHomogeneous m) (hn : D ≠ 0) :
    (fun i => g.subst (D i)) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact fun e => FormPair.transformed_ne g hf (hD i) hi (congrFun e i)

theorem primitive_subst [IsFinite f] (g : PlaneForms f d) (hf : f ≫ base K = base K)
    (D : Fin 3 → Form K) {m : ℕ} (hD : ∀ i, (D i).IsHomogeneous m)
    (hn : D ≠ 0) (hp : PrimitiveTriple D) :
    PrimitiveTriple (fun i => g.subst (D i)) := by
  have hfin := f.finite_preimage (primitive_triple_finite D m hD hn hp)
  intro r hr
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hs := FormPair.transformed_ne g hf (hD i) hi
  obtain ⟨q,hq⟩ := hr i
  have hh := (homogeneous_factors (g.subst_degree (hD i)) hs hq).1
  have hne := left_ne_zero_of_mul (hq.symm.trans_ne hs)
  by_cases hd : r.totalDegree = 0
  · have e := totalDegree_eq_zero_iff_eq_C.mp hd
    exact e.symm ▸ (isUnit_iff_ne_zero.mpr (show r.coeff 0 ≠ 0 from
      fun h => hne (e.trans ((congrArg C h).trans (map_zero _))))).map C
  exfalso
  apply zeroSet_infinite (Nat.pos_of_ne_zero hd) r hh hne
  apply hfin.subset
  intro z hz j
  change z ∈ (⇑f) ⁻¹' zeroSet (D j)
  rw [← g.preimage_form hf (hD j)]
  obtain ⟨a,ha⟩ := hr j
  change g.subst (D j) = r * a at ha
  rw [ha]
  exact form_zero_mul r a hz

end DML.ProjectivePlane
