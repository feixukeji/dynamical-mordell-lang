import FullOrderDML
import PlaneTowerMap
import DefectPlaneChange

/-! A one-step loss at a maximal cycle descends along arbitrary
algebraically closed extensions. The bad orbit itself need not descend
to a point on the geometric plane over the original field. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

open DML.Extension IsLocalRing

variable (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

include hf hd hp

theorem closed_scheme_defect (bad : ¬ SchemeDML f) : OrderDefect f d := by
  obtain ⟨E,hE,u,hu,hbad,he⟩ := descend_failure f hf bad
  have fg := IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hE)
  obtain ⟨_,_,r,_,hpol⟩ := failure_expands u hu (fun h => hbad (FieldDML.to_scheme _ _ _ h))
  let e := Sp.map (algebraMap E K)
  have eq := unique_degree f hp (change_weight u hpol e f he)
  subst r
  obtain ⟨v,hv,hev,down⟩ := plane_change_map (geomBase E) u hu
  have hb : ¬ SchemeDML v := fun h => hbad (scheme_down (base E) u hu _ (down h))
  have hpol' := change_weight u hpol _ v hev
  obtain ⟨_,_,_⟩ := failure_expands v hv (fun h => hb (FieldDML.to_scheme _ _ _ h))
  obtain ⟨b,hb'⟩ := lift_plane_field e
  have hm := change_middle b (geomBase E) hv hf hev (by rw [hb']; exact he)
  exact (plane_defect_change b v f hm hv hf hd hpol').mpr
    (algebraic_order_defect v hv hd hpol' fg hb)

omit [IsAlgClosed K] in
theorem geometric_order_defect (bad : ¬ FieldDML (base K) f hf)
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f) :
    OrderDefect g d := by
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  have sq := dynamic_square (base K) _ _ _ (plane_square (geomBase K)) f hf g hg he
  have : IsFinite g := MorphismProperty.of_isPullback sq (inferInstance : IsFinite f)
  have gp := change_weight f hp _ g he
  by_contra hn
  apply bad
  apply FieldDML.of_extension
  intro L _ e
  have : CharZero L := charZero_of_injective_ringHom (Sp.pre e).injective
  obtain ⟨v,hv,ev,down⟩ := plane_change_map e f hf
  apply down
  obtain ⟨w,hw,ew,down'⟩ := plane_change_map (geomBase L) v hv
  apply scheme_down (base L) v hv (geomBase L)
  apply down'
  obtain ⟨b,hb⟩ := lift_plane_field (geomBase L ≫ e)
  have eh : w ≫ dropPlane (b ≫ geomBase K) = dropPlane (b ≫ geomBase K) ≫ f := by
    have h₁ : w ≫ dropPlane (geomBase L) = dropPlane (geomBase L) ≫ v := ew
    have h₂ : v ≫ dropPlane e = dropPlane e ≫ f := ev
    rw [hb,← drop_comp,← Category.assoc,h₁,Category.assoc,h₂,Category.assoc]
  have hm := change_middle b (geomBase K) hg hw he eh
  by_contra hbad
  exact hn ((plane_defect_change b g w hm hg hw hd gp).mp
    (closed_scheme_defect w hw hd (change_weight g gp b w hm) hbad))

theorem closed_order_defect (bad : ¬ FieldDML (base K) f hf) : OrderDefect f d := by
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨g,hg,he,_⟩ := plane_change_map (geomBase K) f hf
  exact (plane_defect_change _ f g he hf hg hd hp).mp
    (geometric_order_defect f hf hd hp bad g hg he)

end DML.ProjectivePlane
