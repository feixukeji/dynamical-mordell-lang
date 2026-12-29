import PrescribedLines

/-! Work on the specified geometric plane and realize one failing
algebraically closed extension in standard coordinates. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.Extension
attribute [local instance] integral
variable {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {d : ℕ} (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

include hf hp

theorem failing_plane_extension (bad : ¬ FieldDML (base K) f hf)
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f) :
    IsFinite g ∧ IsDominant g ∧
      (g.lineMap (hyperplane _)).Isomorphic (hyperplane _ ^ d) ∧
      ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : IsAlgClosed F)
        (b : Sp F ⟶ Sp (AlgebraicClosure K)) (w : space F ⟶ space F),
        IsFinite w ∧ IsDominant w ∧ w ≫ base F = base F ∧
        w ≫ dropPlane b = dropPlane b ≫ g ∧
        (w.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧ ¬ SchemeDML w := by
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  have sq := dynamic_square (base K) _ _ _ (plane_square (geomBase K)) f hf g hg he
  have : IsFinite g := MorphismProperty.of_isPullback sq (inferInstance : IsFinite f)
  have gp := change_weight f hp _ g he
  have : AlgebraicGeometry.Surjective g :=
    MorphismProperty.of_isPullback sq (inferInstance : AlgebraicGeometry.Surjective f)
  have : IsDominant g := ⟨g.surjective.denseRange⟩
  refine ⟨inferInstance,inferInstance,gp,?_⟩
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
  obtain ⟨_,_,_⟩ := failure_expands w hw (fun h => hbad (FieldDML.to_scheme _ _ _ h))
  exact hn ⟨AlgebraicClosure L,inferInstance,inferInstance,inferInstance,b,w,
    inferInstance,inferInstance,hw,hm,change_weight g gp b w hm,hbad⟩

end DML.ProjectivePlane
