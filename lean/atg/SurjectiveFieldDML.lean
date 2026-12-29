import ContractionVisits

noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry Extension

set_option backward.isDefEq.respectTransparency false in
theorem FieldDML.of_surjective_semiconj {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (j : Y ⟶ X) [AlgebraicGeometry.Surjective j]
    (hj : j ≫ π = ρ) (f : X ⟶ X) (g : Y ⟶ Y) (hf : f ≫ π = π) (hg : g ≫ ρ = ρ)
    (hc : g ≫ j = j ≫ f) (h : FieldDML ρ g hg) :
    FieldDML π f hf := by
  apply FieldDML.of_extension
  intro L _ a z W hW
  let k := contractionBase ρ π j hj a
  have sq := contractionBase_square ρ π j hj a
  have : AlgebraicGeometry.Surjective k := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨y,hy⟩ := k.surjective z
  have hd : SchemeDML (baseMap ρ g hg a) := FieldDML.scheme_change
    (IsPullback.of_hasPullback ρ a) (Extension.over ρ g hg a)
      (Extension.square ρ g hg a).w.symm h
  have he := contractionBase_comm ρ π j hj g f hg hf hc a
  exact hy ▸ (lift_visits k he y W).mp (hd y _ (hW.preimage k.continuous))

end DML
