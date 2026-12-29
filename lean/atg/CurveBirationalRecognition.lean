import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-! Extension and recognition of maps between proper curves from their generic maps. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace DML.CurveRecognition

section Extend

variable {X Y S : Scheme.{0}} [IsIntegral X] (a : X ⟶ S) (b : Y ⟶ S) [IsProper b]

private lemma valuative (R K : CommRingCat.{0}) [IsDomain R] [ValuationRing R]
    (h : IsField K) [Algebra R K] [IsFractionRing R K]
    (u : Spec R ⟶ S) (v : Spec K ⟶ Y)
    (e : v ≫ b = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ u) :
    ∃ g, Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ g = v ∧ g ≫ b = u := by
  let := h.toField
  let sq : ValuativeCommSq b :=
    { R := R, K := K, i₁ := v, i₂ := u, commSq := ⟨e⟩ }
  have : IsProper b := inferInstance
  rw [IsProper.eq_valuativeCriterion] at this
  obtain ⟨⟨l,hl,hr⟩⟩ := (ValuativeCriterion.existence this.1.1.1 sq).exists_lift
  exact ⟨l,hl,hr⟩

private lemma domain (f : Scheme.PartialMap X Y)
    (comm : f.hom ≫ b = f.domain.ι ≫ a)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    x ∈ f.toRationalMap.domain := by
  let r : X.presheaf.stalk x ⟶ X.functionField :=
    X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)
  have h : f.fromFunctionField ≫ b = Spec.map r ≫ X.fromSpecStalk x ≫ a := by
    unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
    rw [Category.assoc, comm, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  obtain ⟨φ,hl,hr⟩ := valuative b (X.presheaf.stalk x) X.functionField
    (Field.toIsField _) (X.fromSpecStalk x ≫ a) f.fromFunctionField h
  change Spec.map r ≫ φ = f.fromFunctionField at hl
  change φ ≫ b = X.fromSpecStalk x ≫ a at hr
  rw [Scheme.RationalMap.mem_domain]
  obtain ⟨U,hx,g,h,-⟩ := spread_out_of_isGermInjective' a b φ hr
  have hd : Dense (U : Set X) := U.isOpen.dense ⟨x,hx⟩
  refine ⟨⟨U,hd,g⟩,hx,Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  have hy : genericPoint X ∈ U := by
    exact ((genericPoint_spec X).specializes (y := x) trivial).mem_open U.isOpen hx
  change U.fromSpecStalkOfMem _ hy ≫ g = f.fromFunctionField
  rw [← hl, h, ← Category.assoc]
  congr 1
  rw [← cancel_mono U.ι, Category.assoc, U.fromSpecStalkOfMem_ι,
    U.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

private lemma extend_aux [S.IsSeparated]
    (v : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (f : Scheme.PartialMap X Y) (comm : f.hom ≫ b = f.domain.ι ≫ a) :
    ∃ g : X ⟶ Y, f.domain.ι ≫ g = f.hom := by
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from b]; infer_instance⟩
  let F := f.toRationalMap.toPartialMap
  have hd : F.domain = ⊤ := top_unique fun x _ => @domain _ _ _ _ a b _ f comm x (v x)
  have : IsIso F.domain.ι := by rw [hd, ← Scheme.topIso_hom]; infer_instance
  refine ⟨inv F.domain.ι ≫ F.hom, ?_⟩
  have le : f.domain ≤ F.domain := f.le_domain_toRationalMap
  rw [← X.homOfLE_ι le, Category.assoc, IsIso.hom_inv_id_assoc]
  exact f.toPartialMap_toRationalMap_restrict

lemma extend_of_valuation_stalks [S.IsSeparated]
    (v : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    {U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j]
    (f : U ⟶ Y) (comm : f ≫ b = j ≫ a) :
    ∃ g : X ⟶ Y, j ≫ g = f ∧ g ≫ b = a := by
  obtain ⟨g,h⟩ := extend_aux a b v
    ⟨j.opensRange,j.denseRange,j.isoOpensRange.inv ≫ f⟩ (by
      dsimp only
      rw [← cancel_epi j.isoOpensRange.hom, Category.assoc, Iso.hom_inv_id_assoc,
        comm, Scheme.Hom.isoOpensRange_hom_ι_assoc])
  change j.opensRange.ι ≫ g = j.isoOpensRange.inv ≫ f at h
  have hg : j ≫ g = f := by
    rw [← j.isoOpensRange_hom_ι, Category.assoc, h, Iso.hom_inv_id_assoc]
  refine ⟨g, hg, ext_of_isDominant j ?_⟩
  rw [← Category.assoc, hg, comm]

end Extend

end DML.CurveRecognition


namespace DML.CurveRecognition

section Generic

variable {X Y S : Scheme.{0}} [IsIntegral X]
    (a : X ⟶ S) (b : Y ⟶ S) [S.IsSeparated] [IsProper b]

/-- A compatible map from the generic point extends to the entire valuation-stalk curve. -/
lemma extend_generic (v : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ b = X.fromSpecStalk (genericPoint X) ≫ a) :
    ∃ g : X ⟶ Y, X.fromSpecStalk (genericPoint X) ≫ g = φ ∧ g ≫ b = a := by
  let f := Scheme.PartialMap.ofFromSpecStalk a b φ hφ
  have : IsDominant f.domain.ι := by
    constructor
    change Dense (Set.range ⇑f.domain.ι)
    rw [Scheme.Opens.range_ι]
    exact f.dense_domain
  obtain ⟨g, hg, hb⟩ := extend_of_valuation_stalks a b v f.domain.ι f.hom
    (Scheme.PartialMap.ofFromSpecStalk_comp a b φ hφ)
  refine ⟨g, ?_, hb⟩
  have he := Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk a b φ hφ
  change f.domain.fromSpecStalkOfMem _ _ ≫ f.hom = φ at he
  rw [← he, ← hg, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]

end Generic
end DML.CurveRecognition


namespace DML.CurveRecognition

lemma generic_stalk_dominant (X : Scheme.{0}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  constructor
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro x
  have h : genericPoint X ∈ closure (Set.range (X.fromSpecStalk (genericPoint X))) :=
    subset_closure ⟨_, X.fromSpecStalk_closedPoint⟩
  exact (genericPoint_specializes x).mem_closed isClosed_closure h

end DML.CurveRecognition


namespace DML.CurveRecognition

/-- Proper curves with valuation stalks are determined by their function fields over the base. -/
theorem iso_of_function_field_iso {X Y S : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [S.IsSeparated] (a : X ⟶ S) (b : Y ⟶ S) [IsProper a] [IsProper b]
    (vx : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (vy : ∀ y : Y, ValuationRing (Y.presheaf.stalk y))
    (e : Y.functionField ≅ X.functionField)
    (he : (Spec.map e.hom ≫ Y.fromSpecStalk (genericPoint Y)) ≫ b =
      X.fromSpecStalk (genericPoint X) ≫ a) :
    ∃ i : X ≅ Y, i.hom ≫ b = a ∧
      X.fromSpecStalk (genericPoint X) ≫ i.hom =
        Spec.map e.hom ≫ Y.fromSpecStalk (genericPoint Y) := by
  let jX := X.fromSpecStalk (genericPoint X)
  let jY := Y.fromSpecStalk (genericPoint Y)
  have : IsDominant jX := generic_stalk_dominant X
  have : IsDominant jY := generic_stalk_dominant Y
  have he' : (Spec.map e.inv ≫ jX) ≫ a = jY ≫ b := by
    dsimp only [jX, jY]
    rw [Category.assoc, ← he]
    simp only [← Category.assoc, ← Spec.map_comp, e.hom_inv_id, Spec.map_id, Category.id_comp]
  obtain ⟨g, hg, hgb⟩ := extend_generic a b vx _ he
  obtain ⟨h, hh, hha⟩ := extend_generic b a vy _ he'
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from a]; infer_instance⟩
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from b]; infer_instance⟩
  have gh : g ≫ h = 𝟙 X := by
    apply ext_of_isDominant jX
    rw [← Category.assoc, hg, Category.assoc, hh, ← Category.assoc,
      ← Spec.map_comp, e.inv_hom_id, Spec.map_id, Category.id_comp, Category.comp_id]
  have hg' : h ≫ g = 𝟙 Y := by
    apply ext_of_isDominant jY
    rw [← Category.assoc, hh, Category.assoc, hg, ← Category.assoc,
      ← Spec.map_comp, e.hom_inv_id, Spec.map_id, Category.id_comp, Category.comp_id]
  exact ⟨⟨g, h, gh, hg'⟩, hgb, hg⟩

end DML.CurveRecognition
