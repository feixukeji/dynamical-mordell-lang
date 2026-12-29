import ProductPrimeOrbit

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem product_field_dml {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {B C : Scheme.{0}} [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral C]
    (ρ : B ⟶ Sp K) (σ : C ⟶ Sp K) [IsProjective ρ] [IsProjective σ]
    [GeometricallyIntegral ρ] [GeometricallyIntegral σ]
    (w : SmoothN ρ 1) (w' : SmoothN σ 1)
    (u : B ⟶ B) (v : C ⟶ C) [IsFinite u] [IsFinite v] [IsDominant u] [IsDominant v]
    (hu : u ≫ ρ = ρ) (hv : v ≫ σ = σ)
    (h₁ : ∀ b : B, ¬ u.EtaleAt b →
      ∃ m n : ℕ, m < n ∧ (⇑u)^[m] b = (⇑u)^[n] b)
    (h₂ : ∀ c : C, ¬ v.EtaleAt c →
      ∃ m n : ℕ, m < n ∧ (⇑v)^[m] c = (⇑v)^[n] c) :
    FieldDML (pullback.fst ρ σ ≫ ρ) (productMap ρ σ u v hu hv) (by
      dsimp [productMap]
      rw [Category.assoc, ← Category.assoc (rightMap ρ σ v hv), right_fst,
        ← Category.assoc, left_fst, Category.assoc, hu]) := by
  classical
  have := w.smooth
  have := w'.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian σ
  have : AlgebraicGeometry.IsIntegral (pullback ρ σ : Scheme) := inferInstance
  have hfst : Smooth (pullback.fst ρ σ) := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback ρ σ).flip (inferInstance : Smooth σ)
  let π := pullback.fst ρ σ ≫ ρ
  have : Smooth π := inferInstance
  have : IsProjective (pullback.fst ρ σ) := IsProjective.of_isPullback
    (IsPullback.of_hasPullback ρ σ).flip inferInstance
  have : IsProjective π := inferInstance
  have hπ : SmoothN π 2 := ⟨inferInstance, fun x => by
    dsimp [π]
    rw [Scheme.Hom.rdim_comp, w.rdim,
      Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback ρ σ).flip, w'.rdim]⟩
  have hd := dim_surface hπ
  have : IsFinite (leftMap ρ σ u hu) := MorphismProperty.of_isPullback
    (left_square ρ σ u hu).flip (inferInstance : IsFinite u)
  have : IsFinite (rightMap ρ σ v hv) := MorphismProperty.of_isPullback
    (right_square ρ σ v hv).flip (inferInstance : IsFinite v)
  let f := productMap ρ σ u v hu hv
  have : IsFinite f := inferInstanceAs (IsFinite (leftMap ρ σ u hu ≫ rightMap ρ σ v hv))
  have hf₁ : f ≫ pullback.fst ρ σ = pullback.fst ρ σ ≫ u := by
    dsimp [f, productMap]
    rw [Category.assoc, right_fst, left_fst]
  have hf₂ : f ≫ pullback.snd ρ σ = pullback.snd ρ σ ≫ v := by
    dsimp [f, productMap]
    rw [Category.assoc, right_snd, ← Category.assoc, left_snd]
  have hf : f ≫ π = π := by
    dsimp [π]
    rw [← Category.assoc, hf₁, Category.assoc, hu]
  have : LocallyOfFiniteType π := inferInstance
  have := IsProjective.isQuasiProjective π
  apply finite_branch_dml π hd f hf
  intro x hx
  by_cases hu' : u.EtaleAt (pullback.fst ρ σ x)
  · have hv' : ¬ v.EtaleAt (pullback.snd ρ σ x) :=
      fun h => hx.2 (product_etaleAt ρ σ u v hu hv x hu' h)
    have hc : IsClosed {pullback.snd ρ σ x} :=
      curve_closed_of_ne_generic σ w'
        (fun h => hv' (h.symm ▸ DML.etale_generic σ w' v hv))
    exact fibre_orbit_repeat π hd σ w' (pullback.snd ρ σ) pullback.condition.symm
      f v hf₂ hx.1 hc (h₂ _ hv')
  · have hc : IsClosed {pullback.fst ρ σ x} :=
      curve_closed_of_ne_generic ρ w
        (fun h => hu' (h.symm ▸ DML.etale_generic ρ w u hu))
    exact fibre_orbit_repeat π hd ρ w (pullback.fst ρ σ) rfl f u hf₁ hx.1 hc (h₁ _ hu')

end DML.Product
