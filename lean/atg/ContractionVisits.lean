import ExtensionEquivalence

noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem contraction_dml {K : Type} [Field K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (σ : X ⟶ Y) [IsProper σ]
    (f : X ⟶ X) (g : Y ⟶ Y) (he : f ≫ σ = σ ≫ g)
    (S : Set X) (hS : IsClosed S) (hproper : S ≠ univ)
    (hinv : (⇑f) ⁻¹' S = S)
    (hfib : ∀ x : X, x ∉ S → (⇑σ) ⁻¹' {σ x} = {x})
    (hg : SchemeDML g) : SchemeDML f := by
  classical
  have := qp_noetherian π
  have hsc : Semiconj (⇑σ) (⇑f) (⇑g) := fun x =>
    congrArg (fun h : X ⟶ Y => h x) he
  have hinside : MapsTo (⇑f) S S := fun _ hx => hinv.ge hx
  have houtside : MapsTo (⇑f) Sᶜ Sᶜ := fun x hx hfx => hx (hinv.le hfx)
  intro x T hT
  by_cases hx : x ∈ S
  · apply nondense_dml hd f.continuous _ hT
    intro heq
    have hh : hull (⇑f) x ⊆ S :=
      hull_subset hS (fun n => hinside.iterate n hx)
    exact hproper (eq_univ_of_univ_subset (heq ▸ hh))
  · have hclosed : IsClosed (σ '' T) := σ.isClosedMap _ hT
    have eq (n : ℕ) : (⇑g)^[n] (σ x) ∈ σ '' T ↔ (⇑f)^[n] x ∈ T := by
      rw [← hsc.iterate_right n x]
      constructor
      · rintro ⟨y,hy,heq⟩
        have hy' : y ∈ (⇑σ) ⁻¹' {σ ((⇑f)^[n] x)} := heq
        rw [hfib _ (houtside.iterate n hx)] at hy'
        exact (mem_singleton_iff.mp hy') ▸ hy
      · intro h
        exact ⟨_,h,rfl⟩
    have hh := hg (σ x) (σ '' T) hclosed
    unfold Visits at hh ⊢
    simpa only [eq] using hh

namespace Extension
open DML.Extension

def contractionBase {K F : Type} [Field K] [Field F] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (σ : X ⟶ Y) (hσ : σ ≫ ρ = π)
    (b : Sp F ⟶ Sp K) : pullback π b ⟶ pullback ρ b :=
  pullback.lift (pullback.fst π b ≫ σ) (pullback.snd π b)
    (by rw [Category.assoc, hσ, pullback.condition])

theorem contractionBase_fst {K F : Type} [Field K] [Field F] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (σ : X ⟶ Y) (hσ : σ ≫ ρ = π)
    (b : Sp F ⟶ Sp K) :
    contractionBase π ρ σ hσ b ≫ pullback.fst ρ b = pullback.fst π b ≫ σ :=
  pullback.lift_fst ..

theorem contractionBase_snd {K F : Type} [Field K] [Field F] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (σ : X ⟶ Y) (hσ : σ ≫ ρ = π)
    (b : Sp F ⟶ Sp K) :
    contractionBase π ρ σ hσ b ≫ pullback.snd ρ b = pullback.snd π b :=
  pullback.lift_snd ..

set_option backward.isDefEq.respectTransparency false in
theorem contractionBase_square {K F : Type} [Field K] [Field F] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (σ : X ⟶ Y) (hσ : σ ≫ ρ = π)
    (b : Sp F ⟶ Sp K) :
    IsPullback (contractionBase π ρ σ hσ b) (pullback.fst π b) (pullback.fst ρ b) σ := by
  have ho : IsPullback (contractionBase π ρ σ hσ b ≫ pullback.snd ρ b)
      (pullback.fst π b) b (σ ≫ ρ) := by
    rw [contractionBase_snd, hσ]
    exact (IsPullback.of_hasPullback π b).flip
  apply IsPullback.of_right ho
  · exact contractionBase_fst π ρ σ hσ b
  · exact (IsPullback.of_hasPullback ρ b).flip

set_option backward.isDefEq.respectTransparency false in
theorem contractionBase_comm {K F : Type} [Field K] [Field F] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (σ : X ⟶ Y) (hσ : σ ≫ ρ = π)
    (f : X ⟶ X) (g : Y ⟶ Y) (hf : f ≫ π = π) (hg : g ≫ ρ = ρ)
    (he : f ≫ σ = σ ≫ g) (b : Sp F ⟶ Sp K) :
    baseMap π f hf b ≫ contractionBase π ρ σ hσ b =
      contractionBase π ρ σ hσ b ≫ baseMap ρ g hg b := by
  apply pullback.hom_ext
  · simp only [Category.assoc, contractionBase_fst,
      (Extension.square ρ g hg b).w.symm]
    rw [← Category.assoc, (Extension.square π f hf b).w.symm,
      Category.assoc, he, ← Category.assoc, ← contractionBase_fst π ρ σ hσ b,
      Category.assoc]
  · rw [Category.assoc, contractionBase_snd, Extension.over, Category.assoc,
      Extension.over, contractionBase_snd]

/-- A field-DML transfer when the single-fibre condition persists after
field extension. No geometric injectivity is inferred from set-theoretic
injectivity on the original scheme. -/
theorem contraction_field_dml {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsQuasiProjective π]
    [GeometricallyIntegral π] (hd : topologicalKrullDim X ≤ 2)
    (σ : X ⟶ Y) [IsProper σ] (hσ : σ ≫ ρ = π)
    (f : X ⟶ X) (g : Y ⟶ Y) (hf : f ≫ π = π) (hg : g ≫ ρ = ρ)
    (he : f ≫ σ = σ ≫ g) (S : Set X) (hS : IsClosed S) (hproper : S ≠ univ)
    (hinv : (⇑f) ⁻¹' S = S)
    (hfib : ∀ (F : Type) [Field F] (b : Sp F ⟶ Sp K) (x : ↥(pullback π b : Scheme)),
      (pullback.fst π b) x ∉ S →
        (⇑(contractionBase π ρ σ hσ b)) ⁻¹' {contractionBase π ρ σ hσ b x} = {x})
    (hgDML : FieldDML ρ g hg) : FieldDML π f hf := by
  classical
  have : LocallyOfFiniteType π := IsQuasiProjective.locallyOfFiniteType π
  apply FieldDML.of_extension
  intro F _ b
  let τ := contractionBase π ρ σ hσ b
  have sq := contractionBase_square π ρ σ hσ b
  have : IsProper τ := MorphismProperty.of_isPullback sq.flip (inferInstance : IsProper σ)
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback π b)
  have : IsQuasiProjective (pullback.snd π b) := IsQuasiProjective.of_isPullback
    (IsPullback.of_hasPullback π b) inferInstance
  have hg' : SchemeDML (baseMap ρ g hg b) := FieldDML.scheme_change
    (.of_hasPullback ρ b) (Extension.over ρ g hg b) (Extension.square ρ g hg b).w.symm hgDML
  apply contraction_dml (pullback.snd π b)
    ((dimension π b _ _ (.of_hasPullback ..)).le.trans hd)
    τ (baseMap π f hf b) (baseMap ρ g hg b)
    (contractionBase_comm π ρ σ hσ f g hf hg he b)
    ((⇑(pullback.fst π b)) ⁻¹' S) (hS.preimage (pullback.fst π b).continuous) ?_ ?_
    (fun x hx => hfib F b x hx) hg'
  · intro heq
    obtain ⟨x,hx⟩ := Set.nonempty_compl.mpr hproper
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback π b) x (Classical.ofNonempty : Sp F) (Subsingleton.elim ..)
    have : z ∈ (⇑(pullback.fst π b)) ⁻¹' S := heq.ge (mem_univ z)
    exact hx (hz ▸ this)
  · ext x
    change (pullback.fst π b) (baseMap π f hf b x) ∈ S ↔ (pullback.fst π b) x ∈ S
    rw [← Scheme.Hom.comp_apply, (Extension.square π f hf b).w.symm, Scheme.Hom.comp_apply]
    exact Set.ext_iff.mp hinv _

end Extension
end DML
