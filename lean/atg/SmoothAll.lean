import SmoothSpread
import WittBackward

/-! DML for a smooth endomorphism of any finite type scheme over
a field of characteristic zero. The ambient scheme may be singular,
non-separated or non-reduced. The theorem includes étale maps. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function IsLocalRing
open OAI.NumberTheory.Vojta.Geometry
namespace Reduction

theorem integral_point {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.FiniteType ℤ A] {Z : Scheme.{0}} (q : Z ⟶ Sp A) [IsFP q]
    (g : Z ⟶ Z) [Smooth g] (v : Sp A ⟶ Z) (B : Set Z) (hb : IsClosed B) :
    Visits g (v (⊥ : PrimeSpectrum A)) B := by
  obtain ⟨p,hp,k,_,_,_,hgt,i,hi⟩ := arithmetic_embedding A
  let W := WittVector p k
  have := witt_henselian k p
  let ρ : W →+* k := WittVector.constantCoeff
  have : IsLocalHom ρ := ⟨fun a h => WittVector.isUnit_of_coeff_zero_ne_zero a h.ne_zero⟩
  have hρ : Surjective ρ := fun a => ⟨WittVector.mk p fun _ => a,rfl⟩
  have : Finite (ResidueField W) := Finite.of_injective _ (ResidueField.lift ρ).injective
  have hu : maximalIdeal W ^ 1 ≤ Ideal.span {(p:W)} := by
    rw [pow_one,(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
      (WittVector.irreducible p)]
  let b := Sp.map (algebraMap ℤ A)
  have : LocallyOfFiniteType b := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (q ≫ b)
  have := finite_points k (q ≫ b)
  have he : PrimeSpectrum.comap i ⊥ = (⊥ : PrimeSpectrum A) :=
    PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot i).mp hi)
  rw [← he]
  exact smooth_residue ρ hρ hgt hu (witt_separates p k) g (Sp.map i ≫ v) ⊥ rfl B hb

theorem smooth_rational {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ X) [Smooth f] (hf : f ≫ π = π) (u : sectionsOf π) (z : Sp K)
    (Y : Set X) (hy : IsClosed Y) : Visits f (u.val z) Y := by
  obtain ⟨A,_,_,_,_,i,hi,Z,q,j,g,v,B,_,_,hpt,hg,hb,he⟩ := smooth_model π f hf u hy
  have hz : Sp.map i z = (⊥ : PrimeSpectrum A) := by
    rw [Subsingleton.elim z (show Sp K from (⊥ : PrimeSpectrum K))]
    exact PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot i).mp hi)
  rw [← he,lift_visits j hg.symm,← Scheme.Hom.comp_apply,hpt,Scheme.Hom.comp_apply,hz]
  exact integral_point q g v B hb

end Reduction

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ X) [Smooth f] (hf : f ≫ π = π)

theorem smooth_field_dml : FieldDML π f hf := by
  intro L _ P z Y hy
  let e := P ≫ π
  let q := pullback.snd π e
  have : CharZero L := charZero_of_injective_ringHom (Sp.pre e).injective
  have : Smooth (Extension.baseMap π f hf e) :=
    MorphismProperty.of_isPullback (Extension.square π f hf e) (inferInstance : Smooth f)
  let u : sectionsOf q := ⟨Extension.iteratePoint π f hf P 0,pullback.lift_snd ..⟩
  have eq := funext (Extension.point_eq π f hf P z)
  change PeriodicTail (fun n => (fun i => Extension.iteratePoint π f hf P i z) n ∈ Y)
  rw [eq]
  exact Reduction.smooth_rational q _ (Extension.over π f hf e) u z Y hy

include hf in
theorem smooth_dml : SchemeDML f :=
  FieldDML.to_scheme π f hf (smooth_field_dml π f hf)

theorem etale_dml (π : X ⟶ Sp K) [LocallyOfFiniteType π] [QuasiCompact π]
    (g : X ⟶ X) [Etale g] (hg : g ≫ π = π) : FieldDML π g hg :=
  smooth_field_dml π g hg

end DML
