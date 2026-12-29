import BirationalNormal
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import GeometricFinite

/-! Descend a morphism through a proper birational map when it is
constant on the fibres and the target of the contraction is normal.
The reduced image of the pair of maps gives the descended graph. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {X Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (τ : Z ⟶ Sp K)
    [IsProper π] [IsProper ρ] [IsProper τ]
    (s : X ⟶ Y) (h : X ⟶ Z)
    (hs : s ≫ ρ = π) (hh : h ≫ τ = π)
    (hb : Birat s) (hn : ∀ z : Y, IsIntegrallyClosed (Y.Os z))
    (hconst : ∀ x x' : X, s x = s x' →
      (pullback.lift s h (hs.trans hh.symm)) x = (pullback.lift s h (hs.trans hh.symm)) x')

include hs hh hb hn hconst

theorem proper_fibre_descend : ∃ g : Y ⟶ Z, g ≫ τ = ρ ∧ s ≫ g = h := by
  let W := pullback ρ τ
  let a := pullback.fst ρ τ
  let b := pullback.snd ρ τ
  let v : X ⟶ W := pullback.lift s h (hs.trans hh.symm)
  have ha : v ≫ a = s := pullback.lift_fst ..
  have hbb : v ≫ b = h := pullback.lift_snd ..
  have : IsProper (v ≫ a ≫ ρ) := by
    rw [← Category.assoc,ha,hs]
    infer_instance
  have : IsSeparated (a ≫ ρ) := inferInstance
  have : IsProper v := IsProper.of_comp v (a ≫ ρ)
  have : IsIntegral v.image := isIntegral_image v
  let u := v.toImage
  let i := v.imageι
  let p := i ≫ a
  let q := i ≫ b
  have hup : u ≫ p = s := by rw [← Category.assoc,v.toImage_imageι,ha]
  have huq : u ≫ q = h := by rw [← Category.assoc,v.toImage_imageι,hbb]
  have : IsProper (u ≫ i) := by
    rw [show u ≫ i = v from v.toImage_imageι]
    infer_instance
  have : IsProper u := IsProper.of_comp u i
  have : IsDominant u := inferInstance
  have : AlgebraicGeometry.Surjective u := ⟨range_eq_univ.mp (u.isClosedMap.isClosed_range.closure_eq.symm.trans
    u.denseRange.closure_range)⟩
  have : IsProper p := inferInstanceAs (IsProper (v.imageι ≫ a))
  have hpinj : Injective p := by
    intro z z' he
    obtain ⟨x,rfl⟩ := u.surjective z
    obtain ⟨x',rfl⟩ := u.surjective z'
    have hσ : s x = s x' := by simpa only [← Scheme.Hom.comp_apply,hup] using he
    apply i.isEmbedding.injective
    change (u ≫ i) x = (u ≫ i) x'
    rw [show u ≫ i = v from v.toImage_imageι]
    exact hconst x x' hσ
  have : LocallyQuasiFinite p := LocallyQuasiFinite.of_finite_preimage_singleton _
    (fun _ => (Set.finite_singleton _).preimage hpinj.injOn)
  have : IsFinite p := IsFinite.of_isProper_of_locallyQuasiFinite _
  have : IsDominant s := hb.isDominant
  have : IsDominant p := by
    have : IsDominant (u ≫ p) := hup ▸ inferInstance
    exact IsDominant.of_comp u p
  have hbir : Birat p := by
    apply birat_iff_bijective_mapFn.mpr
    refine ⟨p.mapFn.injective,?_⟩
    intro z
    obtain ⟨y,hy⟩ := hb.bijective_mapFn.surjective (u.mapFn z)
    refine ⟨y,u.mapFn.injective ?_⟩
    rw [← RingHom.comp_apply,← Scheme.Hom.mapFn_comp]
    have aux (r : X ⟶ Y) [IsDominant r] (he : r = s) :
        r.mapFn y = u.mapFn z := by subst r; exact hy
    exact aux _ hup
  have := integral_birat_iso hn p hbir
  refine ⟨inv p ≫ q,?_,?_⟩
  · have hcomm : q ≫ τ = p ≫ ρ := by
      unfold q p
      rw [Category.assoc,Category.assoc,pullback.condition]
    rw [Category.assoc,hcomm,IsIso.inv_hom_id_assoc]
  · rw [← hup,Category.assoc,IsIso.hom_inv_id_assoc,huq]

end DML
