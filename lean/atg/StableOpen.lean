import DenseReturn
import SmoothAll
import CanonicalOpen

/-! An invariant dense smooth locus suffices for surface DML.
In particular the pluricanonical result now holds for arbitrary
extensions of any characteristic-zero field. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function Set
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}

theorem visits_of_smooth_open (π : X ⟶ Sp K) [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ X) (hf : f ≫ π = π)
    (U : X.Opens) (hm : MapsTo f U U) (hs : ∀ x ∈ U, f.SmoothAt x)
    (x : X) (hx : x ∈ U) (Y : Set X) (hy : IsClosed Y) : Visits f x Y := by
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  let g := f.resLE U U hm
  have he : g ≫ U.ι = U.ι ≫ f := f.resLE_comp_ι hm
  have : Smooth g := by
    apply Scheme.Hom.smooth_iff_forall_smoothAt.mpr
    intro z
    apply Scheme.Hom.SmoothAt.of_comp (g := U.ι) _ (U.ι.etaleAt _)
    rw [he]
    exact (U.ι.smoothAt z).comp (hs _ z.property)
  have hq : g ≫ U.ι ≫ π = U.ι ≫ π := by rw [← Category.assoc,he,Category.assoc,hf]
  let z : U.toScheme := ⟨x,hx⟩
  exact (lift_visits U.ι he z Y).mp (smooth_dml _ g hq z _ (hy.preimage U.ι.continuous))

theorem stable_open_field_dml (π : X ⟶ Sp K) [LocallyOfFiniteType π] [QuasiCompact π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (U : X.Opens) (hu : Dense (U : Set X))
    (hm : MapsTo f U U) (hs : ∀ x ∈ U, f.SmoothAt x) : FieldDML π f hf := by
  apply FieldDML.of_extension
  intro L _ e x Y hy
  have : CharZero L := charZero_of_injective_ringHom (Sp.pre e).injective
  let j := pullback.fst π e
  let q := pullback.snd π e
  let g := Extension.baseMap π f hf e
  let V := j ⁻¹ᵁ U
  have sc : Semiconj j g f := fun y => by
    rw [← Scheme.Hom.comp_apply,← (Extension.square π f hf e).w,Scheme.Hom.comp_apply]
  have hm' : MapsTo g V V := by
    intro y h
    change j (g y) ∈ U
    rw [sc]
    exact hm h
  have hs' : ∀ y ∈ V, g.SmoothAt y := fun y h =>
    Scheme.Hom.SmoothAt.baseChange (Extension.square π f hf e) (hs _ h)
  by_contra hb
  obtain ⟨n,hn⟩ := bad_projection π hd f hf e _ _ hy hb U hu
  apply hb
  apply Visits.of_shift n
  apply visits_of_smooth_open q g (Extension.over π f hf e) V hm' hs' _ _ _ hy
  change j ((⇑g)^[n] x) ∈ U
  rwa [sc.iterate_right]

/-- No finite generation or geometric integrality hypothesis. -/
theorem pluricanonical_field_dml [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π] [Smooth π] (hd : topologicalKrullDim X ≤ 2)
    (he : QEff (canonical π)) (f : X ⟶ X) (hf : f ≫ π = π) : FieldDML π f hf := by
  by_cases h : IsDominant f
  · obtain ⟨U,hu,hinv,het⟩ := canonical_open π he f hf
    exact stable_open_field_dml π hd f hf U (U.isOpen.dense hu)
      (fun x hx => (hinv x).mpr hx) (fun x hx => (het x hx).smoothAt)
  · exact nondominant_field_dml π hd f hf h

end DML
