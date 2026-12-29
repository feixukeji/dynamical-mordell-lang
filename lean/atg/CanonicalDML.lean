import CanonicalOpen
import Postcritical
import SurfaceStatement

/-! DML for smooth projective geometrically integral surfaces of
nonnegative Kodaira dimension over finitely generated fields. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}

theorem canonical_confined [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [Smooth π] [IsProper π] (he : QEff (canonical π))
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) : Confined X f := by
  obtain ⟨U,⟨z,hz⟩,hinv,het⟩ := canonical_open π he f hf
  refine ⟨(U : Set X)ᶜ,U.isOpen.isClosed_compl,fun h => ?_,?_,?_⟩
  · exact (show z ∈ (U : Set X)ᶜ from h.ge trivial) hz
  · exact fun x hx hu => hx ((hinv x).mp hu)
  · exact fun x hx => (het x ((hinv x).mp (not_not.mp hx))).smoothAt

theorem ArithmeticCandidate.not_effective_canonical (t : ArithmeticCandidate)
    [Smooth t.r.c.π] [IsProjective t.r.c.π] : ¬ QEff (canonical t.r.c.π) := by
  have := IsProjective.isProper t.r.c.π
  exact fun he => t.not_confined (canonical_confined t.r.c.π he t.r.c.f t.r.c.over)

theorem pluricanonical_rational (fg : (⊤ : IntermediateField ℚ K).FG)
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (hd : topologicalKrullDim X ≤ 2) (he : QEff (canonical π))
    (f : X ⟶ X) (hf : f ≫ π = π) (u : sectionsOf π) (z : Sp K) (Y : Set X)
    (hy : IsClosed Y) : Visits f (u.val z) Y := by
  have := IsProjective.isProper π
  have := IsProjective.isQuasiProjective π
  have := qp_noetherian π
  by_cases h : IsDominant f
  · exact postcritical_dml fg π hd (normal_of_smooth π) f hf
      (canonical_confined π he f hf) u z Y hy
  · exact nondominant_surface f hd h _ Y hy

theorem pluricanonical_dml (fg : (⊤ : IntermediateField ℚ K).FG)
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (hd : topologicalKrullDim X ≤ 2) (he : QEff (canonical π))
    (f : X ⟶ X) (hf : f ≫ π = π) : SchemeDML f := by
  have := IsProjective.isProper π
  have := IsProjective.isQuasiProjective π
  have := qp_noetherian π
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  intro x Y hy
  by_contra hb
  obtain ⟨n,hx,bad⟩ := closed_tail hd f hy hb
  let y := (⇑f)^[n] x
  let L := X.residueField y
  let i : Sp L ⟶ X := X.fromSpecResidueField y
  let a := i ≫ π
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsFinite a := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr
    (locallyOfFiniteType_comp i π)
  have : CharZero L := charZero_of_injective_ringHom (Sp.pre a).injective
  let j := pullback.fst π a
  let q := pullback.snd π a
  have sq : IsPullback j q π a := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : AlgebraicGeometry.Surjective a := ⟨Function.surjective_to_subsingleton _⟩
  have : IsDominant j := ⟨j.surjective.denseRange⟩
  obtain ⟨d,hr⟩ := smooth_rank π
  have hq : QEff (canonical q) :=
    (canonical_baseChange sq ⟨d,hr.rdim⟩).qEff_iff.mpr (he.pull j)
  let u : sectionsOf q := ⟨sq.lift i (𝟙 _) (by rw [Category.id_comp]),sq.lift_snd ..⟩
  have hu : u.val ≫ j = i := sq.lift_fst ..
  let z : Sp L := Classical.ofNonempty
  have hpt : j (u.val z) = y := by
    rw [← Scheme.Hom.comp_apply,hu]
    exact X.fromSpecResidueField_apply y z
  have h := pluricanonical_rational (fg_of_finite_base fg a) q
    ((Extension.dimension π a j q sq).le.trans hd) hq _ (Extension.over π f hf a) u z _
    (hy.preimage j.continuous)
  apply bad
  change Visits f y Y
  rw [← hpt]
  exact (lift_visits j (Extension.square π f hf a).w.symm (u.val z) Y).mp h

end DML
