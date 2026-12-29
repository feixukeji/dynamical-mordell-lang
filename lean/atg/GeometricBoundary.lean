module

public import GeometricLayer
public import PrimeTransport

/-! Retain the actual marked divisor while identifying the
geometric fibre of a compactified layer with a prime curve. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry
open Ramification

theorem geometric_boundary {K : Type} [Field K] {X C : Scheme.{0}}
    (π : X ⟶ Sp K) (j : C ⟶ X) [IsClosedImmersion j]
    [GeometricallyIntegral (j ≫ π)] [LocallyOfFiniteType (j ≫ π)]
    (hd : topologicalKrullDim C = 1) (D : Set X)
    (hn : ¬ GeomLogGeneral (j ≫ π) (j ⁻¹' D)) :
    ∃ y : geom π, height y = 1 ∧ closure {y} = geomProj π ⁻¹' range j ∧
      ¬ LogGeneral (incl y ≫ geomπ π) ((⇑(incl y)) ⁻¹' ((⇑(geomProj π)) ⁻¹' D)) := by
  let q := j ≫ π
  let r := geomProj q
  have pb : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have sq : IsPullback r (geomπ q) q (geomBase K) := .of_hasPullback ..
  let i := pb.lift (r ≫ j) (geomπ q) (by rw [Category.assoc]; exact sq.w)
  have ei : i ≫ geomProj π = r ≫ j := pb.lift_fst ..
  have eq : i ≫ geomπ π = geomπ q := pb.lift_snd ..
  have sub : IsPullback r i j (geomProj π) :=
    IsPullback.of_bot (by rw [eq]; exact sq) ei.symm pb
  have : IsClosedImmersion i := MorphismProperty.of_isPullback sub
    (inferInstance : IsClosedImmersion j)
  have : AlgebraicGeometry.IsIntegral (geom q) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ sq
  let y := i (genericPoint (geom q))
  have hdim := (Extension.dimension q _ _ _ sq).trans hd
  have hy : height y = 1 := by
    unfold y
    rw [i.height_of_isClosedImmersion]
    have e := Scheme.dim_eq_height (x := genericPoint (geom q)) (fun z => genericPoint_specializes z)
    exact WithBot.coe_eq_coe.mp (e.symm.trans hdim)
  have hcl : closure {y} = range i := by
    have e := (genericPoint_spec (geom q)).image i.continuous
    rw [image_univ,i.isClosedMap.isClosed_range.closure_eq] at e
    exact e
  refine ⟨y,hy,hcl.trans (range_fst_of_isPullback sub.flip),?_⟩
  rintro ⟨V,p,hp,hbig⟩
  have hr : range (incl y) = range i := (locus_range y).trans hcl
  obtain ⟨u,hu,hr'⟩ := Resolves.transport (π := geomπ π) (D := (⇑(geomProj π)) ⁻¹' D) hr hp
  apply hn
  have hD : r ⁻¹' (⇑j ⁻¹' D) = (⇑i) ⁻¹' ((⇑(geomProj π)) ⁻¹' D) := by
    ext z
    simp only [mem_preimage,← Scheme.Hom.comp_apply,ei]
  change LogGeneral (geomπ q) (r ⁻¹' (⇑j ⁻¹' D))
  rw [← eq,hD]
  refine ⟨V,u,hr',?_⟩
  have he : (⇑u) ⁻¹' ((⇑i) ⁻¹' ((⇑(geomProj π)) ⁻¹' D)) =
      (⇑p) ⁻¹' ((⇑(incl y)) ⁻¹' ((⇑(geomProj π)) ⁻¹' D)) := by
    ext z
    simp only [mem_preimage,← Scheme.Hom.comp_apply,hu]
  rw [← Category.assoc,hu,Category.assoc,he]
  exact hbig

end DML
