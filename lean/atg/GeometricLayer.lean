module

public import PrimeChainExclusion
public import LayerCurve
public import SurfaceStatement

/-! The actual arithmetic layers become distinct prime curves over
the algebraic closure, with non-general-type normalizations. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry
open Ramification

theorem geometric_layer {K : Type} [Field K] {X C : Scheme.{0}}
    (π : X ⟶ Sp K) (j : C ⟶ X) [IsClosedImmersion j]
    [GeometricallyIntegral (j ≫ π)] [LocallyOfFiniteType (j ≫ π)]
    (hd : topologicalKrullDim C = 1) (hn : ¬ GeomLogGeneral (j ≫ π) ∅) :
    ∃ y : geom π, height y = 1 ∧ closure {y} = geomProj π ⁻¹' range j ∧
      ¬ LogGeneral (incl y ≫ geomπ π) ∅ := by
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
  obtain ⟨u,hu,hr'⟩ := Resolves.transport (π := geomπ π) (D := ∅) hr hp
  apply hn
  change LogGeneral (geomπ q) ∅
  rw [← eq]
  refine ⟨V,u,hr',?_⟩
  rw [← Category.assoc,hu,Category.assoc]
  exact hbig

namespace ArithmeticCandidate
variable (t : ArithmeticCandidate) [IsProjective t.r.c.π]

theorem layer_prime (n : ℕ) :
    ∃ y : geom t.r.c.π, height y = 1 ∧
      closure {y} = geomProj t.r.c.π ⁻¹' (t.r.c.chain.layer n).carrier ∧
      ¬ LogGeneral (incl y ≫ geomπ t.r.c.π) ∅ := by
  obtain ⟨C,k,_,hk,_,_,_,Y,ρ,j,_,_,_,_,he,hd,hn⟩ := t.layer_curve n
  have := IsProjective.isProper t.r.c.π
  have := IsProjective.isProper ρ
  have := GeometricallyIntegral.isIntegral_of_subsingleton ρ
  have : IsProper (j ≫ ρ) := by rw [he]; infer_instance
  have := IsProper.of_comp j ρ
  have := surjective_of_isDominant_of_isClosed_range j j.isClosedMap.isClosed_range
  have : IsClosedImmersion j := .of_isPreimmersion _ j.isClosedMap.isClosed_range
  have := isIso_of_isClosedImmersion_of_surjective j
  let v := inv j ≫ k
  have hv : v ≫ t.r.c.π = ρ := by
    unfold v
    rw [Category.assoc,← he,IsIso.inv_hom_id_assoc]
  have hvr : range v = (t.r.c.chain.layer n).carrier := by
    change range (⇑k ∘ ⇑(inv j)) = _
    rw [range_comp,(inv j).surjective.range_eq,image_univ,hk]
  rw [j.surjective.range_eq,compl_univ] at hn
  rw [← hvr]
  have : GeometricallyIntegral (v ≫ t.r.c.π) := by rw [hv]; infer_instance
  exact geometric_layer t.r.c.π v hd (by rwa [hv])


def layerPoint (n : ℕ) : geom t.r.c.π := (t.layer_prime n).choose

abbrev geometricMap : geom t.r.c.π ⟶ geom t.r.c.π :=
  Extension.baseMap t.r.c.π t.r.c.f t.r.c.over (geomBase t.K)

theorem layerPoint_height (n : ℕ) : height (t.layerPoint n) = 1 :=
  (t.layer_prime n).choose_spec.1

theorem layerPoint_closure (n : ℕ) :
    closure {t.layerPoint n} = geomProj t.r.c.π ⁻¹' (t.r.c.chain.layer n).carrier :=
  (t.layer_prime n).choose_spec.2.1

theorem layerPoint_low (n : ℕ) :
    ¬ LogGeneral (incl (t.layerPoint n) ≫ geomπ t.r.c.π) ∅ :=
  (t.layer_prime n).choose_spec.2.2

theorem layerPoint_injective : Function.Injective t.layerPoint := by
  intro i j e
  apply t.r.c.different
  apply (geomProj t.r.c.π).surjective.preimage_injective
  rw [← t.layerPoint_closure,← t.layerPoint_closure,e]

theorem layerPoint_step (n : ℕ) :
    t.geometricMap (t.layerPoint (n+1)) = t.layerPoint n := by
  have := IsProjective.isProper t.r.c.π
  have : IsProper (t.r.c.f ≫ t.r.c.π) := by rw [t.r.c.over]; infer_instance
  have := IsProper.of_comp t.r.c.f t.r.c.π
  have sq := Extension.square t.r.c.π t.r.c.f t.r.c.over (geomBase t.K)
  have e := Scheme.image_preimage_eq_of_isPullback sq (t.r.c.chain.layer (n+1)).carrier
  have hcl := t.r.c.f.isClosedMap _ (t.r.c.chain.layer (n+1)).minimal.closed
  have hstep := t.r.c.chain.link n
  rw [hcl.closure_eq] at hstep
  change t.geometricMap '' (geomProj t.r.c.π ⁻¹' (t.r.c.chain.layer (n+1)).carrier) =
    geomProj t.r.c.π ⁻¹' (t.r.c.f '' (t.r.c.chain.layer (n+1)).carrier) at e
  rw [hstep,← t.layerPoint_closure,← t.layerPoint_closure] at e
  have h : IsGenericPoint (t.layerPoint (n+1)) (closure {t.layerPoint (n+1)}) := rfl
  have he := h.image t.geometricMap.continuous
  rw [e,isClosed_closure.closure_eq] at he
  exact he.eq (show IsGenericPoint (t.layerPoint n) (closure {t.layerPoint n}) from rfl)

end ArithmeticCandidate
end DML
