import RuledCoverSections
import FiniteCurveReducedChange
import SectionFibreMapIso

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Vojta.Geometry DML.ProjectivePlane

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem etale_of_product_missing_point {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {T D : Scheme.{0}} [AlgebraicGeometry.IsReduced T]
    (δ : D ⟶ Sp K) [IsProjective δ]
    (q : T ⟶ D) [IsFinite q] [Flat q]
    (j : T ⟶ (pullback δ (lineBase K) : Scheme)) [IsClosedImmersion j]
    (hq : j ≫ pullback.fst δ (lineBase K) = q)
    (c : source K) (hc : c ∉ range (⇑(j ≫ pullback.snd δ (lineBase K)))) :
    Etale q := by
  have := IsProjective.isProper δ
  have := IsProjective.isProper (lineBase K)
  have := LocallyOfFiniteType.jacobsonSpace (lineBase K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (lineBase K)
  have := LocallyOfFiniteType.isLocallyNoetherian δ
  have : IsProper (q ≫ δ) := inferInstance
  let r := j ≫ pullback.snd δ (lineBase K)
  have hr : r ≫ lineBase K = q ≫ δ := by
    rw [Category.assoc,← pullback.condition,← Category.assoc,hq]
  have : IsProper (r ≫ lineBase K) := hr ▸ inferInstance
  have : IsProper r := IsProper.of_comp r (lineBase K)
  have hf := finite_closed_curve (Line.source_dim K) r.isClosedMap.isClosed_range
    (fun h => hc (h.ge (mem_univ _)))
  apply Scheme.Hom.etale_iff_forall_etaleAt.mpr
  intro t
  let c₀ := r t
  have hclosed : IsClosed {c₀} := hf.2 (mem_range_self _)
  have hclosed' : IsClosed (range (⇑r) \ {c₀}) :=
    by
      have hf' : (range (⇑r) \ {c₀}).Finite := hf.1.subset sdiff_subset
      have he : (⋃ y ∈ (range (⇑r) \ {c₀}), ({y} : Set (source K))) = range (⇑r) \ {c₀} := by ext y; simp
      rw [← he]
      exact hf'.isClosed_biUnion (fun y hy => hf.2 hy.1)
  let U : T.Opens := ⟨(⇑r) ⁻¹' (range (⇑r) \ {c₀})ᶜ,hclosed'.isOpen_compl.preimage r.continuous⟩
  let t' : U.toScheme := ⟨t,by change r t ∉ range (⇑r) \ {r t}; simp⟩
  let v := U.ι ≫ q
  have hv : ∀ y : U.toScheme, (U.ι ≫ r) y = c₀ := by
    intro y
    have hh := y.property
    change r y.val ∉ range (⇑r) \ {c₀} at hh
    by_contra hn
    exact hh ⟨mem_range_self _,hn⟩
  let k := pointOfClosedPoint (lineBase K) c₀ hclosed
  have hk : k ≫ lineBase K = 𝟙 _ := pointOfClosedPoint_comp ..
  have hkc : ∀ z : Sp K, k z = c₀ := fun z => by
    rw [Subsingleton.elim z (closedPoint K)]
    exact pointOfClosedPoint_apply ..
  have : AlgebraicGeometry.IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have hrv : U.ι ≫ r = v ≫ δ ≫ k := by
    have : LocallyOfFiniteType (U.ι ≫ r ≫ lineBase K) := by rw [hr]; infer_instance
    apply ext_of_apply_eq (lineBase K) univ isOpen_univ.isLocallyClosed dense_univ
    · intro y _ _
      rw [hv,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hkc]
    · simp only [Category.assoc,hr,hk,Category.comp_id,v]
  let s : D ⟶ (pullback δ (lineBase K) : Scheme) :=
    pullback.lift (𝟙 _) (δ ≫ k) (by rw [Category.id_comp,Category.assoc,hk,Category.comp_id])
  have hs : v ≫ s = U.ι ≫ j := by
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,Category.comp_id,Category.assoc,hq]
    · rw [Category.assoc,pullback.lift_snd,← hrv]
      exact (Category.assoc ..).symm
  have : Mono (v ≫ s) := hs ▸ inferInstanceAs (Mono (U.ι ≫ j))
  have : Mono v := mono_of_mono v s
  have : FormallyUnramified v := inferInstance
  have : LocallyOfFinitePresentation q := inferInstance
  have : LocallyOfFinitePresentation v := inferInstanceAs (LocallyOfFinitePresentation (U.ι ≫ q))
  have : Etale v := Etale.of_formallyUnramified_of_flat _
  have hv' : q.EtaleAt (U.ι t') := Scheme.Hom.EtaleAt.of_open (v.etaleAt t')
  exact hv'

end DML.Ramification
