module

public import PlaneGeometry
public import RationalVertices
public import DirectCandidate
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Vojta.Geometry

theorem direct_open_candidate {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) [IsDominant f] (hf : f ≫ base K = base K)
    {z : space K} (hz : z ∈ DML.Graph.rational (base K))
    {Z : Set (space K)} (hZ : IsClosed Z) (bad : ¬ Visits f z Z)
    {D : Set (space K)} (hD : IsClosed D) (hinv : (⇑f) ⁻¹' D = D) (hoff : z ∉ D) :
    ∃ c : Candidate K, HasSectionAt c.π c.x ∧
      ∃ j : c.X ⟶ space K, IsOpenImmersion j ∧ j ≫ base K = c.π ∧
        Set.range j = Dᶜ ∧ c.f ≫ j = j ≫ f ∧ j c.x = z := by
  classical
  let U : (space K).Opens := ⟨Dᶜ,hD.isOpen_compl⟩
  let j := U.ι
  have hr : range j = Dᶜ := U.range_ι
  have hsub : range (j ≫ f) ⊆ range j := by
    rw [hr]
    rintro _ ⟨w,rfl⟩
    change f (j w) ∉ D
    have hw : j w ∉ D := w.property
    exact fun hh => hw (hinv ▸ (show j w ∈ (⇑f) ⁻¹' D from hh))
  let g := IsOpenImmersion.lift j (j ≫ f) hsub
  have hg : g ≫ j = j ≫ f := IsOpenImmersion.lift_fac ..
  obtain ⟨a,ha,ha'⟩ := hz
  have hs : range a.hom ⊆ range j := by
    rw [hr]
    rintro _ ⟨w,rfl⟩
    rw [show a.hom w = z from (congrArg a.hom (Subsingleton.elim w _) ).trans ha']
    exact hoff
  let v := IsOpenImmersion.lift j a.hom hs
  have hv : v ≫ j = a.hom := IsOpenImmersion.lift_fac ..
  let w : Sp K := IsLocalRing.closedPoint K
  have hw : j (v w) = z := by rw [← Scheme.Hom.comp_apply,hv]; exact ha'
  have : Nonempty U.toScheme := ⟨v w⟩
  have := integral K
  have := isIntegral_of_isOpenImmersion j
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base K)
  have : QuasiCompact j := by infer_instance
  have := IsQuasiProjective.of_isImmersion j
  have := IsQuasiProjective.comp j (base K)
  have hnorm (x : U.toScheme) : IsIntegrallyClosed (U.toScheme.Os x) := by
    have := normal_of_smooth (base K) (j x)
    exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective _ (j.bijective_mapOs_flat x))
  have : IsDominant j := by
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range,hr]
    exact (U.isOpen.dense ⟨z,hoff⟩).closure_eq
  have : IsDominant (g ≫ j) := by rw [hg]; infer_instance
  have : IsDominant g := IsDominant.of_comp_of_isOpenImmersion g j
  have hbase : g ≫ (j ≫ base K) = j ≫ base K := by
    rw [← Category.assoc,hg,Category.assoc,hf]
  have hvbad : ¬ Visits g (v w) (j ⁻¹' Z) := by
    intro hh
    have hh' := (lift_visits j hg _ Z).mp hh
    rw [hw] at hh'
    exact bad hh'
  have hvsec : HasSectionAt (j ≫ base K) (v w) := by
    refine ⟨⟨v,?_⟩,w,rfl⟩
    rw [← Category.assoc,hv,ha]
  exact direct_candidate (j ≫ base K)
    (j.isEmbedding.isInducing.topologicalKrullDim_le.trans (surface K).le)
    hnorm g hbase (v w) _ (hZ.preimage j.continuous) hvbad
    (fun X π k x => HasSectionAt π x ∧ ∃ i : X ⟶ space K, IsOpenImmersion i ∧
      i ≫ base K = π ∧ Set.range i = Dᶜ ∧ k ≫ i = i ≫ f ∧ i x = z)
    ⟨hvsec,j,inferInstance,rfl,hr,hg,hw⟩

end DML.ProjectivePlane
