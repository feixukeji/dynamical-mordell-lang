module

public import PlaneGeometry
public import RationalVertices
public import Remaining
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Vojta.Geometry

theorem open_candidate {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) [IsDominant f] (hf : f ≫ base K = base K)
    {z : space K} (hz : z ∈ DML.Graph.rational (base K))
    {Z : Set (space K)} (hZ : IsClosed Z) (bad : ¬ Visits f z Z)
    {D : Set (space K)} (hD : IsClosed D) (hinv : (⇑f) ⁻¹' D = D) (hoff : z ∉ D) :
    ∃ c : Candidate K, HasSectionAt c.π c.x ∧
      ∃ (j : c.X ⟶ space K) (n : ℕ), IsOpenImmersion j ∧ 0 < n ∧
        j ≫ base K = c.π ∧ Set.range j = Dᶜ ∧ c.f ≫ j = j ≫ morphismIterate f n := by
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
  obtain ⟨c,hc,j',n,hj,hn,hjπ,hjf⟩ := candidate_of_normal_orbit_over (j ≫ base K)
    (j.isEmbedding.isInducing.topologicalKrullDim_le.trans (surface K).le)
    hnorm g hbase (v w) _ (hZ.preimage j.continuous) hvbad
    (fun X π k => ∃ (i : X ⟶ U.toScheme) (n : ℕ), IsIso i ∧ 0 < n ∧
      i ≫ (j ≫ base K) = π ∧ k ≫ i = i ≫ morphismIterate g n)
    (fun n hn => ⟨𝟙 _,n,inferInstance,hn,by simp,by simp⟩)
  have := hj
  refine ⟨c,hc hvsec,j' ≫ j,n, inferInstance,hn,?_,?_,?_⟩
  · rw [Category.assoc,hjπ]
  · rw [← hr]
    have : AlgebraicGeometry.Surjective j' := inferInstance
    change range ((⇑j) ∘ (⇑j')) = range (⇑j)
    rw [Function.Surjective.range_comp j'.surjective]
  · rw [← Category.assoc,hjf,Category.assoc]
    -- commute iterate with inclusion
    have hi : ∀ n, morphismIterate g n ≫ j = j ≫ morphismIterate f n := by
      intro m
      induction m with
      | zero => simp [morphismIterate]
      | succ m ih =>
        change (morphismIterate g m ≫ g) ≫ j = j ≫ (morphismIterate f m ≫ f)
        rw [Category.assoc, hg, ← Category.assoc, ih, Category.assoc]
    rw [hi,← Category.assoc]

end DML.ProjectivePlane
