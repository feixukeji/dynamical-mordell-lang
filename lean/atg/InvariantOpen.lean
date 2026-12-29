import BirationalDML
import Wandering

/-! Deleting a backward-invariant closed subset cannot remove all
dense critical values of a candidate. Work on the invariant open,
where the original rational orbit eventually lies. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Function Order
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]

theorem critical_in_open_of_bad (fg : (⊤ : IntermediateField ℚ K).FG)
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 2)
    (norm : ∀ x, IsIntegrallyClosed (X.Os x)) (f : X ⟶ X) (hπ : f ≫ π = π)
    (u : sectionsOf π) (z₀ : Sp K) (Y : Set X) (hy : IsClosed Y)
    (hb : ¬ Visits f (u.val z₀) Y)
    (U : X.Opens) (hne : (U : Set X).Nonempty) (hf : MapsTo f U U) :
    ∃ x ∈ U, ¬ f.SmoothAt x ∧ hull f (f x) = univ := by
  have := qp_noetherian π
  let j := U.ι
  have hsub : range (j ≫ f) ⊆ range j := by
    rw [show range j = (U : Set X) from U.range_ι]
    rintro _ ⟨w,rfl⟩
    exact hf w.property
  let g := IsOpenImmersion.lift j (j ≫ f) hsub
  have hg : g ≫ j = j ≫ f := IsOpenImmersion.lift_fac ..
  have hcomm : Semiconj j g f := fun w => by
    rw [← Scheme.Hom.comp_apply,hg,Scheme.Hom.comp_apply]
  have : Nonempty U.toScheme := Set.nonempty_coe_sort.mpr hne
  have := isIntegral_of_isOpenImmersion j
  have := IsQuasiProjective.of_isImmersion j
  have hn (x : U.toScheme) : IsIntegrallyClosed (U.toScheme.Os x) := by
    have := norm (j x)
    exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective _ (j.bijective_mapOs_flat x))
  have hbase : g ≫ j ≫ π = j ≫ π := by rw [← Category.assoc,hg,Category.assoc,hπ]
  have hd : DenseRange (fun n : ℕ => (⇑f)^[n] (u.val z₀)) :=
    denseRange_iff_closure_range.mpr (of_not_not fun he => hb (nondense_dml hdim f.continuous he hy))
  obtain ⟨n,hnU⟩ := hd.exists_mem_open U.isOpen hne
  let a : sectionsOf π := ⟨u.val ≫ morphismIterate f n,by
    rw [Category.assoc,iterate_over f π hπ,u.property]⟩
  have ha : a.val z₀ = (⇑f)^[n] (u.val z₀) := (Scheme.Hom.comp_apply _ _ _).trans
    (iterate_apply _ _ _)
  have hs : range a.val ⊆ range j := by
    rw [show range j = (U : Set X) from U.range_ι]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z z₀,ha]
    exact hnU
  let v := IsOpenImmersion.lift j a.val hs
  have hv : v ≫ j = a.val := IsOpenImmersion.lift_fac ..
  have bad : ¬ Confined U.toScheme g := by
    intro conf
    have h := postcritical_dml fg (j ≫ π)
      (j.isEmbedding.isInducing.topologicalKrullDim_le.trans hdim) hn g hbase conf
      ⟨v,by rw [← Category.assoc,hv,a.property]⟩ z₀ _ (hy.preimage j.continuous)
    have h' := (lift_visits j hg (v z₀) Y).mp h
    rw [← Scheme.Hom.comp_apply,hv,ha] at h'
    exact hb (Visits.of_shift n h')
  have := qp_noetherian (j ≫ π)
  obtain ⟨x,hx,hden⟩ := dense_critical_value _ bad
  refine ⟨j x,x.property,fun h => hx ?_,?_⟩
  · apply Scheme.Hom.SmoothAt.of_comp (g := j) _ (j.etaleAt _)
    rw [hg]
    exact (j.smoothAt x).comp h
  · have he : range j ⊆ hull f (f (j x)) := by
      apply range_subset_iff.mpr
      have hinc : hull g (g x) ⊆ j ⁻¹' hull f (f (j x)) := by
        apply hull_subset (isClosed_closure.preimage j.continuous)
        intro k
        rw [mem_preimage,hcomm.iterate_right k,hcomm]
        exact in_hull _ _ _
      intro w
      exact hinc (hden.ge (mem_univ w))
    rw [show range j = (U : Set X) from U.range_ι] at he
    exact eq_univ_of_univ_subset ((U.isOpen.dense hne).closure_eq ▸
      closure_minimal he isClosed_closure)

theorem birational_dml_of_finite_contractions (fg : (⊤ : IntermediateField ℚ K).FG)
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X ≤ 2)
    (hn : ∀ x, IsIntegrallyClosed (X.Os x)) (f : X ⟶ X) (hπ : f ≫ π = π)
    (hb : Birat f) (hfin : (contractedToDense f).Finite)
    (u : sectionsOf π) (z : Sp K) (Y : Set X) (hy : IsClosed Y) :
    Visits f (u.val z) Y := by
  have := qp_noetherian π
  have := IsQuasiProjective.isSeparated π
  have := IsQuasiProjective.locallyOfFiniteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  have : IsSeparated (f ≫ π) := by rw [hπ]; infer_instance
  have := IsSeparated.of_comp f π
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation f := Scheme.Hom.fp_iff_forall_fpAt.mpr fun x =>
    Scheme.Hom.FPAt.of_comp (g := π) (by rw [hπ]; exact π.fpAt _) (π.fpAt _)
  obtain ⟨U,hU,hm,none⟩ := deletion_open f hn hb hfin
  by_contra hbad
  obtain ⟨x,hx,hc,hden⟩ := critical_in_open_of_bad fg π hd hn f hπ u z Y hy hbad U hU hm
  have hcl := birat_critical_closed π hd hn f hπ hb x hc
  obtain ⟨w,hw,he,hnc⟩ := nonclosed_in_open f U x hx (fun h =>
    hc (qp_birat_smooth π hn f hπ hb x h))
  exact none w hw ⟨hnc,1,by rw [iterate_one,he]; exact hcl,by rw [iterate_one,he]; exact hden⟩

namespace ArithmeticCandidate
variable (t : ArithmeticCandidate)

theorem layer_bad : ¬ Visits t.r.c.f (t.r.u.val t.r.z) (t.r.c.chain.layer 0).carrier := by
  rw [t.r.point]
  have hh := t.r.c.aperiodic (a := 1) Nat.zero_lt_one 0 0
  simp only [one_mul,Nat.add_zero] at hh
  exact hh (t.r.c.chain.layer 0).minimal.hits

theorem infinite_contractions (hb : Birat t.r.c.f) : (contractedToDense t.r.c.f).Infinite :=
  fun h => t.layer_bad (birational_dml_of_finite_contractions t.fg t.r.c.π t.r.c.dim.le
    t.r.c.normal t.r.c.f t.r.c.over hb h t.r.u t.r.z _ (t.r.c.chain.layer 0).minimal.closed)

theorem critical_in_open (U : t.r.c.X.Opens) (hne : (U : Set t.r.c.X).Nonempty)
    (hf : MapsTo t.r.c.f U U) :
    ∃ x ∈ U, ¬ t.r.c.f.SmoothAt x ∧ hull t.r.c.f (t.r.c.f x) = univ := by
  exact critical_in_open_of_bad t.fg t.r.c.π t.r.c.dim.le t.r.c.normal t.r.c.f t.r.c.over
    t.r.u t.r.z _ (t.r.c.chain.layer 0).minimal.closed t.layer_bad U hne hf

theorem contraction_in_open (hb : Birat t.r.c.f)
    (U : t.r.c.X.Opens) (hne : (U : Set t.r.c.X).Nonempty) (hf : MapsTo t.r.c.f U U) :
    ∃ (C : IrreducibleCloseds t.r.c.X) (q : t.r.c.X), height C = 1 ∧ ((C : Set t.r.c.X) ∩ U).Nonempty ∧
      t.r.c.f '' (C : Set t.r.c.X) = {q} ∧ q ∈ U ∧ IsClosed {q} ∧
      hull t.r.c.f q = univ ∧ Function.Injective (fun n : ℕ => (⇑t.r.c.f)^[n] q) := by
  obtain ⟨x,hu,hx,hd⟩ := t.critical_in_open U hne hf
  obtain ⟨hc,C,hC,he,hu'⟩ := birat_critical_curve_in t.r.c.π t.r.c.dim.le t.r.c.normal
    t.r.c.f t.r.c.over hb x hx U hu
  have hne : Nontrivial t.r.c.X :=
    ⟨t.r.c.x,t.r.c.f t.r.c.x,fun e => Nat.zero_ne_one (t.r.c.distinct (show (⇑t.r.c.f)^[0] t.r.c.x =
      (⇑t.r.c.f)^[1] t.r.c.x from e))⟩
  exact ⟨C,_,hC,hu',he,hf hu,hc,hd,dense_closed_wanders t.r.c.π _ t.r.c.over _ hc hd hne⟩

end ArithmeticCandidate
end DML
