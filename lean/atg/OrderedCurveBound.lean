module

public import OrderedGeneralType
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.ResolutionIndependence
public import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality

/-! The exceptional-locus estimate on each fixed ordered component,
projected to the original surface. Degrees here are the numerical
degrees used by curve_projection, without a change of field. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X W C : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral W]
    [AlgebraicGeometry.IsIntegral C]

omit [CharZero K] in
theorem degree_mono (p : C ⟶ Sp K) [IsProjective p] [SmoothOfRelativeDimension 1 p]
    {A B : C.Line} (he : QEff (B / A)) : degree A ≤ degree B := by
  have dim : topologicalKrullDim C = 1 := by
    obtain ⟨_,h⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
      (inferInstance : SmoothOfRelativeDimension 1 p)
    simpa using Pure.dim (show Pure p 1 from h)
  obtain ⟨m,hm,s,hs,x,hx⟩ := he
  have hne : s ≠ 0 := fun e => hx.ne_zero (congrFun e x)
  have h := degree_eq_zeros p dim hs hne
  rw [Numeric.power_degree p dim] at h
  have hn : 0 ≤ degree (B/A) :=
    nonneg_of_mul_nonneg_right ((Int.natCast_nonneg _).trans h.ge) (by exact_mod_cast hm : (0:ℤ) < m)
  have e := degree_mul p dim (B/A) A
  rw [div_mul_cancel] at e
  omega

theorem projected_bound (π : X ⟶ Sp K) [IsProjective π]
    (v : W ⟶ X) [IsFinite v] [IsDominant v] (hg : LogGeneral (v ≫ π) ∅)
    {H : X.Line} (ha : H.IsAmple) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ univ ∧ ∃ n : ℕ, 0 < n ∧
      ∀ {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D] (a : D ⟶ W)
        [SmoothOfRelativeDimension 1 (a ≫ v ≫ π)] [IsProjective (a ≫ v ≫ π)],
        (∃ x y, (a ≫ v) x ≠ (a ≫ v) y) → ¬ range (a ≫ v) ⊆ Z →
        degree ((a ≫ v).lineMap H) ≤ n * degree (canonical (a ≫ v ≫ π)) := by
  have := IsProjective.isProper π
  have : IsProjective (v ≫ π) := (isProjective_iff _).mpr
    ⟨(ha.pull_affine v).isQuasiProjective _,inferInstance⟩
  have := geom_integral_of_closed (v ≫ π)
  have hg' := (canonicalSpec.geom_iff (π := v ≫ π) isClosed_empty empty_ne_univ).mpr hg
  have e := (exceptional_valid (v ≫ π) isClosed_empty empty_ne_univ).props hg'
  let T := exceptional (v ≫ π) ∅
  obtain ⟨n,hn,h⟩ := e.slope (ha.pull_affine v)
  have ht : v '' T ≠ univ := by
    intro eq
    obtain ⟨z,hz,he⟩ := eq.ge (mem_univ (genericPoint X))
    have ez := IntegralFibers.incomparable v (genericPoint_specializes z)
      (v.genericPoint_map.trans he.symm)
    exact e.ne_univ (eq_univ_of_univ_subset fun w _ =>
      (genericPoint_specializes w).mem_closed e.closed (ez.symm ▸ hz))
  refine ⟨v '' T,v.isClosedMap _ e.closed,ht,n,hn,?_⟩
  intro D _ a _ hproj hnc havoid
  have := geom_integral_of_closed (a ≫ v ≫ π)
  have := IsProjective.isProper (a ≫ v ≫ π)
  have := IsProper.of_comp a (v ≫ π)
  have := Lang.curve_finMap (a ≫ v ≫ π) a (by
    obtain ⟨x,y,hxy⟩ := hnc
    exact ⟨x,y,fun he => hxy (congrArg v he)⟩)
  have := Lang.curve_nontrivial (a ≫ v ≫ π)
  have := QuasiCompact.compactSpace_of_compactSpace (a ≫ v ≫ π)
  have hsnc := Lang.curve_snc (a ≫ v ≫ π) (isClosed_empty.preimage a.continuous)
    (by rw [Set.preimage_empty]; exact empty_ne_univ)
  have ht' : a ⁻¹' T ≠ univ := by
    intro e'
    apply havoid
    rintro _ ⟨x,rfl⟩
    exact ⟨a x,e'.ge (mem_univ x),rfl⟩
  have hq := h a hsnc ((ha.pull_affine v).pull_affine a).big ht'
  have ecan : (logCanonical (a ≫ v ≫ π) (a ⁻¹' ∅)).Isomorphic
      (canonical (a ≫ v ≫ π)) := by
    rw [Set.preimage_empty,logCanonical]
    exact ((LineBundle.Isomorphic.refl _).mul boundaryLine_empty).trans (by rw [mul_one])
  have he : QEff (canonical (a ≫ v ≫ π)^n / (a ≫ v).lineMap H) := by
    rw [div_eq_mul_inv] at hq ⊢
    rw [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
    exact hq.of_isomorphic ((ecan.pow n).mul (.refl _))
  have dim : topologicalKrullDim D = 1 := by
    obtain ⟨_,hr⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
      (inferInstance : SmoothOfRelativeDimension 1 (a ≫ v ≫ π))
    simpa using Pure.dim (show Pure (a ≫ v ≫ π) 1 from hr)
  rw [← Numeric.power_degree (a ≫ v ≫ π) dim]
  exact degree_mono (a ≫ v ≫ π) he


theorem component_bound {π : X ⟶ Sp K} [IsProjective π] (h : SmoothN π 2)
    {f : X ⟶ X} [IsFinite f] (hf : f ≫ π = π)
    {d l : ℕ} (ho : OrderedBig π f d l) {T : Scheme.{0}} {g : T ⟶ X}
    [IsFinite g] [Flat g] {v : Fin (d+1) → (T ⟶ X)}
    (hv : FiberPower (morphismIterate f (l+1)) g v)
    (t : T) (ht : Maximal (· ∈ closure
      (distinctSteps (fun i => v i ≫ morphismIterate f l))) t)
    (i : Fin (d+1)) {H : X.Line} (ha : H.IsAmple) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ univ ∧ ∃ n : ℕ, 0 < n ∧
      ∀ {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D] (a : D ⟶ locus t)
        [SmoothOfRelativeDimension 1 (a ≫ (incl t ≫ v i) ≫ π)]
        [IsProjective (a ≫ (incl t ≫ v i) ≫ π)],
        (∃ x y, (a ≫ incl t ≫ v i) x ≠ (a ≫ incl t ≫ v i) y) →
        ¬ range (a ≫ incl t ≫ v i) ⊆ Z →
        degree ((a ≫ incl t ≫ v i).lineMap H) ≤ n * degree (canonical (a ≫ (incl t ≫ v i) ≫ π)) := by
  have := h.smooth
  have := IsProjective.isProper π
  have := sep_of_sep π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (g ≫ π)
  have hmax := (maximal_open_closure (distinct_open _) ht).2
  have := (component_dominant h g (Flat.generalizingMap g) t hmax (v i)
    f (l+1) (hv.commute i)).2
  have : Flat f := f.flat_of_smooth_lqf π π (fun y => by rw [h.rdim,h.rdim])
  have := (finite_flat_iterate f (l+1)).1
  have : IsFinite (v i ≫ morphismIterate f (l+1)) := by rw [hv.commute]; infer_instance
  have := IsFinite.of_comp (v i) (morphismIterate f (l+1))
  apply projected_bound π (incl t ≫ v i) _ ha
  have e : (incl t ≫ v i) ≫ π = incl t ≫ g ≫ π := by
    rw [Category.assoc,← hv.commute i,Category.assoc,iterate_over f π hf]
  rw [e]
  exact ordered_component h hf ho hv t ht

end DML.Ramification
