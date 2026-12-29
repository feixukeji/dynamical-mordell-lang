import RelativeCriticalCanonical
import PCFVerticalPrime
import ProductPCFCriterion

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
theorem ruled_pcf_finite_zero_field_dml {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    {y : B} (hy : IsClosed {y}) (i : Sp K ⟶ B) [IsClosedImmersion i]
    (e : (pullback p i : Scheme) ≅ source K) (he : e.hom ≫ lineBase K = pullback.snd p i)
    (hrel : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L)
    (hself : ∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z)
    (hfin : (ZeroPrime (canonical p)).Finite)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] [IsDominant g] (hg : g ≫ ρ = ρ) (hc : f ≫ p = p ≫ g)
    (hpcf : LinePCF g) : FieldDML π f hf := by
  classical
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  have := LocallyOfFiniteType.jacobsonSpace ρ
  have : IsDominant p := ⟨(show Function.Surjective (⇑p) from fun y =>
    ⟨s y,by rw [← Scheme.Hom.comp_apply,hs]; rfl⟩).denseRange⟩
  obtain ⟨b,hb,hact⟩ := relative_canonical_action π dim ρ w p hp s hs hx hr hy i e he
    f hf g hg hc hrel
  have hinv := zero_prime_invariant π f hf (canonical p) hb hact
  have hm : MapsTo (⇑f) (ZeroPrime (canonical p)) (ZeroPrime (canonical p)) := fun z hz => hinv.ge hz
  have hq := IsProjective.isQuasiProjective π
  apply finite_branch_dml π dim f hf
  intro z hz
  by_cases hhor : p z = genericPoint B
  · have hzero := horizontal_critical_zero_canonical π dim ρ w p hp s hs hx hr hy i e he
      hrel hself f hf g hg hc hz.1 hhor hz.2
    have hz' : z ∈ ZeroPrime (canonical p) := ⟨hz.1,hzero⟩
    have hfinite : (range (fun n : ℕ => (⇑f)^[n] z)).Finite := hfin.subset (by
      rintro _ ⟨n,rfl⟩
      exact hm.iterate n hz')
    have hni : ¬ Function.Injective (fun n : ℕ => (⇑f)^[n] z) :=
      fun hi => (Set.infinite_range_of_injective hi) hfinite
    obtain ⟨m,n,heq,hne⟩ := Function.not_injective_iff.mp hni
    exact (lt_or_gt_of_ne hne).elim (fun h => ⟨m,n,h,heq⟩) (fun h => ⟨n,m,h,heq.symm⟩)
  · have hcl : IsClosed {p z} := by
      have h : closure {p z} ≠ (univ : Set B) :=
        fun hh => hhor ((show IsGenericPoint (p z) univ from hh).eq (genericPoint_spec B))
      exact (finite_closed_curve (dim_curve w) isClosed_closure h).2
        (subset_closure (mem_singleton _))
    have hcrit := vertical_critical_projects π dim ρ w p hp f hf g hc hz hcl
    obtain ⟨m,n,hmn,heq⟩ := DML.Product.line_pcf_repeats g hpcf (p z) hcrit
    refine ⟨m,n,hmn,?_⟩
    have hsemi : Semiconj (⇑p) (⇑f) (⇑g) := fun z =>
      congrArg (fun h : X ⟶ B => h z) hc
    have heq' : p ((⇑f)^[m] z) = p ((⇑f)^[n] z) := by
      rw [hsemi.iterate_right,hsemi.iterate_right]
      exact heq
    have hcl' (k : ℕ) : IsClosed {p ((⇑f)^[k] z)} := by
      rw [hsemi.iterate_right]
      induction k with
      | zero => exact hcl
      | succ k ih => rw [iterate_succ_apply']; exact image_closed g ih
    exact vertical_prime_unique_same_fibre π dim ρ w p hp
      ((height_iterate π f z n).trans hz.1) ((height_iterate π f z m).trans hz.1)
      (hcl' n) heq'

end DML.Ramification
