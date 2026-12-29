import FibrationSpecialization
import HorizontalMap

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set TopologicalSpace Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X} {c : NormalizedChain π f}
    {b : source K ⟶ source K} (p : X ⟶ source K)
    (ho : p ≫ lineBase K = π) (hc : f ≫ p = p ≫ b)
    {H : X.Line}

omit [IsAlgClosed K] [CharZero K] in
theorem horizontal_map {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D]
    (q : D ⟶ Sp K) [IsProjective q] (w : SmoothN q 1)
    (v : D ⟶ source K) (hv : v ≫ lineBase K = q)
    (hn : ¬ IsClosed {(v (genericPoint D))}) : IsFinite v ∧ IsDominant v := by
  have := w.smooth
  have : SmoothOfRelativeDimension 1 q :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, w.rdim⟩
  have : IsProjective (lineBase K) := inferInstanceAs
    (IsProjective (ProjectiveLine.π (Sp K)))
  have := IsProjective.isProper q
  have : IsProper (v ≫ lineBase K) := by rw [hv]; infer_instance
  have : IsProper v := IsProper.of_comp v (lineBase K)
  have := QuasiCompact.compactSpace_of_compactSpace q
  obtain ⟨x, _, hx⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set D).Nonempty)
  have hy : IsClosed {v x} := by simpa using v.isClosedMap _ hx
  have nc : ∃ a b : D, v a ≠ v b := ⟨genericPoint D,x,fun e => hn (e.symm ▸ hy)⟩
  have : IsFinite v := Lang.curve_finMap q v nc
  have := Line.integral_source K
  have := LocallyOfFiniteType.jacobsonSpace (lineBase K)
  have := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (lineBase K)
  have : IsDominant v := by
    by_contra hnd
    have hr : Set.range (⇑v) ≠ Set.univ := by
      intro hr
      apply hnd
      exact ⟨by change Dense (Set.range (⇑v)); rw [hr]; exact dense_univ⟩
    exact hn ((finite_closed_curve (Line.source_dim K) v.isClosedMap.isClosed_range hr).2
      (Set.mem_range_self _))
  exact ⟨inferInstance, inferInstance⟩

def fibrationTrace
    (hbound : ∃ B : ℤ, ∀ x : X, Order.height x = 1 → IsClosed {p x} → weight H x ≤ B)
    (hg : Tendsto (fun i => weight H (c.x i)) atTop atTop) : BaseTrace c b := by
  refine ⟨fun i => c.ν i ≫ p, ?_, ?_, ?_⟩
  · intro i
    rw [Category.assoc,ho]
  · intro i
    rw [← Category.assoc,c.comm,Category.assoc,hc,← Category.assoc]
  · obtain ⟨B,hB⟩ := hbound
    filter_upwards [hg.eventually (eventually_gt_atTop B)] with i hi
    apply horizontal_map (c.base i) (c.curves i).smooth (c.ν i ≫ p) (by rw [Category.assoc,ho])
    rw [Scheme.Hom.comp_apply,show c.ν i (genericPoint (c.E i)) = c.x i from (c.curves i).generic]
    exact fun he => hi.not_ge (hB _ (c.prime i) he)

end DML.ProjectivePlane
