module

public import PeriodicDepth

/-! Short returns to a nonperiodic curve occur at only finitely many
points. This is uniform in the orbit and does not use analytic dynamics. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter
open OAI.NumberTheory.Transcendence.MixedTate OAI.NumberTheory.Vojta.Geometry
open scoped ENat

variable {X : Scheme.{0}} (f : X ⟶ X) [IsFinite f]

theorem cofinite_map : Tendsto (⇑f) cofinite cofinite := by
  refine tendsto_def.mpr ?_
  intro V hV
  have hh : Vᶜ.Finite := hV
  have ht := hh.biUnion (fun z _ => f.finite_preimage_singleton z)
  exact ht.subset (fun z hz => mem_iUnion₂.mpr ⟨f z,hz,rfl⟩)

variable {K : Type} [Field K] {π : X ⟶ Sp K} [IsProjective π]

include π in
theorem short_return {y : X}
    (hy : Order.height y = 1) {k : ℕ} (h : (⇑f)^[k] y ≠ y) :
    {z ∈ closure {y} | (⇑f)^[k] z ∈ closure {y}}.Finite := by
  have := IsProjective.isProper π
  have := IsProjective.of_isClosedImmersion (incl y)
  have := IsProjective.comp (incl y) π
  have := IsProjective.isProper (incl y ≫ π)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (incl y ≫ π)
  have := LocallyOfFiniteType.jacobsonSpace (incl y ≫ π)
  let T := (incl y) ⁻¹' ((⇑f)^[k] ⁻¹' closure {y})
  have hc : IsClosed T := (isClosed_closure.preimage
    (f.continuous.iterate k)).preimage (incl y).continuous
  have hn : T ≠ univ := by
    intro he
    have hh : (⇑f)^[k] (incl y (genericPoint (locus y))) ∈ closure {y} := he.ge (mem_univ _)
    rw [locus_generic] at hh
    exact h (prime_eq_of_mem hy ((height_iterate π f y k).trans hy) hh)
  refine (((finite_closed_curve (locus_dim y hy) hc hn).1).image (incl y)).subset ?_
  rintro z ⟨hz,he⟩
  obtain ⟨w,rfl⟩ := (locus_range y).ge hz
  exact ⟨w,he,rfl⟩

def NonReturning (f : X ⟶ X) (y : X) : Prop :=
  ∀ k : ℕ, 0 < k → (⇑f)^[k] y ≠ y

include π in
theorem short_avoid (s : Finset X) (hs : ∀ y ∈ s, Order.height y = 1 ∧ NonReturning f y)
    (r : ℕ) :
    ∀ᶠ z in cofinite, ∀ y ∈ s, z ∈ closure {y} → ∀ i < r, (⇑f)^[i+1] z ∉ closure {y} := by
  refine (Finset.eventually_all s).mpr ?_
  intro y hy
  have ht : ∀ᶠ z in cofinite, ∀ i ∈ Iio r, z ∈ closure {y} → (⇑f)^[i+1] z ∉ closure {y} := by
    refine (finite_Iio r).eventually_all.mpr ?_
    intro i _
    filter_upwards [(short_return f (π := π) (hs y hy).1
      ((hs y hy).2 (i+1) (Nat.succ_pos _))).eventually_cofinite_notMem] with z hz
    exact fun h k => hz ⟨h,k⟩
  exact ht.mono fun _ h hz i hi => h i hi hz

end DML.Ramification
