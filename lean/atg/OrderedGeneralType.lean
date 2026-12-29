module

public import OrderedCover
public import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank

/-! Proposition big of §7 for surfaces. For every sufficiently
large full length, form the finite fibre power, remove collisions
at the penultimate stage, take the closure, and pass to the reduced
irreducible components. Every such component is of general type. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d)) {x : X}
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x))

include π dim hf ha hd hp hi

omit [CharZero K] [Smooth π] in
theorem finite_of_wandering : IsFinite f := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have : IsProper (f ≫ π) := by rw [hf]; infer_instance
  have := IsProper.of_comp f π
  apply finite_of_reflects_closed f
  intro z hz
  by_contra hn
  have hg : z ≠ genericPoint X := by
    intro e
    have hc : ∀ y, f y = f z := fun y =>
      (Specializes.map (show z ⤳ y by rw [e]; exact genericPoint_specializes y)
        f.continuous).mem_closed hz rfl
    exact (by decide : (1 : ℕ) ≠ 2) (hi ((hc x).trans (hc (f x)).symm))
  obtain ⟨t,ht⟩ := Numeric.point_test dim.le z hn hg
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  have hzero : degree ((t.i ≫ f).lineMap H) = 0 := by
    have e (v : t.C) : f (t.i v) = f z :=
      ((specializes_iff_mem_closure.mpr (ht.le (mem_range_self v))).map f.continuous).mem_closed hz rfl
    exact Numeric.degree_zero_of_constant (t.i ≫ π) t.dim _ ha fun v w => (e v).trans (e w).symm
  rw [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,
    degree_congr (t.i ≫ π) t.dim (hp.pull t.i),map_pow,Numeric.power_degree (t.i ≫ π) t.dim] at hzero
  obtain ⟨v,hv⟩ := ht.ge (show z ∈ closure {z} from subset_closure rfl)
  obtain ⟨y,hy,hyc⟩ := (isClosed_closure (s := ({z} : Set X))).exists_closed_singleton
    ⟨z,subset_closure rfl⟩
  obtain ⟨w,hw⟩ := ht.ge hy
  exact (mul_ne_zero (by exact_mod_cast (by omega : d ≠ 0) : (d:ℤ) ≠ 0)
    (Numeric.degree_ne_of_separated (t.i ≫ π) t.dim _ ha v w (by
      rw [hv,hw]
      intro h
      have e : z = y := h.mem_closed hyc rfl
      exact hn (e.symm ▸ hyc)))) hzero

theorem general_type_ordered (hx : x ∈ primes f)
    (hself : 0 < weight (primeLine x) x)
    {M : ℕ → ℕ} (hm : ∀ k, MultiplicityBound x f k (M k))
    (hsmall : (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k)) :
    ∀ᶠ L in atTop, GeneralOrderedCover π f (d+1) L := by
  have h := rank_two π dim
  have := finite_of_wandering π dim f hf ha hd hp hi
  have : Flat f := f.flat_of_smooth_lqf π π (fun y => by rw [h.rdim,h.rdim])
  have : IsDominant f := by
    have e : f (genericPoint X) = genericPoint X :=
      full_height h ((height_image π f _).trans (generic_height dim))
    exact ⟨fun y => (genericPoint_specializes y).mem_closed isClosed_closure
      (subset_closure ⟨_,e⟩)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ordered_models_of_wandering h f hf ha hd hp hx hi hself hm hsmall)
  filter_upwards [eventually_gt_atTop N] with L hL
  obtain _|l := L
  · omega
  exact ordered_cover h hf (hN l (by omega))

end DML.Ramification
