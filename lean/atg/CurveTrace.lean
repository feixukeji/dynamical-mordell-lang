module

public import ExceptionalFibre

/-! On a normalized periodic curve, pull back a proper closed subscheme.
Only the finitely many exceptional points of the curve map can have full
exponential growth. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.MixedTate Scheme.IdealSheafData
open scoped ENat

variable {X : Scheme.{0}} (f : X ⟶ X) (I : X.IdealSheafData)

def traceLength (z : X) (k : ℕ) : ℕ :=
  ((I.comap (morphismIterate f k)).colength z).toNat

theorem trace_zero (z : X) : traceLength f I z 0 = (I.colength z).toNat := by
  simp [traceLength,morphismIterate]

theorem trace_shift [IsFinite f] [Flat f] {z : X} {a : ℕ}
    (ha : (⇑f)^[a] z = z) (k : ℕ) :
    traceLength f I z (k+a) =
      traceLength f I z k * (localLength (morphismIterate f a) z).toNat := by
  have := (finite_flat_iterate f a).2
  rw [traceLength,Nat.add_comm k a,← iterate_add_hom,comap_comp,colength_pull,iterate_apply,
    ha,ENat.toNat_mul,traceLength]

theorem trace_step [Flat f] (z : X) (k : ℕ) :
    traceLength f I z (k+1) = traceLength f I (f z) k * (localLength f z).toNat := by
  rw [traceLength,iterate_first,comap_comp,colength_pull,ENat.toNat_mul,traceLength]

variable {K : Type} [Field K] [CharZero K] {π : X ⟶ Sp K}
    [IsProjective π] [AlgebraicGeometry.IsIntegral X] (h : SmoothN π 1)
    (hf : f ≫ π = π) [IsDominant f]

omit [CharZero K] in
include h in
theorem trace_support (hi : genericPoint X ∉ I.support) :
    (I.support : Set X).Finite ∧ ∀ z : X, I.colength z ≠ ⊤ := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  have H := finite_closed_curve (dim_curve h) I.support.isClosed
    (fun e => hi (e.ge (mem_univ _)))
  refine ⟨H.1,fun z => (colength_lt_top_of_forall (fun hz => colength_lt_top ⟨hz,?_⟩)).ne⟩
  intro y hy he
  have hc : IsClosed {y} := H.2 hy
  have eq : z = y := (show y ⤳ z from he).mem_closed hc rfl
  exact eq.ge

include h hf in
theorem finite_curve_ramification : {z : X | ¬ f.EtaleAt z}.Finite := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  have ho : IsOpen {x | f.EtaleAt x} :=
    isOpen_iff_mem_nhds.mpr fun _ hx => Scheme.Hom.EtaleAt.eventually hx
  exact (finite_closed_curve (dim_curve h) ho.isClosed_compl
    (fun e => (e.ge (mem_univ (genericPoint X))) (etale_generic π h f hf))).1

variable [IsAlgClosed K] [IsFinite f] [Flat f]

include h hf in
theorem trace_growth {d : ℕ} (hd : 1 < d) (he : coverDegree f = d)
    (hi : genericPoint X ∉ I.support) :
    ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧
      ∀ z : X, IsClosed {z} → z ∉ exceptionalPoints f →
        ∀ k, (traceLength f I z k : ℝ) ≤ C * b^k := by
  let S := {z : X | IsClosed {z} ∧ z ∉ exceptionalPoints f}
  have hS : MapsTo (⇑f) S S := fun z hz =>
    ⟨image_closed f hz.1,fun h => hz.2 (exceptional_back f h)⟩
  have hfin := (trace_support I h hi).1
  obtain ⟨N,hN⟩ := (hfin.image fun z => (I.colength z).toNat).bddAbove
  suffices ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧
      ∀ z ∈ S, ∀ k, (traceLength f I z k : ℝ) ≤ C * b^k by
    obtain ⟨b,C,hb,hl,hC,hh⟩ := this
    exact ⟨b,C,hb,hl,hC,fun z hz hn => hh z ⟨hz,hn⟩⟩
  refine growth_of_block f S hS _ hd (D := d) hd.le (N := N) ?_ ?_
    (r := 1) (Q := 1) Nat.one_pos (by simpa using hd) ?_ ?_
  · intro z _
    rw [trace_zero]
    by_cases hz : z ∈ I.support
    · exact hN (mem_image_of_mem _ hz)
    simp [colength_eq_zero.mpr hz]
  · intro z hz k
    have hl := (length_degree π f z (image_closed f hz.1)).1
    rw [he] at hl
    rw [trace_step,mul_comm]
    exact Nat.mul_le_mul_right _ (by simpa using ENat.toNat_le_toNat hl (ENat.natCast_ne_top d))
  · filter_upwards [(finite_curve_ramification f h hf).eventually_cofinite_notMem] with z hz
    have het : f.EtaleAt z := not_not.mp hz
    intro _ k
    simp [trace_step,length_etale het]
  · rintro z hz ⟨a,ha,hz'⟩
    have hy : ∃ y, (⇑f)^[a] y = z ∧ y ≠ z := by
      by_contra! hn
      exact hz.2 ⟨hz.1,a,ha,hz',hn⟩
    have ht := strict_cycle_length f π hz.1 hz' hy
    rw [he] at ht
    have hl : ((localLength (morphismIterate f a) z).toNat : ℝ) < (d : ℝ)^a := by exact_mod_cast ht
    have hc : ContinuousAt (fun b : ℝ => b^a) (d:ℝ) := by fun_prop
    filter_upwards [continuousAt_const.eventually_lt hc hl,
      eventually_gt_nhds (by exact_mod_cast hd : (1 : ℝ) < d)] with b hb hb'
    apply bound_stride _ ha hb'.le
    intro k
    rw [trace_shift f I hz',Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg _)

end DML.Ramification
