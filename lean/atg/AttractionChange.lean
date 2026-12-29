module

public import AttractionGrowth
public import IdealTransport
public import PrimeAscent

/-! The attraction sequence is unchanged by extension of algebraically
closed fields at a closed point. The same applies to all return maps. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set Function
open DML.Ramification OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [IsAlgClosed F]
    {X Y : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] (q : Y ⟶ Sp F)
    (j : Y ⟶ X) (e : Sp F ⟶ Sp K) (sq : IsPullback j q π e)
    (f : X ⟶ X) [IsFinite f] (g : Y ⟶ Y) (he : g ≫ j = j ≫ f)

include sq he

theorem attraction_change {z : Y} (hz : IsClosed {j z}) :
    attract g z = attract f (j z) := by
  funext k
  have : IsFinite (morphismIterate f k) := by
    induction k with
    | zero => rw [morphismIterate]; infer_instance
    | succ k ih => rw [morphismIterate]; infer_instance
  unfold attract
  apply congrArg sSup
  exact Set.ext fun n => fibreIdeal_pow_iff π q j e sq _ _
    (iterate_compatible j he k) z hz n

theorem maximal_return_change {z : Y} (hz : IsClosed {j z}) (a d : ℕ) :
    MaximalAttraction (morphismIterate g a) z d ↔
      MaximalAttraction (morphismIterate f a) (j z) d := by
  have : IsFinite (morphismIterate f a) := by
    induction a with
    | zero => rw [morphismIterate]; infer_instance
    | succ a ih => rw [morphismIterate]; infer_instance
  rw [MaximalAttraction,MaximalAttraction,attraction_change π q j e sq _ _
    (iterate_compatible j he a) hz]

theorem maximal_up {z : Y} {d : ℕ} (h : j z ∈ maximalCycles f d) :
    z ∈ maximalCycles g d := by
  obtain ⟨hc,a,ha,heq,hu,ht⟩ := h
  have unique (w : Y) (hw : j w = j z) : w = z := by
    have h₁ : w ∈ (⇑j) ⁻¹' {j z} := hw
    have h₂ : z ∈ (⇑j) ⁻¹' {j z} := rfl
    rw [fiber_eq_singleton π q j e sq _ hc] at h₁ h₂
    exact (mem_singleton_iff.mp h₁).trans (mem_singleton_iff.mp h₂).symm
  refine ⟨(fiber_finite_closed π q j e sq _ hc).2 z rfl,a,ha,
    unique _ ((over_iterate j f g he a z).trans heq),?_,
    (maximal_return_change π q j e sq f g he hc a _).mpr ht⟩
  exact fun w hw => unique w (hu (j w) ((over_iterate j f g he a w).symm.trans (congrArg j hw)))

variable [AlgebraicGeometry.IsIntegral X] [Smooth π] (dim : topologicalKrullDim X = 2)
    (hf : f ≫ π = π) (hg : g ≫ q = q) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap H).Isomorphic (H^d)) (y : X)
    (hy : Order.height y = 1)

include dim hf hg ha hd hp hy in
theorem maximal_down {z : Y} (h : z ∈ maximalCycles g d) : j z ∈ maximalCycles f d := by
  obtain ⟨hc,a,hpos,hz,hu,ht⟩ := h
  have hcl := closed_image_periodic π q j e sq f hf g hg he dim ha hd hp y hy hc hpos hz
  refine ⟨hcl,a,hpos,(over_iterate j f g he a z).symm.trans (congrArg j hz),?_,
    (maximal_return_change π q j e sq f g he hcl a _).mp ht⟩
  intro w hw
  have p := dynamic_square π q j e sq _ (iterate_over f π hf a) _ (iterate_over g q hg a)
    (iterate_compatible j he a)
  obtain ⟨v,hv,hg'⟩ := Scheme.exists_preimage_of_isPullback p w z ((iterate_apply f a w).trans hw)
  exact hv.symm.trans (congrArg j (hu v ((iterate_apply g a v).symm.trans hg')))

end DML.Extension
