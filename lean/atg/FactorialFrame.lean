module

public import AffineParameter

/-! Cancel the finite divisor of a rational section on a factorial chart.
This implements the affine step of the projective Picard calculation
in the OAI line-bundle model. -/
@[expose] public noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry DML.Ramification

variable {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} (h : SmoothN π 2)
    {U : X.Opens} [Nonempty U] [UniqueFactorizationMonoid Γ(X,U)]
    (hU : IsAffineOpen U) (L : X.Line)

include h hU

theorem cancel_orders {T : Set X} (ht : T.Finite)
    (hd : ∀ x ∈ T, x ∈ U ∧ Order.height x = 1) :
    ∃ a : X.Fn, a ≠ 0 ∧ ∀ y ∈ U, Order.height y = 1 →
      (y ∈ T ∨ LocalUnit y (L.coeff y)) → LocalUnit y (L.coeff y * a) := by
  induction T,ht using Set.Finite.induction_on with
  | empty =>
    exact ⟨1,one_ne_zero,fun _ _ _ he => by simpa only [mul_one] using he.resolve_left (notMem_empty _)⟩
  | @insert x T _hx _ ih =>
    obtain ⟨a,ha,hgood⟩ := ih (fun y hy => hd _ (mem_insert_of_mem _ hy))
    obtain ⟨hu,h1⟩ := hd _ (mem_insert x T)
    have := dvr_prime h x h1
    obtain ⟨t,ht,hother⟩ := affine_parameter hU ⟨x,hu⟩ h1
    have hn : X.toFn x t ≠ 0 := (map_ne_zero_iff _ (X.toFn_injective x)).mpr ht.ne_zero
    obtain ⟨n,hnew⟩ := local_strip ht (mul_ne_zero (L.coeff_ne_zero x) ha)
    refine ⟨a / X.toFn x t ^ n,div_ne_zero ha (zpow_ne_zero _ hn),?_⟩
    intro y hy h2 hor
    rw [← mul_div_assoc]
    by_cases he : y = x
    · subst y; exact hnew
    have h' := hgood y hy h2 (hor.imp_left (fun H => (mem_insert_iff.mp H).resolve_left he))
    rw [div_eq_mul_inv]
    exact h'.mul ((hother ⟨y,hy⟩ h2 he).zpow n).inv

theorem factorial_frame [IsProjective π] (dim : topologicalKrullDim X = 2) :
    ∃ a : X.Fn, a ≠ 0 ∧ ∀ y ∈ U, Order.height y = 1 → LocalUnit y (L.coeff y * a) := by
  have hf := finite_frame π dim L (a := 1) one_ne_zero
  simp only [mul_one] at hf
  obtain ⟨a,ha,he⟩ := cancel_orders h hU L (hf.inter_of_left (U : Set X))
    (fun _ hy => ⟨hy.2,hy.1.1⟩)
  exact ⟨a,ha,fun y hy h1 => he y hy h1
    (or_iff_not_imp_right.mpr fun hn => ⟨⟨h1,hn⟩,hy⟩)⟩

end DML.Picard
