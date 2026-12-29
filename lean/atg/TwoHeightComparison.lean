import GeneratedAncestors
import GeneratedLifts

noncomputable section
namespace DML.Specialization.Geometric
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] (g : Geometric K E L)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π]

omit [AlgebraicGeometry.IsIntegral X] in
theorem cost_scale_at {n : ℕ} (s : Fin n → X.Raw) (p : X.pt E) (u : X.Raw)
    (hu : p.eval u ≠ 0) :
    ∀ᶠ i in g.large, g.cost (fun j => u * s j) p i = g.cost s p i := by
  filter_upwards [eventually_all.mpr (fun j => g.mul (p.eval u) (p.eval (s j))),
    g.ne_zero hu] with i hi hn
  simp only [cost,map_mul,hi]
  exact projectiveHeight_mul (finite_range _) hn

theorem height_comparison {A B : X.Line} (ha : A.IsAmple)
    {n m : ℕ} {s : Fin n → X.Raw} {t : Fin m → X.Raw}
    (hs : A.Generates s) (ht : B.Generates t) :
    ∃ k : ℕ, 0 < k ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
        ∀ᶠ i in g.large, g.cost t p i ≤ k * g.cost s p i + C * g.w i := by
  have := ha.compactSpace
  obtain ⟨k,hk,hpos⟩ := ((ha.eventually_globallyGenerated_mul B⁻¹).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨J,_,u,hu⟩ := hk.exists_generates
  let := Fintype.ofFinite J
  have hreg (j : J) (a : Fin m) : (A^k).Reg (u j * t a) := by
    have h := (hu.reg j).mul (ht.reg a)
    rwa [mul_assoc,inv_mul_cancel,mul_one] at h
  choose C hC h using fun j => g.section_bound π (hs.pow k) (hreg j)
  refine ⟨k,hpos,∑ j, C j,Finset.sum_nonneg fun j _ => hC j,?_⟩
  intro p hp
  obtain ⟨j,hj⟩ := hu.exists_isUnit p.support
  filter_upwards [h j p hp,g.cost_scale_at t p (u j) ((hj.map p.evalOs).ne_zero),
    g.cost_pow s p k] with i hi hscale hpow
  rw [hscale,hpow] at hi
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ _)) (g.nonneg i)))

theorem polarized_step_upper {H : X.Line} {n : ℕ} {s : Fin n → X.Raw}
    (hs : H.Generates s) (f : X ⟶ X) {d : ℕ}
    (hp : (f.lineMap H).Isomorphic (H^d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ᶠ i in g.large, g.cost s (f.pt p) i ≤ d * g.cost s p i + C * g.w i := by
  obtain ⟨u,hu⟩ := hp
  let a : X.Rawˣ := u
  have ht (j : Fin n) : (H^d).Reg (a.val * f.rawMap (s j)) := by
    rw [← hu]
    apply LineBundle.reg_principal_mul.mpr
    exact (hs.reg j).pull f
  obtain ⟨C,hC,h⟩ := g.section_bound π (hs.pow d) ht
  refine ⟨C,hC,fun p hp => ?_⟩
  filter_upwards [h p hp,g.cost_scale (fun j => f.rawMap (s j)) p a,g.cost_pow s p d] with i hi he hf
  rw [he,hf] at hi
  simpa only [cost,Scheme.pt.eval_pt] using hi

end DML.Specialization.Geometric
