import TwoHeightComparison

noncomputable section
namespace DML.Specialization.Geometric
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] (g : Geometric K E L)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π]

theorem height_ratio_generated {A B : X.Line} {n m : ℕ}
    {s : Fin n → X.Raw} {t : Fin m → X.Raw}
    (hs : A.Generates s) (ht : B.Generates t) (k l : ℕ)
    (hD : (A^k / B^l).GloballyGenerated) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ᶠ i in g.large, (l:ℝ)*g.cost t p i ≤ (k:ℝ)*g.cost s p i + C*g.w i := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨J,_,u,hu⟩ := hD.exists_generates
  let := Fintype.ofFinite J
  have hreg (j : J) (a : Fin m) : (A^k).Reg (u j * t a ^ l) := by
    have he := (hu.reg j).mul ((ht.reg a).pow l)
    rwa [div_mul_cancel] at he
  choose C hC h using fun j => g.section_bound π (hs.pow k) (hreg j)
  refine ⟨∑ j, C j,Finset.sum_nonneg fun j _ => hC j,?_⟩
  intro p hp
  obtain ⟨j,hj⟩ := hu.exists_isUnit p.support
  filter_upwards [h j p hp,g.cost_scale_at (fun a => t a ^ l) p (u j) ((hj.map p.evalOs).ne_zero),
    g.cost_pow s p k,g.cost_pow t p l] with i hi hscale hpow hpow'
  rw [hscale,hpow,hpow'] at hi
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ _)) (g.nonneg i)))

theorem height_ratio_ample {A B : X.Line} {n m : ℕ}
    {s : Fin n → X.Raw} {t : Fin m → X.Raw}
    (hs : A.Generates s) (ht : B.Generates t) (k l : ℕ)
    (hD : (A^k / B^l).IsAmple) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ᶠ i in g.large, (l:ℝ)*g.cost t p i ≤ (k:ℝ)*g.cost s p i + C*g.w i := by
  obtain ⟨c,hc,hgg⟩ := ((eventually_gt_atTop 0).and hD.eventually_globallyGenerated).exists
  rw [div_pow,← pow_mul,← pow_mul] at hgg
  obtain ⟨C,hC,hh⟩ := g.height_ratio_generated π hs ht (k*c) (l*c) hgg
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  refine ⟨C/c,div_nonneg hC hc'.le,fun p hp => ?_⟩
  filter_upwards [hh p hp] with i hi
  apply (mul_le_mul_iff_right₀ hc').mp
  have he : (c:ℝ)*(C/c) = C := by rw [mul_comm,div_mul_cancel₀ _ hc'.ne']
  push_cast at hi
  calc
    _ = ((l:ℝ)*c)*g.cost t p i := by ring
    _ ≤ ((k:ℝ)*c)*g.cost s p i + C*g.w i := hi
    _ = _ := by rw [mul_add,← mul_assoc,← mul_assoc,he]; ring

end DML.Specialization.Geometric
