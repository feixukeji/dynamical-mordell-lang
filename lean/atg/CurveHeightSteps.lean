import HeightRatioComparison
import GeometricCurveDegrees

noncomputable section
namespace DML.Specialization.Geometric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification

variable {K E L : Type} [Field K] [CharZero K] [Field E] [Algebra K E]
    [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] (g : Geometric K E L)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (w : SmoothN π 1) {H : X.Line} (ha : H.IsAmple)
    {n : ℕ} {s : Fin n → X.Raw} (hs : H.Generates s)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)

include w ha hs hf

theorem curve_step_lower (k l : ℕ) (hk : 0 < k) (hl : l < k * coverDegree f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ᶠ i in g.large, (l:ℝ)/k * g.cost s p i ≤ g.cost s (f.pt p) i + C*g.w i := by
  have := IsProjective.isProper π
  let j := geomProj π
  let q := geomπ π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have w' : SmoothN q 1 := ⟨inferInstance,fun z =>
    (Scheme.Hom.rdim_baseChange sq z).trans (w.rdim _)⟩
  have hdeg := geom_curve_ample_degree_pos π w H ha
  have hD : ((f.lineMap H)^k / H^l).IsAmple := by
    apply positive_geometric_curve_ample π w
    change 0 < degree (j.lineMap ((f.lineMap H)^k / H^l))
    rw [map_div,map_pow,map_pow,degree_div q (dim_curve w'),
      DML.Numeric.power_degree q (dim_curve w'),DML.Numeric.power_degree q (dim_curve w'),
      geom_curve_pull_degree π w f hf H]
    have hl' : (l:ℤ) < k * (coverDegree f : ℤ) := by exact_mod_cast hl
    nlinarith [mul_pos (sub_pos.mpr hl') hdeg]
  obtain ⟨C,hC,h⟩ := g.height_ratio_ample π (hs.pull f) hs k l hD
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨C/k,div_nonneg hC hk'.le,fun p hp => ?_⟩
  filter_upwards [h p hp] with i hi
  apply (mul_le_mul_iff_right₀ hk').mp
  have he : (k:ℝ)*(C/k) = C := by rw [mul_comm,div_mul_cancel₀ _ hk'.ne']
  have he' : (k:ℝ)*((l:ℝ)/k) = l := by rw [mul_comm,div_mul_cancel₀ _ hk'.ne']
  rw [← mul_assoc,he',mul_add,← mul_assoc,he]
  simpa only [cost,Scheme.pt.eval_pt] using hi

theorem curve_step_upper (k l : ℕ) (hk : 0 < k) (hl : k * coverDegree f < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ᶠ i in g.large, g.cost s (f.pt p) i ≤ (l:ℝ)/k * g.cost s p i + C*g.w i := by
  have := IsProjective.isProper π
  let j := geomProj π
  let q := geomπ π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have w' : SmoothN q 1 := ⟨inferInstance,fun z =>
    (Scheme.Hom.rdim_baseChange sq z).trans (w.rdim _)⟩
  have hdeg := geom_curve_ample_degree_pos π w H ha
  have hD : (H^l / (f.lineMap H)^k).IsAmple := by
    apply positive_geometric_curve_ample π w
    change 0 < degree (j.lineMap (H^l / (f.lineMap H)^k))
    rw [map_div,map_pow,map_pow,degree_div q (dim_curve w'),
      DML.Numeric.power_degree q (dim_curve w'),DML.Numeric.power_degree q (dim_curve w'),
      geom_curve_pull_degree π w f hf H]
    have hl' : (k:ℤ) * (coverDegree f : ℤ) < l := by exact_mod_cast hl
    nlinarith [mul_pos (sub_pos.mpr hl') hdeg]
  obtain ⟨C,hC,h⟩ := g.height_ratio_ample π hs (hs.pull f) l k hD
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨C/k,div_nonneg hC hk'.le,fun p hp => ?_⟩
  filter_upwards [h p hp] with i hi
  apply (mul_le_mul_iff_right₀ hk').mp
  have he : (k:ℝ)*(C/k) = C := by rw [mul_comm,div_mul_cancel₀ _ hk'.ne']
  have he' : (k:ℝ)*((l:ℝ)/k) = l := by rw [mul_comm,div_mul_cancel₀ _ hk'.ne']
  rw [mul_add,← mul_assoc,he',← mul_assoc,he]
  simpa only [cost,Scheme.pt.eval_pt] using hi

end DML.Specialization.Geometric
