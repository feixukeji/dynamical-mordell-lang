import ProductAmple
import GeometricCurveAmpleness
import GeometricCurveDegrees
import ProductCriticalMap

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem curve_ample_gap {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (w : SmoothN π 1) {H : X.Line} (ha : H.IsAmple)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (k l : ℕ) (hl : l < k * coverDegree f) :
    ((f.lineMap H)^k / H^l).IsAmple := by
  let j := geomProj π
  let q := geomπ π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have w' : SmoothN q 1 := ⟨inferInstance,fun z =>
    (Scheme.Hom.rdim_baseChange sq z).trans (w.rdim _)⟩
  have hdeg := geom_curve_ample_degree_pos π w H ha
  apply positive_geometric_curve_ample π w
  change 0 < degree (j.lineMap ((f.lineMap H)^k / H^l))
  rw [map_div,map_pow,map_pow,degree_div q (dim_curve w'),
    DML.Numeric.power_degree q (dim_curve w'),DML.Numeric.power_degree q (dim_curve w'),
    geom_curve_pull_degree π w f hf H]
  have hl' : (l:ℤ) < k * (coverDegree f : ℤ) := by exact_mod_cast hl
  nlinarith [mul_pos (sub_pos.mpr hl') hdeg]

set_option backward.isDefEq.respectTransparency false in
theorem product_ample_gap {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [IsProjective ρ]
    [Smooth π] [Smooth ρ] [GeometricallyIntegral π] [GeometricallyIntegral ρ]
    (w : SmoothN π 1) (w' : SmoothN ρ 1)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (g : Y ⟶ Y) [IsFinite g] [IsDominant g]
    (hf : f ≫ π = π) (hg : g ≫ ρ = ρ)
    {A : X.Line} {B : Y.Line} (hA : A.IsAmple) (hB : B.IsAmple)
    (k l : ℕ) (hl : l < k * coverDegree f) (hl' : l < k * coverDegree g) :
    let H := (pullback.fst π ρ).lineMap A * (pullback.snd π ρ).lineMap B
    (((productMap π ρ f g hf hg).lineMap H)^k / H^l).IsAmple := by
  let p := pullback.fst π ρ
  let q := pullback.snd π ρ
  let F := productMap π ρ f g hf hg
  have hp : F ≫ p = p ≫ f := by
    dsimp [F,p,productMap]
    rw [Category.assoc,right_fst,left_fst]
  have hq : F ≫ q = q ≫ g := by
    dsimp [F,q,productMap]
    rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have hpa : F.lineMap (p.lineMap A) = p.lineMap (f.lineMap A) := by
    change (F.lineMap.comp p.lineMap) A = _
    rw [← Scheme.Hom.comp_lineMap,hp,Scheme.Hom.comp_lineMap]
    rfl
  have hqb : F.lineMap (q.lineMap B) = q.lineMap (g.lineMap B) := by
    change (F.lineMap.comp q.lineMap) B = _
    rw [← Scheme.Hom.comp_lineMap,hq,Scheme.Hom.comp_lineMap]
    rfl
  have ha := curve_ample_gap π w hA f hf k l hl
  have hb := curve_ample_gap ρ w' hB g hg k l hl'
  have ham := product_ample π ρ ha hb
  change ((F.lineMap (p.lineMap A * q.lineMap B))^k / (p.lineMap A * q.lineMap B)^l).IsAmple
  rw [map_mul,hpa,hqb,mul_pow,mul_pow,← div_mul_div_comm]
  simpa only [map_div,map_pow] using ham

end DML.Product
