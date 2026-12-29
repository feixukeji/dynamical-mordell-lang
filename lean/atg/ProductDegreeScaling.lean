import ProductAmpleGap
import CurveMapDegreeScaling

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem product_line_degree_scaling {K : Type} [Field K] [IsAlgClosed K]
    {X Y C : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsIntegral C]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [IsProjective ρ]
    (w : SmoothN π 1) (w' : SmoothN ρ 1)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (g : Y ⟶ Y) [IsFinite g] [IsDominant g]
    (hf : f ≫ π = π) (hg : g ≫ ρ = ρ) {d : ℕ}
    (hd : coverDegree f = d) (hd' : coverDegree g = d)
    (q : C ⟶ Sp K) [IsProjective q] (wc : SmoothN q 1)
    (v : C ⟶ (pullback π ρ : Scheme)) (hv : v ≫ pullback.fst π ρ ≫ π = q)
    (A : X.Line) (B : Y.Line) :
    let H := (pullback.fst π ρ).lineMap A * (pullback.snd π ρ).lineMap B
    degree (v.lineMap ((productMap π ρ f g hf hg).lineMap H)) = d * degree (v.lineMap H) := by
  let p := pullback.fst π ρ
  let r := pullback.snd π ρ
  let F := productMap π ρ f g hf hg
  have hp : F ≫ p = p ≫ f := by dsimp [F,p,productMap]; rw [Category.assoc,right_fst,left_fst]
  have hr : F ≫ r = r ≫ g := by
    dsimp [F,r,productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have hv₁ : (v ≫ p) ≫ π = q := by rw [Category.assoc]; exact hv
  have hv₂ : (v ≫ r) ≫ ρ = q := by rw [Category.assoc,← pullback.condition]; exact hv
  have hpa : F.lineMap (p.lineMap A) = p.lineMap (f.lineMap A) := by
    change (F.lineMap.comp p.lineMap) A = _
    rw [← Scheme.Hom.comp_lineMap,hp,Scheme.Hom.comp_lineMap]
    rfl
  have hrb : F.lineMap (r.lineMap B) = r.lineMap (g.lineMap B) := by
    change (F.lineMap.comp r.lineMap) B = _
    rw [← Scheme.Hom.comp_lineMap,hr,Scheme.Hom.comp_lineMap]
    rfl
  have h₁ := curve_map_degree_scaling π w q wc f hf (v ≫ p) hv₁ A
  have h₂ := curve_map_degree_scaling ρ w' q wc g hg (v ≫ r) hv₂ B
  rw [hd] at h₁
  rw [hd'] at h₂
  change degree (v.lineMap (F.lineMap (p.lineMap A * r.lineMap B))) =
    d*degree (v.lineMap (p.lineMap A * r.lineMap B))
  rw [map_mul,hpa,hrb,map_mul,map_mul,degree_mul q (dim_curve wc),degree_mul q (dim_curve wc)]
  simp only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at h₁ h₂
  rw [h₁,h₂]
  ring

end DML.Product
