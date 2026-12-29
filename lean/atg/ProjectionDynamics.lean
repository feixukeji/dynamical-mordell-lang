module

public import ProjectionExists
public import ProjectiveExt

/-! The projected self-map is independent of the section, as an equality of scheme morphisms. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}

namespace Projection

variable {hc : IsClosed {p}} (ρ : Projection hc) {f : space K ⟶ space K}
    {F : (punctured hc).toScheme ⟶ (punctured hc).toScheme}
    (hF : F ≫ (punctured hc).ι = (punctured hc).ι ≫ f)
    (hFo : F ≫ puncturedBase hc = puncturedBase hc)
    {σ : source K ⟶ (punctured hc).toScheme} (hσ : σ ≫ ρ.map = 𝟙 _) {d : ℕ}

include hσ hFo in
omit [IsAlgClosed K] [CharZero K] in
theorem dynamics_over : (σ ≫ F ≫ ρ.map) ≫ lineBase K = lineBase K := by
  rw [Category.assoc, Category.assoc, ρ.over, hFo, ← ρ.over, ← Category.assoc,
    hσ, Category.id_comp]

include hF hFo hσ in
omit [CharZero K] in
theorem commutes (h : Pencil f p d) : F ≫ ρ.map = ρ.map ≫ σ ≫ F ≫ ρ.map := by
  have := integral K
  have := punctured_finite_type hc
  apply eq_of_sections (puncturedBase hc) (lineBase K)
  · rw [Category.assoc,ρ.over,hFo]
  · rw [Category.assoc,ρ.dynamics_over hFo hσ,ρ.over]
  intro u hu
  let v := u ≫ ρ.map ≫ σ
  have hv : v ≫ puncturedBase hc = 𝟙 _ := by
    unfold v
    rw [← ρ.over,Category.assoc,Category.assoc,← Category.assoc σ,hσ,Category.id_comp,
      ρ.over,hu]
  have he : u ≫ ρ.map = v ≫ ρ.map := by
    unfold v
    rw [Category.assoc,Category.assoc,hσ,Category.comp_id]
  have hr := ((ρ.rays u v hu hv).mp he).map f h
  have hm := (ρ.rays (u ≫ F) (v ≫ F) (by rw [Category.assoc,hFo,hu])
    (by rw [Category.assoc,hFo,hv])).mpr
  have hh : (u ≫ F) ≫ ρ.map = (v ≫ F) ≫ ρ.map := by
    apply hm
    rw [Category.assoc,Category.assoc v,hF]
    exact hr
  simpa only [v,Category.assoc] using hh

include hF hσ in
omit [IsAlgClosed K] [CharZero K] in
theorem dynamics_pull (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d)) :
    ((σ ≫ F ≫ ρ.map).lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d) := by
  have ht := ρ.pull_comp (σ ≫ F)
  rw [Category.assoc,Category.assoc,hF,← Category.assoc σ (punctured hc).ι,
    Scheme.Hom.comp_lineMap (σ ≫ (punctured hc).ι) f] at ht
  have he := ρ.pull_comp σ
  rw [hσ,Scheme.Hom.id_lineMap] at he
  refine ht.trans ((hp.pull (σ ≫ (punctured hc).ι)).trans ?_)
  rw [map_pow]
  exact he.symm.pow d

end Projection

end DML.ProjectivePlane
