module

public import PlaneChange

/-! The multiplier of the hyperplane bundle is intrinsic and is
unchanged on the standard plane over any extension field. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K F : Type} [Field K] [Field F]
    (f : space K ⟶ space K) {d : ℕ} (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

include hp in
theorem unique_degree {m : ℕ} (hm : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ m)) :
    d = m := by
  have := geometric K
  let j := geomProj (base K)
  let q := geomπ (base K)
  have sq : IsPullback j q (base K) (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  obtain ⟨y,hy⟩ := plane_change_height _ _ _ sq
  have hpos := weight_pos y q hy ((ample K).pull_affine j)
  have := IsProjective.of_isClosedImmersion (incl y)
  have := IsProjective.comp (incl y) q
  have he := degree_congr (incl y ≫ q) (locus_dim y hy) (((hp.symm.trans hm).pull j).pull (incl y))
  simp only [map_pow,Numeric.power_degree (incl y ≫ q) (locus_dim y hy)] at he
  exact_mod_cast mul_right_cancel₀ hpos.ne' he

theorem hyperplane_change (e : Sp F ⟶ Sp K) :
    (prod.map e (𝟙 (PSpace (Fin 3)))).lineMap (hyperplane K) = hyperplane F := by
  rw [hyperplane,PSpace.lineMap_relO1,prod.map_snd,Category.comp_id]

include hp in
theorem change_weight (e : Sp F ⟶ Sp K) (g : space F ⟶ space F)
    (he : g ≫ prod.map e (𝟙 (PSpace (Fin 3))) = prod.map e (𝟙 _) ≫ f) :
    (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) := by
  have h := pull_polarization _ he hp
  rwa [hyperplane_change e] at h

end DML.ProjectivePlane
