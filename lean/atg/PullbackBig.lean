module

public import PositiveCurve
public import OAI.NumberTheory.Vojta.Geometry.Numerical.PositiveFunctionals
public import OAI.NumberTheory.Vojta.Geometry.Numerical.RationalEffectivity

/-! Numerical evaluation on an ordered cover. A dominant coordinate
pulls back a big line bundle to a big one. For the polarization all
coordinates give the same numerical value. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] {X Y : Scheme.{0}}

theorem dim_surface [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K}
    (h : SmoothN π 2) : topologicalKrullDim X = 2 := by
  have := h.smooth
  have e := π.rdim_eq_dim (genericPoint X)
  rw [h.rdim] at e
  exact_mod_cast e.symm

theorem pullback_big [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {π : X ⟶ Sp K} [IsProjective π] {q : Y ⟶ Sp K} [IsProjective q]
    (h : SmoothN π 2) (w : SmoothN q 2)
    (u : Y ⟶ X) [IsDominant u] (hu : u ≫ π = q)
    {H : X.Line} (hb : Big H) : Big (u.lineMap H) := by
  have := IsProjective.isProper π
  have := IsProjective.isProper q
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  let _ := π.spFn.toAlgebra
  let _ := q.spFn.toAlgebra
  apply hb.pull_algebraic u
  let _ := u.mapFn.toAlgebra
  have : IsScalarTower K X.Fn Y.Fn := IsScalarTower.of_algebraMap_eq fun c => by
    change q.spFn c = u.mapFn (π.spFn c)
    rw [← u.spFn_comp,hu]
  have he := trdeg_add_eq K X.Fn (A := Y.Fn)
  rw [function_trdeg π (dim_surface h),function_trdeg q (dim_surface w)] at he
  apply trdeg_eq_zero_iff.mp
  by_contra hn
  have hl : (2 : Cardinal) + 1 ≤ 2 :=
    (add_le_add_right (Cardinal.one_le_iff_ne_zero.mpr hn) 2).trans he.le
  norm_num at hl

theorem polarized_iterate (f : X ⟶ X) {H : X.Line} {d : ℕ}
    (hp : (f.lineMap H).Isomorphic (H ^ d)) (n : ℕ) :
    ((morphismIterate f n).lineMap H).Isomorphic (H ^ (d^n)) := by
  induction n with
  | zero => simp [morphismIterate,Scheme.Hom.id_lineMap,LineBundle.Isomorphic.refl]
  | succ n ih =>
    rw [morphismIterate,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,pow_succ,pow_mul]
    apply (hp.pull (morphismIterate f n)).trans
    rw [map_pow]
    exact ih.pow _

variable [IsAlgClosed K] (q : Y ⟶ Sp K) [IsProjective q] (F : NOne Y →ₗ[ℝ] ℝ)

include q in
theorem eval_product {ι : Type} [Fintype ι] (L : ι → Y.Line) :
    F (numClass (∏ i, L i)) = ∑ i, F (numClass (L i)) := by
  classical
  suffices ∀ s : Finset ι, F (numClass (∏ i ∈ s, L i)) = ∑ i ∈ s, F (numClass (L i)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,numClass_one q,map_zero,Finset.sum_empty]
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,numClass_mul q,map_add,ih]

include q in
theorem eval_iterate (f : X ⟶ X) {H : X.Line} {d : ℕ}
    (hp : (f.lineMap H).Isomorphic (H ^ d)) (u : Y ⟶ X) (n : ℕ) :
    F (numClass ((u ≫ morphismIterate f n).lineMap H)) =
      (d : ℝ)^n * F (numClass (u.lineMap H)) := by
  rw [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,
    numClass_congr q ((polarized_iterate f hp n).pull u),map_pow,numClass_pow q,
    map_nsmul,nsmul_eq_mul,Nat.cast_pow]

theorem eval_nonnegative
    (hf : ∀ c ∈ pseudoeffective Y, 0 ≤ F c) {L : Y.Line} (he : Eff L) :
    0 ≤ F (numClass L) := by
  simpa only [one_smul] using hf _ (mem_of_eff_smul L he 1 zero_le_one)

end DML.Ramification
