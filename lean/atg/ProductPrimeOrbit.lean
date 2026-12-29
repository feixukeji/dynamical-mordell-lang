import ProductFibrePrime

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem curve_closed_of_ne_generic {K : Type} [Field K] {B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral B] (ρ : B ⟶ Sp K) (w : SmoothN ρ 1)
    {b : B} (hb : b ≠ genericPoint B) : IsClosed {b} := by
  have hg : Order.height (genericPoint B) = 1 := WithBot.coe_eq_coe.mp
    ((Scheme.dim_eq_height (x := genericPoint B) (fun z => genericPoint_specializes z)).symm.trans
      (dim_curve w))
  have hlt : b < genericPoint B := lt_iff_le_not_ge.mpr
    ⟨genericPoint_specializes b, fun h => hb
      ((show b ⤳ genericPoint B from h).antisymm (genericPoint_specializes b)).eq⟩
  have hh := Order.height_strictMono hlt
    ((Order.height_mono (show b ≤ genericPoint B from genericPoint_specializes b)).trans_lt
      (by rw [hg]; exact ENat.one_lt_top))
  rw [hg] at hh
  have h0 : Order.height b = 0 := Order.lt_one_iff.mp hh
  apply isClosed_of_closure_subset
  intro y hy
  have hyb : y ≤ b := specializes_iff_mem_closure.mpr hy
  have hby := (Order.height_eq_zero.mp h0) hyb
  exact mem_singleton_iff.mpr ((show b ⤳ y from hyb).antisymm (show y ⤳ b from hby)).eq.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
theorem fibre_orbit_repeat {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] [LocallyOfFiniteType π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (f : X ⟶ X) [IsFinite f] (u : B ⟶ B) [IsFinite u]
    (hc : f ≫ p = p ≫ u) {z : X} (hz : Order.height z = 1)
    (hcl : IsClosed {p z})
    (hr : ∃ m n : ℕ, m < n ∧ (⇑u)^[m] (p z) = (⇑u)^[n] (p z)) :
    ∃ m n : ℕ, m < n ∧ (⇑f)^[m] z = (⇑f)^[n] z := by
  have he (k : ℕ) : p ((⇑f)^[k] z) = (⇑u)^[k] (p z) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', ← Scheme.Hom.comp_apply, hc, Scheme.Hom.comp_apply,
        ih, iterate_succ_apply']
  have hclosed (k : ℕ) : IsClosed {(⇑u)^[k] (p z)} := by
    induction k with
    | zero => exact hcl
    | succ k ih => rw [iterate_succ_apply']; exact image_closed u ih
  obtain ⟨m,n,hm,hn⟩ := hr
  refine ⟨m,n,hm,?_⟩
  symm
  apply prime_fibre_unique π dim ρ w p hp
    ((height_iterate π f z m).trans hz) ((height_iterate π f z n).trans hz)
  · rw [he]
    exact hclosed m
  · rw [he,he,hn]

end DML.Product
