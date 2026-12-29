import BaseTrace
import TraceExclusion

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {f : X ⟶ X} (c : NormalizedChain π f) {H : X.Line} {d : ℕ}

theorem NormalizedChain.relation_of_degrees (hf : f ≫ π = π)
    (hscale : ∀ i, degree ((c.ν i).lineMap (f.lineMap H)) = d * c.deg H i) (i : ℕ) :
    (coverDegree (c.step i) : ℤ) * c.deg H i = d * c.deg H (i+1) := by
  have hi := (c.curves i).smooth
  have hj := (c.curves (i+1)).smooth
  have := hi.smooth
  have := hj.smooth
  have : Flat (c.step i) := (c.step i).flat_of_smooth_lqf (c.base (i+1)) (c.base i)
    (fun x => by rw [hi.rdim,hj.rdim])
  have eq : c.step i ≫ c.base i = c.base (i+1) := by
    unfold NormalizedChain.base NormalizedChain.ν
    rw [← Category.assoc,c.comm,Category.assoc,hf]
  have h := flat_projection (c.base i) (dim_curve hi) (c.base (i+1)) (dim_curve hj)
    (c.step i) eq ((c.ν i).lineMap H)
  have hc : (c.step i).lineMap ((c.ν i).lineMap H) = (c.ν (i+1)).lineMap (f.lineMap H) := by
    change ((c.step i).lineMap.comp (c.ν i).lineMap) _ = _
    rw [← Scheme.Hom.comp_lineMap,c.comm,Scheme.Hom.comp_lineMap]
    rfl
  rw [hc,hscale] at h
  exact h.symm

theorem NormalizedChain.step_large_of_relation (ha : H.IsAmple) (hd : 0 < d)
    (hrel : ∀ i, (coverDegree (c.step i) : ℤ) * c.deg H i = d * c.deg H (i+1))
    (hg : Tendsto (c.deg H) atTop atTop) :
    ∃ᶠ i in atTop, d < coverDegree (c.step i) := by
  apply frequently_atTop.mpr
  intro N
  by_contra! h
  have bound (i : ℕ) (hi : N ≤ i) : c.deg H i ≤ c.deg H N := by
    induction i,hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have he := hrel i
      have pos : 0 < c.deg H i := ample_degree_pos (c.curves i).smooth (ha.pull_affine (c.ν i))
      apply le_trans _ ih
      apply (mul_le_mul_iff_right₀ (by exact_mod_cast hd : (0:ℤ) < d)).mp
      rw [← he]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i hi) pos.le
  obtain ⟨i,hi,hgt⟩ := ((eventually_ge_atTop N).and (hg.eventually (eventually_gt_atTop
    (c.deg H N)))).exists
  exact hgt.not_ge (bound i hi)

end DML.Ramification

namespace DML.ProjectivePlane.BaseTrace
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification
variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {f : X ⟶ X} {c : NormalizedChain π f} {b : source K ⟶ source K}
    (a : BaseTrace c b) (hf : f ≫ π = π) {H : X.Line} {d : ℕ} (hd : 0 < d)
    (hb : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d))
    (hrel : ∀ i, (coverDegree (c.step i) : ℤ) * c.deg H i = d * c.deg H (i+1))

include hf hd hb hrel

theorem ratio_of_relation (j i : ℕ) (hij : j ≤ i) :
    a.m j * c.deg H i = a.m i * c.deg H j := by
  induction i,hij using Nat.le_induction with
  | base => rfl
  | succ i _ ih =>
    apply mul_left_cancel₀ (show (d : ℤ) ≠ 0 by omega)
    rw [mul_left_comm,← hrel,mul_left_comm (a.m j),ih,
      ← mul_assoc, a.relation hf hb, mul_assoc]

theorem grows_of_relation (ha : H.IsAmple) (hg : Tendsto (c.deg H) atTop atTop) :
    Tendsto a.m atTop atTop := by
  obtain ⟨j,hj,_⟩ := a.horizontal.exists
  have hpos : 0 < a.m j := ample_degree_pos (c.curves j).smooth
    ((direction_ample K).pull_affine (a.v j))
  have hD : 0 < c.deg H j := ample_degree_pos (c.curves j).smooth (ha.pull_affine (c.ν j))
  apply tendsto_atTop.2
  intro z
  filter_upwards [eventually_ge_atTop j,hg.eventually (eventually_ge_atTop
    (max 0 (z * c.deg H j)))] with i hi he
  apply (mul_le_mul_iff_left₀ hD).mp
  rw [← a.ratio_of_relation hf hd hb hrel j i hi]
  exact ((le_max_right _ _).trans he).trans (le_mul_of_one_le_left
    ((le_max_left _ _).trans he) (by omega))

end DML.ProjectivePlane.BaseTrace
