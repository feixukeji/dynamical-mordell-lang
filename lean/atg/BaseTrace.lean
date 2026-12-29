module

public import OrderedDirections
public import HorizontalDegree

/-! Project the normalizations of a chain to the line. The maps may
be constant at the beginning of the chain. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

variable {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X} {c : NormalizedChain π f}
    {b : source K ⟶ source K}

structure BaseTrace (c : NormalizedChain π f) (b : source K ⟶ source K) where
  v : ∀ i, c.E i ⟶ source K
  over : ∀ i, v i ≫ lineBase K = c.base i
  step : ∀ i, c.step i ≫ v i = v (i+1) ≫ b
  horizontal : ∀ᶠ i in atTop, IsFinite (v i) ∧ IsDominant (v i)

namespace BaseTrace

variable (a : BaseTrace c b) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hp : (f.lineMap H).Isomorphic (H ^ d))
    (hb : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d))

def m (i : ℕ) := degree ((a.v i).lineMap (lineBundle K))

omit [IsAlgClosed K] [CharZero K] in
theorem down (i l : ℕ) : c.down i l ≫ a.v i = a.v (i+l) ≫ morphismIterate b l := by
  induction l with
  | zero => rw [NormalizedChain.down,morphismIterate,Category.id_comp,Category.comp_id]; rfl
  | succ l ih =>
    have e : morphismIterate b (l+1) = b ≫ morphismIterate b l := by
      rw [Nat.add_comm,← iterate_add_hom]
      simp [morphismIterate]
    rw [NormalizedChain.down,Category.assoc,ih,← Category.assoc,a.step,e,Category.assoc]
    rfl

include hf hb in
omit [CharZero K] in
theorem relation (i : ℕ) :
    (coverDegree (c.step i) : ℤ) * a.m i = d * a.m (i+1) := by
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
    (c.step i) eq ((a.v i).lineMap (lineBundle K))
  have hc : (c.step i).lineMap ((a.v i).lineMap (lineBundle K)) =
      (a.v (i+1)).lineMap (b.lineMap (lineBundle K)) := by
    change ((c.step i).lineMap.comp (a.v i).lineMap) _ = _
    rw [← Scheme.Hom.comp_lineMap,a.step,Scheme.Hom.comp_lineMap]
    rfl
  rw [hc,degree_congr (c.base (i+1)) (dim_curve hj) (hb.pull (a.v (i+1))),
    map_pow,Numeric.power_degree (c.base (i+1)) (dim_curve hj)] at h
  exact h.symm

include hf hb hp hd in
omit [CharZero K] in
theorem ratio (j i : ℕ) (hij : j ≤ i) :
    a.m j * c.deg H i = a.m i * c.deg H j := by
  induction i,hij using Nat.le_induction with
  | base => rfl
  | succ i _ ih =>
    apply mul_left_cancel₀ (show (d : ℤ) ≠ 0 by omega)
    rw [mul_left_comm,← c.relation hf hp,mul_left_comm (a.m j),ih,
      ← mul_assoc, a.relation hf hb, mul_assoc]

include hf hb hp hd ha in
omit [CharZero K] in
theorem grows (hg : Tendsto (c.deg H) atTop atTop) :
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
  rw [← a.ratio hf hd hp hb j i hi]
  exact ((le_max_right _ _).trans he).trans (le_mul_of_one_le_left
    ((le_max_left _ _).trans he) (by omega))

end BaseTrace

end DML.ProjectivePlane
