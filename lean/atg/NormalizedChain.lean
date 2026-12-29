module

public import FlatProjection

/-! Normalize a backward sequence of prime curves. The degree
identity for the induced finite morphisms is proved on the normalized
curves, with no upper bound assumed on their field degrees. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Order Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X}

structure NormalizedChain (π : X ⟶ Sp K) (f : X ⟶ X) where
  x : ℕ → X
  prime : ∀ i, height (x i) = 1
  distinct : Function.Injective x
  curves : ∀ i, CurveModel π (x i)
  step : ∀ i, (curves (i+1)).C ⟶ (curves i).C
  [finite : ∀ i, IsFinite (step i)]
  [dominant : ∀ i, IsDominant (step i)]
  comm : ∀ i, step i ≫ (curves i).map = (curves (i+1)).map ≫ f

attribute [instance] NormalizedChain.finite NormalizedChain.dominant

namespace NormalizedChain

variable (c : NormalizedChain π f)

abbrev E (i : ℕ) := (c.curves i).C
abbrev ν (i : ℕ) : c.E i ⟶ X := (c.curves i).map
abbrev base (i : ℕ) := c.ν i ≫ π

def down (i : ℕ) : ∀ l : ℕ, c.E (i+l) ⟶ c.E i
  | 0 => 𝟙 _
  | l+1 => c.step (i+l) ≫ down i l

theorem finite_down (i l : ℕ) : IsFinite (c.down i l) ∧ IsDominant (c.down i l) := by
  induction l with
  | zero => rw [down]; exact ⟨inferInstance,inferInstance⟩
  | succ l ih =>
    obtain ⟨_,_⟩ := ih
    rw [down]
    exact ⟨inferInstance,inferInstance⟩

theorem down_comm (i l : ℕ) :
    c.down i l ≫ c.ν i = c.ν (i+l) ≫ morphismIterate f l := by
  induction l with
  | zero => rw [down,morphismIterate,Category.id_comp,Category.comp_id]; rfl
  | succ l ih =>
    have e : morphismIterate f (l+1) = f ≫ morphismIterate f l := by
      rw [Nat.add_comm,← iterate_add_hom]
      simp [morphismIterate]
    rw [down,Category.assoc,ih,← Category.assoc,c.comm,e,Category.assoc]
    rfl

theorem down_over (hf : f ≫ π = π) (i l : ℕ) :
    c.down i l ≫ c.base i = c.base (i+l) := by
  unfold base
  rw [← Category.assoc,down_comm,Category.assoc,iterate_over f π hf]

def deg (H : X.Line) (i : ℕ) : ℤ := degree ((c.ν i).lineMap H)

theorem relation [IsAlgClosed K] (hf : f ≫ π = π) {H : X.Line} {d : ℕ}
    (hp : (f.lineMap H).Isomorphic (H^d)) (i : ℕ) :
    (coverDegree (c.step i) : ℤ) * c.deg H i = d * c.deg H (i+1) := by
  have hi := (c.curves i).smooth
  have hj := (c.curves (i+1)).smooth
  have := hi.smooth
  have := hj.smooth
  have : Flat (c.step i) := (c.step i).flat_of_smooth_lqf (c.base (i+1)) (c.base i)
    (fun x => by rw [hi.rdim,hj.rdim])
  have eq : c.step i ≫ c.base i = c.base (i+1) := by
    unfold base ν
    rw [← Category.assoc,c.comm,Category.assoc,hf]
  have h := flat_projection (c.base i) (dim_curve hi) (c.base (i+1)) (dim_curve hj)
    (c.step i) eq ((c.ν i).lineMap H)
  have hc : (c.step i).lineMap ((c.ν i).lineMap H) = (c.ν (i+1)).lineMap (f.lineMap H) := by
    change ((c.step i).lineMap.comp (c.ν i).lineMap) H = _
    rw [← Scheme.Hom.comp_lineMap,c.comm,Scheme.Hom.comp_lineMap]
    rfl
  rw [hc,degree_congr (c.base (i+1)) (dim_curve hj) (hp.pull (c.ν (i+1))),
    map_pow,Numeric.power_degree (c.base (i+1)) (dim_curve hj)] at h
  exact h.symm

theorem step_large [IsAlgClosed K] (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 0 < d) (hp : (f.lineMap H).Isomorphic (H^d))
    (hg : Tendsto (c.deg H) atTop atTop) :
    ∃ᶠ i in atTop, d < coverDegree (c.step i) := by
  apply frequently_atTop.mpr
  intro N
  by_contra! h
  have bound (i : ℕ) (hi : N ≤ i) : c.deg H i ≤ c.deg H N := by
    induction i,hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have he := c.relation hf hp i
      have pos : 0 < c.deg H i := ample_degree_pos (c.curves i).smooth (ha.pull_affine (c.ν i))
      apply le_trans _ ih
      apply (mul_le_mul_iff_right₀ (by exact_mod_cast hd : (0:ℤ) < d)).mp
      rw [← he]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i hi) pos.le
  obtain ⟨i,hi,hgt⟩ := ((eventually_ge_atTop N).and (hg.eventually (eventually_gt_atTop
    (c.deg H N)))).exists
  exact hgt.not_ge (bound i hi)

end NormalizedChain
end DML.Ramification
