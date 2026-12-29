module

public import LayerDegreeGrowth

/-! The small wandering critical prime survives passage to any
positive iterate. The geometric fibre need not be a chosen pullback
object: this is useful after a finite extension of the ground field. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Set Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {K : Type} [Field K]

def SmallBranch (f : X ⟶ X) (d : ℕ) : Prop :=
  ∃ x ∈ primes f, Function.Injective (fun n : ℕ => (⇑f)^[n] x) ∧
    0 < weight (primeLine x) x ∧
    ∃ M : ℕ → ℕ, (∀ k, MultiplicityBound x f k (M k)) ∧
      (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k)

theorem iterate_mul_hom (f : X ⟶ X) (k n : ℕ) :
    morphismIterate (morphismIterate f k) n = morphismIterate f (k*n) := by
  induction n with
  | zero => simp [morphismIterate]
  | succ n ih => rw [morphismIterate,ih,iterate_add_hom,Nat.mul_succ]

theorem iterate_compatible {f : X ⟶ X} {g : Y ⟶ Y} (j : Y ⟶ X)
    (h : g ≫ j = j ≫ f) (k : ℕ) :
    morphismIterate g k ≫ j = j ≫ morphismIterate f k := by
  induction k with
  | zero => simp [morphismIterate]
  | succ k ih =>
    rw [morphismIterate,morphismIterate,Category.assoc,h,← Category.assoc,ih,Category.assoc]

theorem critical_iterate {π : X ⟶ Sp K} (h : SmoothN π 2)
    {f : X ⟶ X} (hf : f ≫ π = π) {x : X} (hx : ¬ f.EtaleAt x)
    {k : ℕ} (hk : 0 < k) : ¬ (morphismIterate f k).EtaleAt x := by
  cases k with
  | zero => omega
  | succ k =>
    intro he
    have hv := h.isUnit_jacobian h (iterate_over f π hf (k+1)) he
    have eq : f ≫ morphismIterate f k = morphismIterate f (k+1) := by
      rw [Nat.add_comm k 1,← iterate_add_hom]
      simp [morphismIterate]
    rw [jacobian_chain h h f hf _ (iterate_over f π hf k) _ _ eq] at hv
    exact hx (etale_of_jacobian π h f hf x (IsUnit.mul_iff.mp hv).1)

theorem SmallBranch.iterate {π : X ⟶ Sp K} (h : SmoothN π 2)
    {f : X ⟶ X} (hf : f ≫ π = π) {d : ℕ} (hs : SmallBranch f d)
    {k : ℕ} (hk : 0 < k) : SmallBranch (morphismIterate f k) (d^k) := by
  obtain ⟨x,hx,hi,hp,M,hm,hsmall⟩ := hs
  refine ⟨x,⟨hx.1,critical_iterate h hf hx.2 hk⟩,?_,hp,fun n => M (k*n),?_,?_⟩
  · have eq (n : ℕ) : (⇑(morphismIterate f k))^[n] x = (⇑f)^[k*n] x := by
      rw [← iterate_apply,iterate_mul_hom,iterate_apply]
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left hk (hi ((eq i).symm.trans (e.trans (eq j))))
  · intro n
    unfold MultiplicityBound
    rw [iterate_mul_hom]
    exact hm _
  · have ht : Tendsto (fun n : ℕ => k*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
    simpa only [Function.comp_def,pow_mul,Nat.cast_pow] using hsmall.comp_tendsto ht

end DML.Ramification
