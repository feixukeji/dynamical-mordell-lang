module

public import BranchDegree

/-! Pass to an iterate without reconstructing any normalizations.
The original degrees, centres and vanishing orders are retained. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}
namespace NormalizedChain
variable {f : X ⟶ X} (c : NormalizedChain π f)

def centres (D : Set X) (i : ℕ) : Set X := (⇑(c.ν i)) '' c.places D i

theorem centres_image {D : Set X} (he : (⇑f) ⁻¹' D = D) (i : ℕ) :
    f '' c.centres D (i+1) = c.centres D i := by
  have eq : (fun z => f (c.ν (i+1) z)) = (fun z => c.ν i (c.step i z)) := by
    funext z
    simp only [← Scheme.Hom.comp_apply,c.comm]
  rw [centres,centres,image_image,eq,← image_image,c.places_image he i]

def stride (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => stride r i + r

theorem stride_eq (r i : ℕ) : stride r i = r*i := by
  induction i with
  | zero => simp [stride]
  | succ i ih => rw [stride,ih,Nat.mul_succ]

def every (r : ℕ) (hr : 0 < r) : NormalizedChain π (morphismIterate f r) where
  x i := c.x (stride r i)
  prime i := c.prime _
  distinct := c.distinct.comp (show Function.Injective (stride r) from by
    intro i j h
    rw [stride_eq,stride_eq] at h
    exact Nat.eq_of_mul_eq_mul_left hr h)
  curves i := c.curves (stride r i)
  step i := c.down (stride r i) r
  finite i := (c.finite_down _ _).1
  dominant i := (c.finite_down _ _).2
  comm i := c.down_comm _ _

theorem every_growth {H : X.Line} (hg : Tendsto (c.deg H) atTop atTop)
    (r : ℕ) (hr : 0 < r) : Tendsto ((c.every r hr).deg H) atTop atTop :=
  hg.comp (show Tendsto (stride r) atTop atTop from tendsto_atTop_mono
    (fun i => by rw [stride_eq]; exact Nat.le_mul_of_pos_left _ hr) tendsto_id)

theorem every_centres {D : Set X} {r : ℕ} (hr : 0 < r)
    (hp : ∀ i, c.centres D (i+r) = c.centres D i) (i : ℕ) :
    (c.every r hr).centres D i = c.centres D 0 := by
  change c.centres D (stride r i) = _
  induction i with
  | zero => rfl
  | succ i ih => rw [stride,hp,ih]

end NormalizedChain
end DML.Ramification
