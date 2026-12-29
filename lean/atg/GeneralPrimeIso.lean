import GeneralMovingPrime

/-! The multiplicity of the reduced inverse curve is also the
exponent of its Cartier line bundle. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
open OAI.NumberTheory.Transcendence.LineBundle DML.Picard
variable (f : X ⟶ X) [IsFinite f] [IsDominant f]

include π dim in
omit [IsAlgClosed K] [CharZero K] [IsProjective π] in
theorem prime_moving_iso {x y : X} (hx : Order.height x = 1) (hy : f x = y)
    (hs : (⇑f) ⁻¹' {y} = {x}) :
    ∃ n : ℕ, 0 < n ∧ localLength f x = (n:ℕ∞) ∧
      ((primeLine x)^n).Isomorphic (f.lineMap (primeLine y)) := by
  obtain ⟨n,hn,hlen,hframe⟩ := prime_moving_frame (π := π) (dim := dim) f hx hy hs
  have sm := rank_two π dim
  have hy' : Order.height y = 1 := hy ▸ (height_image π f x).trans hx
  let L := primeLine x
  let M := f.lineMap (primeLine y)
  let s := primeEquation x
  let t := f.rawMap (primeEquation y)
  have hr : L.Reg s := (cuts_cartier (prime_cartier sm x hx)).reg
  have ht : M.Reg t := ((cuts_cartier (prime_cartier sm y hy')).reg).pull f
  have hsne : X.atGen s ≠ 0 := prime_equation_ne sm hx _
  have htne : X.atGen t ≠ 0 := by
    unfold t
    rw [f.atGen_rawMap]
    exact (map_ne_zero _).mpr (prime_equation_ne sm hy' _)
  let a := X.atGen t / X.atGen s ^ n
  refine ⟨n,hn,hlen,frame_iso π dim (div_ne_zero htne (pow_ne_zero n hsne)) ?_⟩
  intro z hz
  change LocalUnit z ((M/L^n).coeff z * a)
  have he : (M/L^n).coeff z * a = X.toFn z (t z) / X.toFn z (s z)^n := by
    unfold a
    rw [coeff_div,coeff_pow,div_mul_div_comm,← mul_pow,← (hr z).toFn,← (ht z).toFn]
  rw [he]
  exact hframe z

end DML.Ramification
