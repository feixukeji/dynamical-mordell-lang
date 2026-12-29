import PrimeChainExclusion
import ChainExclusionNumeric

/-! Proposition exclude in §7, stated on prime curves of the original
surface. All normalizations, induced maps and degree identities used
in the proof are constructed here. The genus restriction is expressed
by failure of general type on the reduced image curve. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Order Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} [IsProjective π]

theorem exclude_prime_chain_numeric [AlgebraicGeometry.IsIntegral X] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : numClass (f.lineMap H) = (d:ℝ) • numClass H)
    {x : X} (hx : x ∈ primes f) (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x))
    (hself : 0 < weight (primeLine x) x)
    {M : ℕ → ℕ} (hm : ∀ k, MultiplicityBound x f k (M k))
    (hsmall : (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k))
    (y : ℕ → X) (hy : ∀ i, height (y i) = 1) (hinj : Function.Injective y)
    (hstep : ∀ i, f (y (i+1)) = y i)
    (hlow : ∀ i, ¬ LogGeneral (incl (y i) ≫ π) ∅) :
    ¬ Tendsto (fun i => weight H (y i)) atTop atTop := by
  classical
  let c (i) := (CurveModel.exists_model π (y i) (hy i)).some
  choose u hfin hdom hcomm using fun i => (c (i+1)).next (c i) f (hstep i)
  let seq : NormalizedChain π f := ⟨y,hy,hinj,c,u,hcomm⟩
  have hcanon : LowCanonical seq := fun i => (c i).low (hlow i)
  intro h
  apply exclude_normalized_numeric dim hf ha hd hp hx hi hself hm hsmall seq hcanon
  exact tendsto_atTop_mono (fun i => (c i).degree_ge (hy i) ha) h

end DML.Ramification
