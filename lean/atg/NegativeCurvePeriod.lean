import NegativeStep
import InvariantPrimeClosure

/-! Negative curves on a smooth projective surface under a
finite endomorphism of degree greater than one are periodic.
Their set is finite and totally invariant. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
variable (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)

include π dim hf

theorem negative_forward : MapsTo f (NegativePrime X) (NegativePrime X) := by
  intro x hx
  have hs := negative_preimage_unique π dim f hf hx
  exact ⟨(height_image π f x).trans hx.1,negative_step π dim f hf hx.1 rfl hs hx.2⟩

theorem negative_period (hdeg : 1 < coverDegree f) {x : X} (hx : x ∈ NegativePrime X) :
    ∃ n : ℕ, 0 < n ∧ (⇑f)^[n] x = x ∧ ∃ k : ℕ, k < n ∧ (⇑f)^[k] x ∈ primes f := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hinj : InjOn f (NegativePrime X) := by
    intro y hy z hz h
    exact ((negative_preimage_unique π dim f hf hy).le (show z ∈ (⇑f) ⁻¹' {f y} from h.symm)).symm
  apply finite_decrease_orbit f (NegativePrime X) (primes f) (negative_forward π dim f hf) hinj
    (primes_finite π dim f hf) (fun z => - weight (primeLine z) z)
  · exact fun z hz => neg_pos.mpr hz.2
  · intro z hz hnc
    exact neg_lt_neg (negative_step_decrease π dim f hf hz.1 rfl
      (negative_preimage_unique π dim f hf hz) hz.2 hnc hdeg)
  · exact hx

theorem negative_finite (hdeg : 1 < coverDegree f) : (NegativePrime X).Finite := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  exact finite_of_periodic_meets f (NegativePrime X) (primes f)
    (negative_forward π dim f hf) (primes_finite π dim f hf) (fun _ h => negative_period π dim f hf hdeg h)

theorem negative_invariant (hdeg : 1 < coverDegree f) : (⇑f) ⁻¹' NegativePrime X = NegativePrime X := by
  refine Subset.antisymm ?_ (negative_forward π dim f hf)
  intro z hz
  obtain ⟨n,hn,hret,_⟩ := negative_period π dim f hf hdeg (x := f z) hz
  have hv : (⇑f)^[n-1] (f z) ∈ NegativePrime X :=
    (negative_forward π dim f hf).iterate (n-1) hz
  have he : f ((⇑f)^[n-1] (f z)) = f z := by
    rw [← iterate_succ_apply' (⇑f) (n-1) (f z), show (n-1).succ=n by omega]
    exact hret
  have hz' : z = (⇑f)^[n-1] (f z) :=
    (negative_preimage_unique π dim f hf hv).le (by change f z = _; exact he.symm)
  exact hz'.symm ▸ hv

theorem negative_return (hdeg : 1 < coverDegree f) {x : X} (hx : x ∈ NegativePrime X) :
    ∃ n : ℕ, 0 < n ∧ (⇑(morphismIterate f n)) ⁻¹' {x} = {x} ∧
      (⇑(morphismIterate f n)) ⁻¹' closure {x} = closure {x} := by
  obtain ⟨n,hn,he,_⟩ := negative_period π dim f hf hdeg hx
  have hpre := negative_preimage_iterate π dim f hf hx (negative_forward π dim f hf) n
  rw [he] at hpre
  have hpre' : (⇑(morphismIterate f n)) ⁻¹' {x} = {x} := by
    rwa [show ⇑(morphismIterate f n) = (⇑f)^[n] from funext (iterate_apply f n)]
  have hdim := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f n).2
  exact ⟨n,hn,hpre',prime_closure_preimage (hpre'.ge (mem_singleton _)) hpre'⟩

end DML.Ramification
