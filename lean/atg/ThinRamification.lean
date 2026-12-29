module

public import BlockGrowth

/-! A purely algebraic small-multiplicity theorem on smooth surfaces.
On the curve in question we exclude only periodic points that are the
unique inverse image under a return map. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology Asymptotics IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped ENat

variable {X : Scheme.{0}} (f : X ⟶ X)

/-- A periodic closed point with a singleton inverse fibre for a return map. -/
def exceptionalPoints : Set X :=
  {z | IsClosed {z} ∧ ∃ a : ℕ, 0 < a ∧ (⇑f)^[a] z = z ∧ ∀ y, (⇑f)^[a] y = z → y = z}

/-- Up to finitely many closed points, all local degrees at least d
occur on a fixed finite list of nonperiodic curves. -/
def ThinRamification (d : ℕ) : Prop :=
  ∃ s : Finset X, (∀ y ∈ s, Order.height y = 1 ∧ NonReturning f y) ∧
    ∀ᶠ z in cofinite, IsClosed {z} → ¬ localLength f z ≤ ↑(d-1 : ℕ) →
      ∃ y ∈ s, z ∈ closure {y}

theorem exceptional_stable {z : X} (hz : z ∈ exceptionalPoints f) (k : ℕ)
    [IsFinite f] [IsDominant f] : (⇑f)^[k] z ∈ exceptionalPoints f := by
  obtain ⟨hc,a,ha,he,hu⟩ := hz
  have hclosed (n : ℕ) : IsClosed {(⇑f)^[n] z} := by
    induction n with
    | zero => exact hc
    | succ n ih => rw [iterate_succ_apply']; exact image_closed f ih
  have hpow (n : ℕ) : (⇑f)^[a*n] z = z := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,iterate_add_apply,he,ih]
  refine ⟨hclosed k,a,ha,by rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,he],?_⟩
  intro y hy
  have si : Surjective (⇑f) := f.surjective
  let m := a*(k+1) - k
  have hkm : m+k = a*(k+1) :=
    Nat.sub_add_cancel ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ ha))
  have hm : (⇑f)^[m] y = z := by
    apply hu
    rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,hy,← iterate_add_apply,hkm,hpow]
  obtain ⟨w,hw⟩ := si.iterate k y
  have hw' : (⇑f)^[a*(k+1)] w = z := by
    rw [← hkm,iterate_add_apply,hw,hm]
  have unique (n : ℕ) (h : (⇑f)^[a*n] w = z) : w = z := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply] at h
      exact ih (hu _ h)
  exact hw.symm.trans (congrArg _ (unique _ hw'))

variable {K : Type} [Field K] [CharZero K] [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    [IsFinite f] [IsDominant f] (hf : f ≫ π = π)

omit [IsProjective π] [IsFinite f] in
include dim hf in
theorem critical_cover {z : X} (hz : ¬ f.EtaleAt z) : ∃ y ∈ primes f, z ∈ closure {y} := by
  have h := rank_two π dim
  have hn : ¬ f.SmoothAt z := by
    intro hs
    apply hz
    apply hs.etaleAt
    have he := hs.rdim_comp (π.smoothAt _)
    rw [hf,h.rdim,h.rdim] at he
    omega
  obtain ⟨y,hy,h1,h2⟩ := critical_prime π dim f hf z hn
  exact ⟨y,⟨h1,h2⟩,specializes_iff_mem_closure.mp hy⟩

omit [IsFinite f] in
include dim hf in
theorem thin_of_nonperiodic {d : ℕ} (hd : 1 < d)
    (hn : ∀ y ∈ primes f, NonReturning f y) : ThinRamification f d := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hs := primes_finite π dim f hf
  refine ⟨hs.toFinset,fun y hy => ?_,Eventually.of_forall fun z _ hz => ?_⟩
  · exact ⟨(hs.mem_toFinset.mp hy).1,hn y (hs.mem_toFinset.mp hy)⟩
  · have he : ¬ f.EtaleAt z := fun h => hz (by rw [length_etale h]; exact_mod_cast (show 1 ≤ d-1 by omega))
    obtain ⟨y,hy,hz'⟩ := critical_cover f π dim hf he
    exact ⟨y,hs.mem_toFinset.mpr hy,hz'⟩

end DML.Ramification
