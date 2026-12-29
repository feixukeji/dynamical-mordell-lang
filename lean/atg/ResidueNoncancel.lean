import GeometricQuadratic
import BranchStalkFacts

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification
attribute [local instance] integral

set_option backward.isDefEq.respectTransparency false in
theorem residue_noncancel {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} (hp : IsClosed {p}) (W : AddValuation (space K).Fn (WithTop ℤ))
    (H : ∀ a : (space K).Os p, 0 ≤ W ((space K).toFn p a) ∧
      (IsUnit a ↔ W ((space K).toFn p a) = 0))
    (R : (space K).Fn)
    (hR : letI := (base K).spFn.toAlgebra
      ∀ P : Polynomial K, P ≠ 0 → W (Polynomial.aeval R P) = 0)
    (a b : (space K).Os p) (ha : IsUnit a) :
    W ((space K).toFn p a + R * (space K).toFn p b) = 0 := by
  classical
  have := integral K
  have := IsProjective.isProper (base K)
  let := (base K).spFn.toAlgebra
  let F := (space K).toFn p
  let ι := (base K).spOs p
  have hc (k : K) : F (ι k) = algebraMap K (space K).Fn k :=
    (base K).toFn_spOs p k
  have hpos {x : (space K).Os p} (hx : x ∈ maximalIdeal _) : 0 < W (F x) := by
    exact lt_of_le_of_ne (H x).1 (Ne.symm (fun h =>
      (mem_nonunits_iff.mp hx) ((H x).2.mpr h)))
  obtain ⟨α,hα⟩ := residue_lifts (base K) p hp a
  obtain ⟨β,hβ⟩ := residue_lifts (base K) p hp b
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, map_zero, sub_zero] at hα
    exact (mem_nonunits_iff.mp hα) ha
  have hpoly : Polynomial.C α + Polynomial.X * Polynomial.C β ≠ 0 := by
    intro h
    have hh := congrArg (Polynomial.eval 0) h
    simp at hh
    exact hα0 hh
  have hconst : W (algebraMap K (space K).Fn α + R * algebraMap K _ β) = 0 := by
    simpa only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using
      hR _ hpoly
  have hR0 : W R = 0 := by
    simpa using hR Polynomial.X Polynomial.X_ne_zero
  have hrem : 0 < W (F (a - ι α) + R * F (b - ι β)) := by
    apply (lt_min (hpos hα) ?_).trans_le (W.map_add ..)
    rw [W.map_mul, hR0, zero_add]
    exact hpos hβ
  have he : F a + R * F b =
      (algebraMap K (space K).Fn α + R * algebraMap K _ β) +
        (F (a - ι α) + R * F (b - ι β)) := by
    rw [map_sub, map_sub, hc, hc]
    ring
  change W (F a + R * F b) = 0
  rw [he, W.map_add_eq_of_lt_left (hconst ▸ hrem), hconst]

set_option backward.isDefEq.respectTransparency false in
theorem residue_noncancel_inv {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} (hp : IsClosed {p}) (W : AddValuation (space K).Fn (WithTop ℤ))
    (H : ∀ a : (space K).Os p, 0 ≤ W ((space K).toFn p a) ∧
      (IsUnit a ↔ W ((space K).toFn p a) = 0))
    (R : (space K).Fn)
    (hR : letI := (base K).spFn.toAlgebra
      ∀ P : Polynomial K, P ≠ 0 → W (Polynomial.aeval R P) = 0)
    (a b : (space K).Os p) (ha : IsUnit a) :
    W ((space K).toFn p a + R⁻¹ * (space K).toFn p b) = 0 := by
  classical
  have := integral K
  have := IsProjective.isProper (base K)
  let := (base K).spFn.toAlgebra
  let F := (space K).toFn p
  let ι := (base K).spOs p
  have hc (k : K) : F (ι k) = algebraMap K (space K).Fn k :=
    (base K).toFn_spOs p k
  have hpos {x : (space K).Os p} (hx : x ∈ maximalIdeal _) : 0 < W (F x) := by
    exact lt_of_le_of_ne (H x).1 (Ne.symm (fun h =>
      (mem_nonunits_iff.mp hx) ((H x).2.mpr h)))
  obtain ⟨α,hα⟩ := residue_lifts (base K) p hp a
  obtain ⟨β,hβ⟩ := residue_lifts (base K) p hp b
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, map_zero, sub_zero] at hα
    exact (mem_nonunits_iff.mp hα) ha
  have hpoly : Polynomial.C β + Polynomial.X * Polynomial.C α ≠ 0 := by
    intro h
    have hh := congrArg (fun P : Polynomial K => P.coeff 1) h
    simp at hh
    exact hα0 hh
  have hR0 : W R = 0 := by
    simpa using hR Polynomial.X Polynomial.X_ne_zero
  have hRn : R ≠ 0 := fun h => by simp [h] at hR0
  have hRi : W R⁻¹ = 0 := by rw [W.map_inv, hR0, neg_zero]
  have hconst : W (algebraMap K (space K).Fn α + R⁻¹ * algebraMap K _ β) = 0 := by
    have hh : W (algebraMap K (space K).Fn β + R * algebraMap K _ α) = 0 := by
      simpa only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using hR _ hpoly
    have he : algebraMap K (space K).Fn α + R⁻¹ * algebraMap K _ β =
        R⁻¹ * (algebraMap K _ β + R * algebraMap K _ α) := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hRn, one_mul, add_comm]
    rw [he, W.map_mul, hRi, hh, zero_add]
  have hrem : 0 < W (F (a - ι α) + R⁻¹ * F (b - ι β)) := by
    apply (lt_min (hpos hα) ?_).trans_le (W.map_add ..)
    rw [W.map_mul, hRi, zero_add]
    exact hpos hβ
  have he : F a + R⁻¹ * F b =
      (algebraMap K (space K).Fn α + R⁻¹ * algebraMap K _ β) +
        (F (a - ι α) + R⁻¹ * F (b - ι β)) := by
    rw [map_sub, map_sub, hc, hc]
    ring
  change W (F a + R⁻¹ * F b) = 0
  rw [he, W.map_add_eq_of_lt_left (hconst ▸ hrem), hconst]


end DML.ProjectivePlane
