import FrameIndependence
import RayFactorisation
import ParameterCancel

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical DML.Extension

set_option backward.isDefEq.respectTransparency false in
theorem BoundaryFrame.order_iff {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} {l : Line K} {p : space K} {d r : ℕ}
    (B : BoundaryFrame f l p d) (_hd : 1 < d) (hc : IsClosed {p}) (hfix : f p = p)
    (hr : 0 < r) (hrd : r ≤ d) :
    B.b ∈ maximalIdeal ((space K).Os p)^(r-1) ↔
      localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^r := by
  classical
  have := integral K
  have := (base K).isRegularLocalRing p
  have : IsDomain ((space K).Os p) := IsRegularLocalRing.isDomain _
  let M := maximalIdeal ((space K).Os p)
  let φ := fixedStalk f hfix
  have hm : M = Ideal.span {B.s p} ⊔ Ideal.span {B.t p} :=
    line_pair_germs l B.m B.different hc B.onLine B.cross B.regS B.regT B.eqS B.eqT
  have hs : Prime (B.s p) := ray_prime hc ⟨B.regS,l,B.onLine,B.eqS⟩
  have hnd : ¬ B.s p ∣ B.t p := by
    intro h
    have hh : M = Ideal.span {B.s p} := by
      rw [hm, sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr h)]
    have hg := Submodule.spanFinrank_span_le_ncard_of_finite
      (R := (space K).Os p) (Set.finite_singleton (B.s p))
    rw [Ideal.submodule_span_eq, ← hh, ← embeddingDim_eq_spanFinrank,
      plane_embedding_dim hc, Set.ncard_singleton] at hg
    omega
  have hsm : B.s p ∈ M := hm.ge (Ideal.mem_sup_left (Ideal.subset_span rfl))
  have htm : B.t p ∈ M := hm.ge (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hsφ : φ (B.s p) = B.u * (B.s p)^d := (fixed_raw_value f hfix B.s).trans B.pullS
  have htφ : φ (B.t p) = B.a * (B.t p)^d + B.s p * B.b :=
    (fixed_raw_value f hfix B.t).trans B.pullT
  have hloc : localIdeal f p 1 = M.map φ := by
    change fibreIdeal (morphismIterate f 1) p = _
    rw [show morphismIterate f 1 = f by simp [morphismIterate]]
    exact (fixedStalk_ideal f hfix).symm
  rw [hloc, hm, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton]
  have hsd : (B.s p)^d ∈ M^r :=
    (Ideal.pow_le_pow_right hrd) (Ideal.pow_mem_pow hsm d)
  have htd : (B.t p)^d ∈ M^r :=
    (Ideal.pow_le_pow_right hrd) (Ideal.pow_mem_pow htm d)
  have hs' : φ (B.s p) ∈ M^r := by rw [hsφ]; exact (M^r).mul_mem_left _ hsd
  have hta : B.a * (B.t p)^d ∈ M^r := (M^r).mul_mem_left _ htd
  change B.b ∈ M^(r-1) ↔ Ideal.span {φ (B.s p)} ⊔ Ideal.span {φ (B.t p)} ≤ M^r
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
  constructor
  · intro hb
    refine ⟨hs', ?_⟩
    rw [htφ]
    apply (M^r).add_mem hta
    have hh := Ideal.mul_mem_mul (show B.s p ∈ M^1 by simpa using hsm) hb
    rw [← pow_add, show 1 + (r-1) = r by omega] at hh
    exact hh
  · intro hh
    have hh' : B.s p * B.b ∈ M^r := by
      have ht' := hh.2
      rw [htφ] at ht'
      simpa using (M^r).sub_mem ht' hta
    have hrr : (r-1)+1 = r := Nat.sub_add_cancel hr
    rw [← hrr] at hh'
    exact cancel_parameter hs hnd hm _ hh'

theorem BoundaryFrame.residue_order_iff {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} {l : Line K} {p : space K} {d : ℕ}
    (B : BoundaryFrame f l p d) (hd : 1 < d) (hc : IsClosed {p}) (hfix : f p = p) :
    B.σ B.b = 0 ↔ localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^2 := by
  rw [← B.order_iff hd hc hfix (by decide : 0 < 2) (by omega : 2 ≤ d)]
  change B.σ B.b = 0 ↔ B.b ∈ maximalIdeal ((space K).Os p)^1
  rw [pow_one]
  constructor
  · intro h
    exact mem_nonunits_iff.mpr (fun hu => (hu.map B.σ).ne_zero h)
  · intro h
    exact not_ne_iff.mp (fun hn => (mem_nonunits_iff.mp h)
      (IsUnit.of_map B.σ _ (isUnit_iff_ne_zero.mpr hn)))

end DML.ProjectivePlane
