import BoundarySystem
import FrameOrder

/-! The error coefficient retains the order of the fibre ideal even
at a moving point. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
open DML.Extension OAI.NumberTheory.Transcendence.MixedTate
variable (S : BoundarySystem f l d hl)

set_option backward.isDefEq.respectTransparency false in
theorem BoundarySystem.order_bound (p : BoundaryLabel f l) {r : ℕ}
    (hr : 0 < r) (hrd : r ≤ d)
    (hb : S.b p ∈ maximalIdeal ((space K).Os p.val)^(r-1)) :
    localIdeal f p.val 1 ≤ maximalIdeal ((space K).Os p.val)^r := by
  let q := labelStep hl p
  have hm : maximalIdeal ((space K).Os (f p.val)) =
      Ideal.span {S.s q.val} ⊔ Ideal.span {S.t q q.val} :=
    line_pair_germs l (S.m q) (S.different q) q.property.2.1 q.property.1 (S.incidence q)
      S.regularS (S.regular q) S.equationS (S.equation q)
  have hs : S.s p.val ∈ maximalIdeal ((space K).Os p.val) :=
    mem_nonunits_iff.mpr ((S.equationS _).mpr p.property.1)
  have ht : S.t p p.val ∈ maximalIdeal ((space K).Os p.val) :=
    mem_nonunits_iff.mpr ((S.equation p _).mpr (S.incidence p))
  have hpow : f.rawMap S.s p.val ∈ maximalIdeal ((space K).Os p.val)^r := by
    rw [S.powerS]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hrd (Ideal.pow_mem_pow hs d))
  have herr : S.s p.val * S.b p ∈ maximalIdeal ((space K).Os p.val)^r := by
    have h := Ideal.mul_mem_mul hs hb
    rw [← pow_succ',Nat.sub_add_cancel hr] at h
    exact h
  have hpull : f.rawMap (S.t q) p.val ∈ maximalIdeal ((space K).Os p.val)^r := by
    rw [S.pullT p]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hrd (Ideal.pow_mem_pow ht d))) herr
  change fibreIdeal (morphismIterate f 1) p.val ≤ _
  rw [show morphismIterate f 1 = f by simp [morphismIterate],fibreIdeal,hm,
    Ideal.map_sup,Ideal.map_span,Ideal.map_span,image_singleton,image_singleton]
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hpow)
    ((Ideal.span_singleton_le_iff_mem _).mpr hpull)

theorem BoundarySystem.order_iff (p : BoundaryLabel f l) {r : ℕ}
    (hr : 0 < r) (hrd : r ≤ d) :
    S.b p ∈ maximalIdeal ((space K).Os p.val)^(r-1) ↔
      localIdeal f p.val 1 ≤ maximalIdeal ((space K).Os p.val)^r :=
  ⟨S.order_bound l hl p hr hrd,S.order p r hr hrd⟩

include hd in
theorem BoundarySystem.residue_order_iff (p : BoundaryLabel f l) :
    S.σ p (S.b p) = 0 ↔ localIdeal f p.val 1 ≤ maximalIdeal ((space K).Os p.val)^2 := by
  have := S.localHom p
  rw [← S.order_iff l hl p (by decide : 0<2) (by omega : 2≤d)]
  change S.σ p (S.b p) = 0 ↔ S.b p ∈ maximalIdeal ((space K).Os p.val)^1
  rw [pow_one]
  constructor
  · intro h
    exact mem_nonunits_iff.mpr (fun hu => (hu.map (S.σ p)).ne_zero h)
  · intro h
    exact not_ne_iff.mp (fun hn => (mem_nonunits_iff.mp h)
      (IsUnit.of_map _ _ (isUnit_iff_ne_zero.mpr hn)))

end DML.ProjectivePlane
