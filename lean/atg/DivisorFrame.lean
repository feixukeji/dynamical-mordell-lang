module

public import DivisorUnit

/-! Triviality is detected at codimension one. There are only finitely
many height-one points where a nonzero rational section fails to frame. -/
@[expose] public noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry DML.Ramification

variable {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)

include π dim in
omit [IsProjective π] in
theorem frame_iso {L M : X.Line} {a : X.Fn} (ha : a ≠ 0)
    (h : ∀ y : X, Order.height y = 1 → LocalUnit y ((M/L).coeff y * a)) :
    L.Isomorphic M := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have ht (x : X) : LocalUnit x ((M/L).coeff x * a) := by
    have : IsNoetherianRing (X.Os x) := (inferInstance : IsNoetherianRing (X.presheaf.stalk x))
    have := normal_of_smooth π x
    rw [localUnit_iff ha]
    exact ⟨Regular.of_dvr fun y _ _ => ((localUnit_iff ha).mp (h y (height_dvr π dim y))).1,
      Regular.of_dvr fun y _ _ => ((localUnit_iff ha).mp (h y (height_dvr π dim y))).2⟩
  let s := (M/L).extendFn a
  have hs : (M/L).Reg s := fun x => ((localUnit_iff ha).mp (ht x)).1.regAt_extendFn
  have hu : IsUnit s := by
    apply Pi.isUnit_iff.mpr
    intro x
    obtain ⟨u,hu⟩ := ht x
    have he : s x = u.val := X.toFn_injective x
      (((localUnit_iff ha).mp (ht x)).1.toFn_extendFn.trans hu.symm)
    rw [he]
    exact u.isUnit
  exact ⟨hu.unit,principal_mul_eq_iff.mpr hs⟩

include π dim in
omit [Smooth π] in
theorem finite_frame (L : X.Line) {a : X.Fn} (ha : a ≠ 0) :
    {y : X | Order.height y = 1 ∧ ¬ LocalUnit y (L.coeff y * a)}.Finite := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have ho : IsOpen {y : X | L.Regular y a ∧ (L⁻¹).Regular y a⁻¹} :=
    isOpen_iff_mem_nhds.mpr fun _ hy => hy.1.eventually.and hy.2.eventually
  have hg : genericPoint X ∈ {y : X | L.Regular y a ∧ (L⁻¹).Regular y a⁻¹} :=
    ⟨regular_genericPoint ..,regular_genericPoint ..⟩
  exact (finite_primes_in π dim ho.isClosed_compl (not_not.mpr hg)).subset
    (fun _ hy => ⟨fun hr => hy.2 ((localUnit_iff ha).mpr hr),hy.1⟩)

end DML.Picard
