module

public import TraceExclusion
public import ExtendProjection

/-! Projection on the normalization extends across the points above
the vertex. Check commutativity on a dense open of each curve. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

variable {p : space K} {hc : IsClosed {p}} {f : space K ⟶ space K} {d : ℕ}
    (B : PencilBase f hc d) (c : NormalizedChain (base K) f)

omit [IsAlgClosed K] [CharZero K] in
theorem prime_off_vertex (hc : IsClosed {p}) (i : ℕ) :
    c.ν i (genericPoint (c.E i)) ≠ p := by
  rw [show c.ν i (genericPoint (c.E i)) = c.x i from (c.curves i).generic]
  intro he
  exact one_ne_zero ((c.prime i).symm.trans (height_zero_of_closed (he.symm ▸ hc)))

def AlongPencil (i : ℕ) (v : c.E i ⟶ source K) : Prop :=
  ∀ x : c.E i, ∀ z : (punctured hc).toScheme, c.ν i x = (punctured hc).ι z → v x = B.map z

omit [IsAlgClosed K] [CharZero K] in
theorem curve_projection_exists (i : ℕ) :
    ∃ v : c.E i ⟶ source K, v ≫ lineBase K = c.base i ∧ AlongPencil B c i v :=
  extend_projection (c.base i) (c.curves i).smooth B.toProjection (c.ν i) rfl
    (prime_off_vertex c hc i)

omit [CharZero K] in
theorem curve_projection_commutes (hf : f ≫ base K = base K)
    (i : ℕ) {u : c.E (i+1) ⟶ source K} {v : c.E i ⟶ source K}
    (hu : u ≫ lineBase K = c.base (i+1)) (hv : v ≫ lineBase K = c.base i)
    (hu' : AlongPencil B c (i+1) u) (hv' : AlongPencil B c i v) :
    c.step i ≫ v = u ≫ B.b := by
  let U := (c.ν (i+1)) ⁻¹ᵁ punctured hc
  have hx : genericPoint (c.E (i+1)) ∈ U := prime_off_vertex c hc _
  have := IsProjective.isProper (c.base (i+1))
  have he : (c.step i ≫ v) ≫ lineBase K = c.base (i+1) := by
    rw [Category.assoc,hv]
    unfold NormalizedChain.base NormalizedChain.ν
    rw [← Category.assoc,c.comm,Category.assoc,hf]
  have : LocallyOfFiniteType ((c.step i ≫ v) ≫ lineBase K) := by rw [he]; infer_instance
  apply ext_of_apply_eq (lineBase K) U U.isOpen.isLocallyClosed (U.isOpen.dense ⟨_,hx⟩)
  · intro x hx' _
    let z : (punctured hc).toScheme := ⟨c.ν (i+1) x,hx'⟩
    have h : c.ν i (c.step i x) = (punctured hc).ι (B.F z) := by
      rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply B.F,B.restrict]
      unfold NormalizedChain.ν
      rw [c.comm]
      rfl
    rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hv' _ _ h,hu' _ z rfl,
      ← Scheme.Hom.comp_apply,B.commute,Scheme.Hom.comp_apply]
  · rw [he,Category.assoc,B.base_over,hu]

end DML.ProjectivePlane
