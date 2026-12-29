module

public import PointOrderGrowth
public import SectionBranchBound

/-! Compare the degree of an arbitrary return along the chain to
its two layer degrees. Track a section belonging to the pullback
of the maximal ideal at a prescribed boundary point. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}
open DML.Extension
open scoped ENat

omit [IsAlgClosed K] [CharZero K] in
theorem vanishing_fibre {Y : Scheme.{0}} (ν : Y ⟶ X) (g : X ⟶ X)
    (s : X.Raw) (z : Y) (hs : s (ν z) ∈ fibreIdeal g (ν z)) :
    localLength (ν ≫ g) z ≤ vanishing (ν.rawMap s) z := by
  have hsub : Ideal.span {ν.rawMap s z} ≤ fibreIdeal (ν ≫ g) z := by
    rw [fibre_comp,Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ hs
  change Module.length _ (_ ⧸ fibreIdeal _ _) ≤ Module.length _ (_ ⧸ Ideal.span {_})
  erw [Module.length_quotient,Module.length_quotient]
  exact Order.coheight_anti hsub

namespace NormalizedChain
variable {f : X ⟶ X} (c : NormalizedChain π f)
    (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hp : (f.lineMap H).Isomorphic (H^d))

omit [IsAlgClosed K] [CharZero K] in
theorem down_flat (i k : ℕ) : Flat (c.down i k) := by
  have := (c.finite_down i k).1
  have hi := (c.curves i).smooth
  have hj := (c.curves (i+k)).smooth
  have := hi.smooth
  have := hj.smooth
  exact (c.down i k).flat_of_smooth_lqf (c.base (i+k)) (c.base i)
    (fun z => by rw [hi.rdim,hj.rdim])

include hf ha hp in
omit [CharZero K] in
theorem down_degree (i k : ℕ) :
    letI := (c.finite_down i k).2
    coverDegree (c.down i k) * (c.deg H i).toNat = d^k * (c.deg H (i+k)).toNat := by
  obtain ⟨_,_⟩ := c.finite_down i k
  have := c.down_flat i k
  have hi := (c.curves i).smooth
  have hj := (c.curves (i+k)).smooth
  have e := flat_projection (c.base i) (dim_curve hi) (c.base (i+k)) (dim_curve hj)
    (c.down i k) (c.down_over hf i k) ((c.ν i).lineMap H)
  have he : (c.down i k).lineMap ((c.ν i).lineMap H) =
      (c.ν (i+k) ≫ morphismIterate f k).lineMap H := by
    rw [← c.down_comm,Scheme.Hom.comp_lineMap (c.down i k) (c.ν i)]; rfl
  rw [he,degree_after_iterate hj f hp] at e
  have hpos (j) : 0 < c.deg H j :=
    ample_degree_pos (c.curves j).smooth (ha.pull_affine (c.ν j))
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg (hpos i).le,
    Int.toNat_of_nonneg (hpos (i+k)).le,Nat.cast_pow]
  exact e.symm

omit [CharZero K] [IsAlgClosed K] in
theorem down_section (i k : ℕ) (z : c.E (i+k)) (s : X.Raw)
    (hs : s (c.ν (i+k) z) ∈ localIdeal f (c.ν (i+k) z) k) :
    localLength (c.ν i) (c.down i k z) * localLength (c.down i k) z ≤
      vanishing ((c.ν (i+k)).rawMap s) z := by
  have := c.down_flat i k
  rw [← fibre_length_comp,c.down_comm]
  exact vanishing_fibre _ _ _ _ hs

end NormalizedChain
end DML.Ramification
