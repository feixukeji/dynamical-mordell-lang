module

public import DownDegree
public import PlaceSubsequence

/-! A section in the k-th fibre ideal intersects each sufficiently
late branch over the chosen point to order at least a fixed multiple
of d^k times the layer degree. Cancel that degree by Bézout. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}
namespace NormalizedChain

theorem section_degree_lower [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) {f : X ⟶ X} (c : NormalizedChain π f)
    (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hp : (f.lineMap H).Isomorphic (H^d))
    {D : Set X} (hD : IsClosed D) (hinv : (⇑f) ⁻¹' D = D)
    (h : c.MarkedLow D) (hoff : ∀ i, c.x i ∉ D)
    {M : ℕ} (hM : ∀ᶠ i in atTop, ∀ z ∈ c.places D i,
      (c.deg H i).toNat ≤ M * (localLength (c.ν i) z).toNat)
    {p : X} (hc : ∀ i, p ∈ c.centres D i)
    {k b : ℕ} {s : X.Raw} (hs : (H^b).Reg s) (hn : s ≠ 0)
    (hmem : s p ∈ localIdeal f p k) :
    d^k ≤ M*b := by
  obtain ⟨N,hN⟩ := c.place_lengths hD hinv h hoff
  obtain ⟨i,hi,hB,hs'⟩ := ((eventually_ge_atTop N).and (hM.and
    ((tendsto_add_atTop_nat k).eventually (c.branch_section_bound dim hs hn)))).exists
  obtain ⟨z,hz,hp'⟩ := hc (i+k)
  have hm : s (c.ν (i+k) z) ∈ localIdeal f (c.ν (i+k) z) k := by rwa [hp']
  have hle := c.down_section i k z s hm
  obtain ⟨_,_⟩ := c.finite_down i k
  have hl := hN i hi k z hz
  rw [hl] at hle
  obtain ⟨hzs,hfinite⟩ := hs' z
  have hcost := (ENat.toNat_le_toNat hle hfinite).trans hzs
  rw [ENat.toNat_mul,ENat.toNat_natCast] at hcost
  have hbase : c.down i k z ∈ c.places D i := (c.down_places hinv i k).ge hz
  have hpt := hB _ hbase
  have hpos : 0 < c.deg H (i+k) :=
    ample_degree_pos (c.curves (i+k)).smooth (ha.pull_affine (c.ν (i+k)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (c.deg H (i+k)).toNat by omega)
  calc
    _ = (c.deg H i).toNat * coverDegree (c.down i k) := by
      rw [mul_comm _ (coverDegree _),c.down_degree hf ha hp]
    _ ≤ M * (localLength (c.ν i) (c.down i k z)).toNat * coverDegree (c.down i k) :=
      Nat.mul_le_mul_right _ hpt
    _ ≤ _ := by rw [mul_assoc,mul_assoc]; exact Nat.mul_le_mul_left M hcost

end NormalizedChain
end DML.Ramification
