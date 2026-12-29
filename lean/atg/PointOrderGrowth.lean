module

public import PointOrderStep

/-! On every sufficiently late layer the multiplicity of each
branch at its centre is bounded below by a fixed positive fraction
of the whole degree. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace NormalizedChain

theorem point_order_growth {f : X ⟶ X} (c : NormalizedChain π f)
    (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 0 < d) (hp : (f.lineMap H).Isomorphic (H^d))
    {D : Set X} (hD : IsClosed D) (hinv : (⇑f) ⁻¹' D = D) (h : c.MarkedLow D)
    (hoff : ∀ i, c.x i ∉ D) {s : X.Raw} (hs : H.Reg s)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ D) {u : X.Rawˣ}
    (hu : f.rawMap s = u.val * s^d)
    (hideal : ∀ x ∈ D, IsClosed {x} →
      IsLocalRing.maximalIdeal (X.Os x)^d ≤ DML.Extension.fibreIdeal f x ⊔ Ideal.span {s x}) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ i in atTop, ∀ z ∈ c.places D i,
      (c.deg H i).toNat ≤ M * (localLength (c.ν i) z).toNat := by
  obtain ⟨N,hN⟩ := c.place_lengths hD hinv h hoff
  have hlen (i : ℕ) (hi : N ≤ i) (z : c.E (i+1)) (hz : z ∈ c.places D (i+1)) :
      localLength (c.step i) z = (coverDegree (c.step i) : ℕ∞) := by
    simpa only [down,Nat.add_zero,Category.comp_id] using hN i hi 1 z hz
  have hpos (i) : 0 < c.deg H i :=
    ample_degree_pos (c.curves i).smooth (ha.pull_affine (c.ν i))
  let b (i) := (c.deg H i).toNat
  let M := d*b N
  have hb (i) : 0 < b i := by have := hpos i; unfold b; omega
  have hM := Nat.mul_pos hd (hb N)
  have bound (i : ℕ) (hi : N ≤ i) :
      ∀ z ∈ c.places D i, b i ≤ M * (localLength (c.ν i) z).toNat ∧
        d*b i ≤ M * (vanishing ((c.ν i).rawMap s) z).toNat := by
    induction i,hi using Nat.le_induction with
    | base =>
      intro z hz
      have hv := c.contact_pos hs he hoff N hz
      have hv' : 0 < (vanishing ((c.ν N).rawMap s) z).toNat := by
        unfold contact at hv; exact_mod_cast hv
      have hm := ENat.toNat_pos (localLength_pos (c.ν N) z).ne'
        (c.local_finite_at_place hs he hoff N z hz)
      exact ⟨(Nat.le_mul_of_pos_left _ hd).trans (Nat.le_mul_of_pos_right _ hm),
        Nat.le_mul_of_pos_right _ hv'⟩
    | succ i hi ih =>
      intro z hz
      have hz' : c.step i z ∈ c.places D i := (c.step_places hinv i).ge hz
      have hl := hlen i hi z hz
      have hm := c.point_order_step hs he hoff hD hideal i z hz
      rw [hl,ENat.toNat_natCast] at hm
      have ht := c.contact_step hs he hoff hu i z hl
      unfold contact at ht
      have hr : coverDegree (c.step i) * b i = d * b (i+1) := by
        apply Nat.cast_injective (R := ℤ)
        unfold b
        rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg (hpos i).le,
          Int.toNat_of_nonneg (hpos (i+1)).le]
        exact c.relation hf hp i
      exact point_ratio_step hd (ih _ hz').1 (ih _ hz').2 hr (by exact_mod_cast ht) hm
  exact ⟨M,hM,(eventually_ge_atTop N).mono fun i hi z hz => (bound i hi z hz).1⟩

end NormalizedChain
end DML.Ramification
