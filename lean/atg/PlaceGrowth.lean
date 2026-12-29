module

public import BoundaryContact

@[expose] public noncomputable section
namespace DML.Ramification.NormalizedChain
open AlgebraicGeometry CategoryTheory Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem contact_growth {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X}
    (c : NormalizedChain π f) (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 0 < d) (hp : (f.lineMap H).Isomorphic (H^d))
    {D : Set X} (hD : IsClosed D) (hinv : (⇑f) ⁻¹' D = D) (h : c.MarkedLow D)
    (hoff : ∀ i, c.x i ∉ D) {s : X.Raw} (hs : H.Reg s)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ D) {u : X.Rawˣ}
    (hu : f.rawMap s = u.val * s^d) (hg : Tendsto (c.deg H) atTop atTop)
    (B : ℤ) : ∀ᶠ i in atTop, ∀ z ∈ c.places D i, B < c.contact s i z := by
  classical
  obtain ⟨N,hN⟩ := c.place_lengths hD hinv h hoff
  have hlen (i : ℕ) (hi : N ≤ i) (z : c.E (i+1)) (hz : z ∈ c.places D (i+1)) :
      localLength (c.step i) z = (coverDegree (c.step i) : ℕ∞) := by
    have hh := hN i hi 1 z hz
    simpa only [down, Nat.add_zero, Category.comp_id] using hh
  have bound (i : ℕ) (hi : N ≤ i) :
      ∀ z ∈ c.places D i, c.deg H i ≤ c.deg H N * c.contact s i z := by
    induction i, hi using Nat.le_induction with
    | base =>
      intro z hz
      have hp' := c.contact_pos hs he hoff N hz
      have hpos : 0 ≤ c.deg H N := (ample_degree_pos (c.curves N).smooth (ha.pull_affine (c.ν N))).le
      nlinarith
    | succ i hi ih =>
      intro z hz
      have hz' : c.step i z ∈ c.places D i := by
        rw [← c.step_places hinv] at hz
        exact hz
      have hb := ih _ hz'
      have ht := c.contact_step hs he hoff hu i z (hlen i hi z hz)
      have hr := c.relation hf hp i
      have hq : 0 < (coverDegree (c.step i) : ℤ) := by
        have hdi := ample_degree_pos (c.curves (i+1)).smooth (ha.pull_affine (c.ν (i+1)))
        have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
        by_contra! hn
        have hq0 : (coverDegree (c.step i) : ℤ) = 0 :=
          le_antisymm hn (by exact_mod_cast Nat.zero_le (coverDegree (c.step i)))
        rw [hq0, zero_mul] at hr
        change 0 < c.deg H (i+1) at hdi
        exact (ne_of_gt (mul_pos hd' hdi)) hr.symm
      have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
      apply (mul_le_mul_iff_right₀ hd').mp
      calc
        (d : ℤ) * c.deg H (i+1) = (coverDegree (c.step i) : ℤ) * c.deg H i := hr.symm
        _ ≤ (coverDegree (c.step i) : ℤ) * (c.deg H N * c.contact s i (c.step i z)) :=
          mul_le_mul_of_nonneg_left hb hq.le
        _ = (d : ℤ) * (c.deg H N * c.contact s (i+1) z) := by
          calc
            _ = c.deg H N * ((coverDegree (c.step i) : ℤ) * c.contact s i (c.step i z)) := by ring
            _ = _ := by rw [ht]; ring
  have hpos : 0 ≤ c.deg H N := (ample_degree_pos (c.curves N).smooth (ha.pull_affine (c.ν N))).le
  filter_upwards [eventually_ge_atTop N, hg.eventually (eventually_gt_atTop (c.deg H N * B))]
    with i hi hi' z hz
  by_contra! hn
  exact (not_le_of_gt hi') ((bound i hi z hz).trans (mul_le_mul_of_nonneg_left hn hpos))

end DML.Ramification.NormalizedChain
