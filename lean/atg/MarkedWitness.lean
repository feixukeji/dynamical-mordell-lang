import LineAttraction
import PlaneAlternatives

/-! The exceptional centres and all the contact estimates on a
single sequence of normalized curves. -/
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

structure MarkedWitness (f : space K ⟶ space K) (l : Line K) (d : ℕ) where
  c : NormalizedChain (base K) f
  off : ∀ i, c.x i ∉ l.carrier
  low : c.MarkedLow l.carrier
  grows : Tendsto (c.deg (hyperplane K)) atTop atTop
  nonempty : (c.centres l.carrier 0).Nonempty
  constant : ∀ i, c.centres l.carrier i = c.centres l.carrier 0
  maximal : ∀ z ∈ c.centres l.carrier 0, IsClosed {z} ∧ f z = z ∧
    localLength f z = (d:ℕ∞)^2 ∧ (⇑f) ⁻¹' {z} = {z} ∧ MaximalAttraction f z d ∧
    ∀ k : ℕ, localIdeal f z (k+1) ≤ maximalIdeal ((space K).Os z)^(d^k)
  s : (space K).Raw
  u : (space K).Rawˣ
  regular : (hyperplane K).Reg s
  equation : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier
  power : f.rawMap s = u.val * s^d
  contacts : ∀ B : ℤ, ∀ᶠ i in atTop, ∀ z ∈ c.places l.carrier i, B < c.contact s i z
  multiplicity : ∃ M : ℕ, 0 < M ∧ ∀ᶠ i in atTop, ∀ z ∈ c.places l.carrier i,
    (c.deg (hyperplane K) i).toNat ≤ M * (localLength (c.ν i) z).toNat

include hf hd hp hl in
theorem LineChain.witness (h : LineChain f l d) : Nonempty (MarkedWitness f l d) := by
  obtain ⟨c,ho,hm,hg,hne,he,hmax⟩ := h.maximal hf hd hp l hl
  obtain ⟨s,u,hs,heq,hu⟩ := line_pull_power hf hd hp l hl
  refine ⟨⟨c,ho,hm,hg,hne,he,hmax,s,u,hs,heq,hu,?_,?_⟩⟩
  · exact c.contact_growth hf (ample K) (by omega) hp l.closed hl hm ho hs heq hu hg
  · exact c.point_order_growth hf (ample K) (by omega) hp l.closed hl hm ho hs heq hu
      (fun x hx hcl => line_ideal_bound hf hp l hl hs heq x hcl hx)

omit [IsFinite f] [IsDominant f] [CharZero K] [IsAlgClosed K] in
theorem MarkedWitness.centre_bound (w : MarkedWitness f l d) :
    (w.c.centres l.carrier 0).Finite ∧ (w.c.centres l.carrier 0).ncard ≤ 2 :=
  ⟨(w.low 0).1.image _,(Set.ncard_image_le (w.low 0).1).trans (w.low 0).2.1⟩

omit [IsFinite f] [IsDominant f] in
theorem MarkedWitness.stable (w : MarkedWitness f l d) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) :
    ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ ∀ᶠ i in atTop,
      (w.c.places l.carrier i).ncard = r ∧
      ∀ k : ℕ, BijOn (w.c.down i k) (w.c.places l.carrier (i+k)) (w.c.places l.carrier i) ∧
        ∀ z ∈ w.c.places l.carrier (i+k),
          (⇑(w.c.down i k)) ⁻¹' {w.c.down i k z} = {z} ∧
          letI := (w.c.finite_down i k).2
          localLength (w.c.down i k) z = (coverDegree (w.c.down i k) : ℕ∞) := by
  obtain ⟨N,hN⟩ := w.c.places_stable hl w.low
  obtain ⟨M,hM⟩ := w.c.place_lengths l.closed hl w.low w.off
  let r := (w.c.places l.carrier N).ncard
  have hr : 0 < r := (Set.ncard_pos (w.low N).1).mpr
    (line_places_nonempty (w.c.prime N) (w.c.curves N) l)
  have hr' : r ≤ 2 := (w.low N).2.1
  refine ⟨r,by omega,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M] with i hi hj
  exact ⟨by obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi; exact (hN N le_rfl k).1,
    fun k => ⟨(hN i hi k).2.1,fun z hz => ⟨(hN i hi k).2.2 z hz,hM i hj k z hz⟩⟩⟩

end DML.ProjectivePlane
