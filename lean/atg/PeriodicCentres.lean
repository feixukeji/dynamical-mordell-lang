import ExcessOnLine
import PlaceSubsequence
import BoundaryRepeat
import InvariantOpenChain

/-! All centres on a totally invariant line are periodic. At
arbitrarily late layers every centre is a point of excess local
degree. This does not require smoothness of the plane curves. -/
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

omit [IsFinite f] [IsDominant f] [CharZero K] [IsAlgClosed K] in
theorem line_invariant_iterate (f : space K ⟶ space K)
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (n : ℕ) :
    (⇑(morphismIterate f n)) ⁻¹' l.carrier = l.carrier := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (⇑(morphismIterate f n)) ⁻¹' ((⇑f) ⁻¹' l.carrier) = l.carrier
    rwa [hl]

variable (c : NormalizedChain (base K) f) (ho : ∀ i, c.x i ∉ l.carrier)
    (hm : c.MarkedLow l.carrier) (hg : Tendsto (c.deg (hyperplane K)) atTop atTop)

omit [IsDominant f] [IsFinite f] in
theorem centre_nonempty (i : ℕ) : (c.centres l.carrier i).Nonempty :=
  (line_places_nonempty (c.prime i) (c.curves i) l).image _

include hf hd hp hl ho hm hg

omit [IsDominant f] [CharZero K] in
theorem frequent_excess :
    ∃ᶠ i in atTop, c.centres l.carrier i ⊆ lineExcess f l d := by
  have hlarge := c.step_large hf (ample K) (by omega : 0 < d) hp hg
  have hlen := c.large_at_places l.closed hl hm ho
  apply frequently_atTop.mpr
  intro N
  obtain ⟨i,hbig,hz,hi⟩ := (hlarge.and_eventually (hlen.and (eventually_ge_atTop N))).exists
  refine ⟨i+1,by omega,?_⟩
  rintro _ ⟨z,hz',rfl⟩
  exact ⟨hz',(show (d:ℕ∞) < (coverDegree (c.step i) : ℕ∞) by exact_mod_cast hbig).trans_le
    (hz z hz')⟩

theorem periodic_centres : ∃ r : ℕ, 0 < r ∧ ∀ i,
    c.centres l.carrier (i+r) = c.centres l.carrier i ∧
      ∀ x ∈ c.centres l.carrier i, (⇑f)^[r] x = x :=
  boundary_repeat f (c.centres l.carrier) (c.centres_image hl)
    (line_excess_finite hf hp l hl) (frequent_excess hf hd hp l hl c ho hm hg)

theorem fixed_excess_iterate : ∃ r : ℕ, 0 < r ∧
    ∃ b : NormalizedChain (base K) (morphismIterate f r),
      (∀ i, b.x i ∉ l.carrier) ∧ b.MarkedLow l.carrier ∧
      Tendsto (b.deg (hyperplane K)) atTop atTop ∧
      (∀ i, b.centres l.carrier i = b.centres l.carrier 0) ∧
      (∀ z ∈ b.centres l.carrier 0, morphismIterate f r z = z ∧
        ((d^r:ℕ):ℕ∞) < localLength (morphismIterate f r) z) := by
  obtain ⟨r,hr,hrep⟩ := periodic_centres hf hd hp l hl c ho hm hg
  let b := c.every r hr
  have hbo (i) : b.x i ∉ l.carrier := ho _
  have hbm : b.MarkedLow l.carrier := fun i => hm _
  have hbg := c.every_growth hg r hr
  have heq (i : ℕ) : b.centres l.carrier i = b.centres l.carrier 0 :=
    c.every_centres hr (fun j => (hrep j).1) i
  refine ⟨r,hr,b,hbo,hbm,hbg,heq,?_⟩
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f r).1
  obtain ⟨i,hi⟩ := (frequent_excess (iterate_over f _ hf r) (one_lt_pow₀ hd hr.ne')
    (polarized_iterate f hp r) l (line_invariant_iterate l f hl r) b hbo hbm hbg).exists
  rw [heq] at hi
  intro z hz
  exact ⟨(iterate_apply f r z).trans ((hrep 0).2 z hz),(hi hz).2⟩

end DML.ProjectivePlane
