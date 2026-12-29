import PeriodicCentres
import LineRamification
import PlaceGrowth
import FiniteTranscendence

/-! The marked chain after replacing the map by a common return.
All boundary centres are fixed, every place is eventually totally
ramified along the tower, and the contact orders diverge. -/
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
open OAI.NumberTheory.Transcendence.MixedTate

def LineChain (f : space K ⟶ space K) (l : Line K) (d : ℕ) : Prop :=
  ∃ c : NormalizedChain (base K) f, (∀ i, c.x i ∉ l.carrier) ∧
    c.MarkedLow l.carrier ∧ Tendsto (c.deg (hyperplane K)) atTop atTop ∧
    (c.centres l.carrier 0).Nonempty ∧
    (∀ i, c.centres l.carrier i = c.centres l.carrier 0) ∧
    (∀ z ∈ c.centres l.carrier 0, IsClosed {z} ∧ f z = z ∧ (d:ℕ∞) < localLength f z) ∧
    (∃ r : ℕ, (r = 1 ∨ r = 2) ∧ ∀ᶠ i in atTop,
      (c.places l.carrier i).ncard = r ∧
      ∀ k : ℕ, BijOn (c.down i k) (c.places l.carrier (i+k)) (c.places l.carrier i) ∧
        ∀ z ∈ c.places l.carrier (i+k),
          (⇑(c.down i k)) ⁻¹' {c.down i k z} = {z} ∧
          letI := (c.finite_down i k).2
          localLength (c.down i k) z = (coverDegree (c.down i k) : ℕ∞)) ∧
    ∃ (s : (space K).Raw) (u : (space K).Rawˣ),
      (hyperplane K).Reg s ∧ (∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier) ∧
      f.rawMap s = u.val * s^d ∧
      ∀ B : ℤ, ∀ᶠ i in atTop, ∀ z ∈ c.places l.carrier i, B < c.contact s i z

def PeriodicExcess (f : space K ⟶ space K) (l : Line K) (d : ℕ) : Prop :=
  ∃ (z : space K) (n : ℕ), z ∈ l.carrier ∧ IsClosed {z} ∧ 0 < n ∧
    morphismIterate f n z = z ∧ ((d^n : ℕ):ℕ∞) < localLength (morphismIterate f n) z

omit [IsDominant f] [IsFinite f] [IsAlgClosed K] [CharZero K] in
theorem LineChain.excess {n : ℕ} (hn : 0 < n)
    (h : LineChain (morphismIterate f n) l (d^n)) : PeriodicExcess f l d := by
  obtain ⟨c,_,_,_,⟨z,hz⟩,_,he,_⟩ := h
  obtain ⟨hc,he',hd'⟩ := he z hz
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨_,n,hx,hc,hn,he',hd'⟩

omit [IsDominant f] [IsFinite f] [IsAlgClosed K] [CharZero K] in
theorem places_closed (c : NormalizedChain (base K) f) (ho : ∀ i, c.x i ∉ l.carrier)
    (i : ℕ) (z : space K) (hz : z ∈ c.centres l.carrier i) : IsClosed {z} := by
  obtain ⟨p,hp,rfl⟩ := hz
  have := IsProjective.isProper (c.base i)
  have : IsNoetherian (c.E i) := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (c.base i)
  have : JacobsonSpace (c.E i) := LocallyOfFiniteType.jacobsonSpace (c.base i)
  have hne : c.places l.carrier i ≠ univ := fun e =>
    ho i ((c.curves i).generic ▸
      (show c.ν i (genericPoint _) ∈ l.carrier from e.ge (mem_univ _)))
  have hcl := (finite_closed_curve (dim_curve (c.curves i).smooth)
    (l.closed.preimage (c.ν i).continuous) hne).2 hp
  simpa using (c.ν i).isClosedMap _ hcl

include hf hd hp hl

theorem line_chain_of_centres (c : NormalizedChain (base K) f)
    (ho : ∀ i, c.x i ∉ l.carrier) (hm : c.MarkedLow l.carrier)
    (hg : Tendsto (c.deg (hyperplane K)) atTop atTop)
    (heq : ∀ i, c.centres l.carrier i = c.centres l.carrier 0)
    (hfix : ∀ z ∈ c.centres l.carrier 0, f z = z ∧ (d:ℕ∞) < localLength f z) :
    LineChain f l d := by
  refine ⟨c,ho,hm,hg,centre_nonempty l c 0,heq,
    fun z hz => ⟨places_closed l c ho 0 z hz,hfix z hz⟩,?_,?_⟩
  · obtain ⟨N,hN⟩ := c.places_stable hl hm
    obtain ⟨M,hM⟩ := c.place_lengths l.closed hl hm ho
    let r := (c.places l.carrier N).ncard
    have hr : 0 < r := (Set.ncard_pos (hm N).1).mpr
      (line_places_nonempty (c.prime N) (c.curves N) l)
    have hr' : r ≤ 2 := (hm N).2.1
    refine ⟨r,by omega,?_⟩
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M] with i hi hj
    refine ⟨by obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi; exact (hN N le_rfl k).1,
      fun k => ⟨(hN i hi k).2.1,fun z hz => ⟨(hN i hi k).2.2 z hz,hM i hj k z hz⟩⟩⟩
  obtain ⟨s,u,hs,he,hu⟩ := line_pull_power hf hd hp l hl
  exact ⟨s,u,hs,he,hu,c.contact_growth hf (ample K) (by omega) hp l.closed hl hm ho hs he hu hg⟩

theorem line_chain_failure (E : IntermediateField ℚ K) (hE : E.FG)
    [Algebra.IsAlgebraic E K] (hb : ¬ SchemeDML f) :
    ∃ n : ℕ, 0 < n ∧ LineChain (morphismIterate f n) l (d^n) := by
  obtain ⟨n,hn,h⟩ := marked_failure E hE f hf l.closed l.proper hl hb
  have := iterate_dominant f n
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  obtain ⟨_,_⟩ := finite_flat_iterate f n
  obtain ⟨c,ho,hm,hg⟩ := h.normalize l.closed
  have hn' := one_lt_pow₀ hd hn.ne'
  have hp' := polarized_iterate f hp n
  have hf' := iterate_over f _ hf n
  have hl' := line_invariant_iterate l f hl n
  obtain ⟨r,hr,b,hbo,hbm,hbg,heq,hfix⟩ :=
    fixed_excess_iterate hf' hn' hp' l hl' c ho hm hg
  have := iterate_dominant (morphismIterate f n) r
  have := (finite_flat_iterate (morphismIterate f n) r).1
  refine ⟨n*r,Nat.mul_pos hn hr,?_⟩
  rw [← iterate_mul_hom,pow_mul]
  exact line_chain_of_centres (iterate_over _ _ hf' r) (one_lt_pow₀ hn' hr.ne')
    (polarized_iterate _ hp' r) l (line_invariant_iterate l _ hl' r) b hbo hbm hbg heq hfix

end DML.ProjectivePlane
