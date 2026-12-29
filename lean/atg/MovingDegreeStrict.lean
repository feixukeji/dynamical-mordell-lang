import MovingMultiplicityStrict
import FullPlaceBound

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension OAI.NumberTheory.Vojta.Geometry.Numerical
open scoped ENat

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
theorem MovingFrames.degree_strict_at {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (w : OriginalMarked f l d) (B : MovingFrames w hl)
    (i : ℕ) (hdeg : 1 < w.c.deg (hyperplane K) i)
    (z : w.c.E i) (hz : z ∈ w.c.places l.carrier i)
    (hzero : BranchValue (w.c.ν i) w.s (B.t (w.label hf hd hp hl i z hz)) d z 0) :
    (w.c.deg (hyperplane K) i).toNat <
      d * ∑ z ∈ (w.low i).1.toFinset, (localLength (w.c.ν i) z).toNat := by
  classical
  have hdg : w.c.deg (hyperplane K) i = (zeros ((w.c.ν i).rawMap w.s) : ℤ) :=
    degree_eq_zeros (w.c.base i) (dim_curve (w.c.curves i).smooth)
      (w.regular.pull (w.c.ν i)) (w.c.section_nonzero w.equation w.off i)
  have hsupp : Function.support (fun v => contactOrder (w.c.ν i) v w.s) ⊆
      ((w.low i).1.toFinset : Set (w.c.E i)) := by
    intro v hv
    apply (w.low i).1.mem_toFinset.mpr
    by_contra hn
    have hu := ((w.c.ν i).isUnit_rawMap w.s v).mpr
      (not_not.mp (mt (w.equation _).mp hn))
    change contactOrder (w.c.ν i) v w.s ≠ 0 at hv
    exact hv (by rw [contactOrder, (vanishing_eq_zero v).mpr hu]; rfl)
  rw [hdg, Int.toNat_natCast, Finset.mul_sum]
  change (∑ᶠ v, contactOrder (w.c.ν i) v w.s) < _
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  apply Finset.sum_lt_sum
  · intro v hv
    simpa using B.weighted_contact hf hd (by decide : 0 < 1) (by omega : 1 ≤ d) hp
      l hl w (fun p => by
        change fibreIdeal (morphismIterate f 1) p.val ≤ _
        rw [show morphismIterate f 1 = f by simp [morphismIterate]]
        rw [pow_one]
        exact map_maximalIdeal_le _) i v ((w.low i).1.mem_toFinset.mp hv)
  · exact ⟨z, (w.low i).1.mem_toFinset.mpr hz, MovingFrames.strict_value hf hd hp l hl w B i z hz hdeg hzero⟩

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
theorem MovingFrames.adjacent_degree_strict {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (w : OriginalMarked f l d) (B : MovingFrames w hl) :
    ∃ᶠ i in atTop,
      1 < w.c.deg (hyperplane K) i ∧ 1 < w.c.deg (hyperplane K) (i+1) ∧
      ((w.c.deg (hyperplane K) i).toNat <
        d * ∑ z ∈ (w.low i).1.toFinset, (localLength (w.c.ν i) z).toNat ∨
       (w.c.deg (hyperplane K) (i+1)).toNat <
        d * ∑ z ∈ (w.low (i+1)).1.toFinset, (localLength (w.c.ν (i+1)) z).toNat) := by
  classical
  apply ((B.frequent_zero hf hd hp).and_eventually
    ((w.grows.eventually (eventually_gt_atTop (1:ℤ))).and
      ((tendsto_add_atTop_nat 1).eventually
        (w.grows.eventually (eventually_gt_atTop (1:ℤ)))))).mono
  rintro i ⟨hzero,hi,hi'⟩
  refine ⟨hi,hi',?_⟩
  have strict (j : ℕ) (hj : 1 < w.c.deg (hyperplane K) j)
      (x : K × BoundaryLabel f l) (hx : x ∈ B.states hf hd hp j)
      (hx0 : x ∈ residueZero f l) :
      (w.c.deg (hyperplane K) j).toNat <
        d * ∑ z ∈ (w.low j).1.toFinset, (localLength (w.c.ν j) z).toNat := by
    obtain ⟨z,hz,he,hv⟩ := hx
    change x.1 = 0 at hx0
    rw [hx0, he] at hv
    exact B.degree_strict_at hf hd hp l hl w j hj z hz hv
  obtain ⟨x,hx⟩ := B.states_nonempty hf hd hp (i+1)
  rcases hzero x hx with h | h
  · exact Or.inr (strict (i+1) hi' x hx h)
  · left
    apply strict i hi (movingState B x) _ h
    rw [← B.states_image hf hd hp i]
    exact ⟨x,hx,rfl⟩

theorem MovingFrames.degree_strict_frequently {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (w : OriginalMarked f l d) (B : MovingFrames w hl) :
    ∃ᶠ i in atTop, (w.c.deg (hyperplane K) i).toNat <
      d * ∑ z ∈ (w.low i).1.toFinset, (localLength (w.c.ν i) z).toNat := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨i,hi,_,_,h | h⟩ := frequently_atTop.mp
    (B.adjacent_degree_strict hf hd hp l hl w) N
  · exact ⟨i,hi,h⟩
  · exact ⟨i+1,by omega,h⟩

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem OriginalMarked.nonfull_large {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (w : OriginalMarked f l d)
    (hsingle : ∀ᶠ i in atTop, ∃ z, w.c.places l.carrier (i+1) = {z}) :
    ∃ᶠ i in atTop, ∃ z ∈ w.c.places l.carrier (i+1),
      d < coverDegree (w.c.step i) ∧ ¬ localIdeal f (w.c.ν (i+1) z) 1 ≤
        maximalIdeal ((space K).Os (w.c.ν (i+1) z))^d := by
  obtain ⟨N,hN⟩ := w.c.place_lengths l.closed hl w.low w.off
  apply ((w.c.step_large hf (ample K) (by omega : 0 < d) hp w.grows).and_eventually
    (hsingle.and (((tendsto_add_atTop_nat 1).eventually
      (w.grows.eventually (eventually_gt_atTop (1:ℤ)))).and (eventually_ge_atTop N)))).mono
  rintro i ⟨hi,⟨z,hz⟩,hdeg,hN'⟩
  have hz' : z ∈ w.c.places l.carrier (i+1) := by rw [hz]; rfl
  refine ⟨z,hz',hi,?_⟩
  intro hfull
  have hlen : localLength (w.c.step i) z = (coverDegree (w.c.step i):ℕ∞) := by
    simpa only [NormalizedChain.down, Nat.add_zero, Category.comp_id] using hN i hN' 1 z hz'
  exact hi.not_ge (MovingFrames.full_single_place hf hd hp l hl w i z hz' hz hdeg hlen hfull)

end DML.ProjectivePlane
