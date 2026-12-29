import MovingResidueBound
import TwoLabelArithmetic
import BoundaryPeriodWord

/-! Label each residue by its actual centre. -/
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
    {l : Line K} {hl : (⇑f) ⁻¹' l.carrier = l.carrier}
open DML.Extension OAI.NumberTheory.Transcendence.MixedTate
variable {w : OriginalMarked f l d} (B : MovingFrames w hl)

def residueZero (f : space K ⟶ space K) (l : Line K) : Set (K × BoundaryLabel f l) := {x | x.1 = 0}

include hf hd hp in
theorem MovingFrames.zero_finite : ((residueZero f l) : Set (K × BoundaryLabel f l)).Finite := by
  have := boundaryLabel_finite (l := l) hf hd hp
  exact ((Set.finite_singleton (0:K)).prod (Set.toFinite (Set.univ : Set (BoundaryLabel f l)))).subset
    (fun x hx => ⟨hx,mem_univ _⟩)

include hf hd hp in
theorem MovingFrames.zero_preimage_finite : (movingState B ⁻¹' (residueZero f l)).Finite := by
  have := boundaryLabel_finite (l := l) hf hd hp
  let root (p : BoundaryLabel f l) := -(B.σ p (B.b p)) / B.σ p (B.a p)
  apply (Set.finite_range (fun p => (root p,p))).subset
  rintro ⟨x,p⟩ h
  refine ⟨p,Prod.ext ?_ rfl⟩
  have := B.localHom p
  have he : (B.σ p (B.a p)*x + B.σ p (B.b p))^d / B.σ p (w.u.val p.val) = 0 := h
  have hn := (div_eq_zero_iff.mp he).resolve_right ((w.u.isUnit.apply _).map (B.σ p)).ne_zero
  have eq := eq_zero_of_pow_eq_zero hn
  exact ((div_eq_iff ((B.unitA p).map (B.σ p)).ne_zero).mpr
    (by rw [mul_comm]; exact (eq_neg_of_add_eq_zero_left eq).symm))

include hf hd hp in
def MovingFrames.states (i : ℕ) : Set (K × BoundaryLabel f l) :=
  {x | ∃ (z : w.c.E i) (hz : z ∈ w.c.places l.carrier i),
    x.2 = w.label hf hd hp hl i z hz ∧ BranchValue (w.c.ν i) w.s (B.t x.2) d z x.1}

include hf hd hp hl in
theorem MovingFrames.has_value (i : ℕ) (z : w.c.E i) (hz : z ∈ w.c.places l.carrier i) :
    ∃ x : K, BranchValue (w.c.ν i) w.s (B.t (w.label hf hd hp hl i z hz)) d z x := by
  obtain ⟨r,hr⟩ := B.divides hf hd hp i z hz
  obtain ⟨σ,hσ,hcoef⟩ := exists_stalk_coefficient_retraction (w.c.base i) z
    (w.c.place_isClosed w.off l.closed i z hz)
  exact ⟨σ r,r,σ,hσ,hcoef,hr,rfl⟩

include hf hd hp hl in
theorem MovingFrames.states_nonempty (i : ℕ) : (B.states hf hd hp i).Nonempty := by
  obtain ⟨z,hz⟩ := line_places_nonempty (w.c.prime i) (w.c.curves i) l
  obtain ⟨x,hx⟩ := B.has_value hf hd hp i z hz
  exact ⟨(x,w.label hf hd hp hl i z hz),z,hz,rfl,hx⟩

include hf hd hp hl in
theorem MovingFrames.value_step (i : ℕ) (z : w.c.E (i+1))
    (hz : z ∈ w.c.places l.carrier (i+1)) {x y : K}
    (hx : BranchValue (w.c.ν (i+1)) w.s (B.t (w.label hf hd hp hl (i+1) z hz)) d z x)
    (hy : BranchValue (w.c.ν i) w.s (B.t (w.label hf hd hp hl i (w.c.step i z)
      ((w.c.step_places hl i).ge hz))) d (w.c.step i z) y) :
    y = movingResidue B (w.label hf hd hp hl (i+1) z hz) x := by
  let p := w.label hf hd hp hl (i+1) z hz
  have := B.localHom p
  rw [w.label_step hf hd hp hl i z hz] at hy
  have := (w.c.curves (i+1)).smooth.smooth
  have := (w.c.base (i+1)).isDomain_os z
  have hn := (reg_ne_zero_iff (w.regular.pull (w.c.ν (i+1))) z).mp
    (w.c.section_nonzero w.equation w.off (i+1))
  exact moving_branch_value_step hf (w.c.ν (i+1)) (w.c.ν i) (w.c.step i) (w.c.comm i) z
    (w.c.place_isClosed w.off l.closed _ _ ((w.c.step_places hl i).ge hz)) p.property.2.1 rfl
    w.power hn (B.pullT p) (B.σ p) (B.coeff p) hx hy

include hf hd hp hl in
theorem MovingFrames.states_image (i : ℕ) :
    movingState B '' B.states hf hd hp (i+1) = B.states hf hd hp i := by
  ext v
  constructor
  · rintro ⟨x,⟨z,hz,hlabel,hvalue⟩,rfl⟩
    have hz' := (w.c.step_places hl i).ge hz
    obtain ⟨y,hy⟩ := B.has_value hf hd hp i (w.c.step i z) hz'
    have h := B.value_step hf hd hp i z hz (hlabel ▸ hvalue) hy
    refine ⟨w.c.step i z,hz',?_,?_⟩
    · change labelStep hl x.2 = _
      rw [hlabel, w.label_step hf hd hp hl i z hz]
    change BranchValue (w.c.ν i) w.s (B.t (labelStep hl x.2)) d (w.c.step i z)
      (movingResidue B x.2 x.1)
    rw [hlabel,← h,← w.label_step hf hd hp hl i z hz]
    exact hy
  rintro ⟨z,hz,hlabel,hvalue⟩
  obtain ⟨b,hb,rfl⟩ := (w.c.places_image hl i).ge hz
  obtain ⟨x,hx⟩ := B.has_value hf hd hp (i+1) b hb
  have hh := B.value_step hf hd hp i b hb hx (hlabel ▸ hvalue)
  refine ⟨(x,w.label hf hd hp hl (i+1) b hb),⟨b,hb,rfl,hx⟩,Prod.ext hh.symm ?_⟩
  exact (w.label_step hf hd hp hl i b hb).symm.trans hlabel.symm

end DML.ProjectivePlane
