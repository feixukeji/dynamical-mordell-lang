import MovingResidueCycle

/-! Choose the zero of the periodic residue orbit at an actual
centre of the chain. That centre has a strict defect at every return. -/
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

include hf hd hp in
theorem MovingFrames.strict_periodic :
    ∃ p : BoundaryLabel f l, StrictReturns f p.val d ∧
      ∃ r : ℕ, 0 < r ∧ (movingState B)^[r] (0,p) = (0,p) := by
  obtain ⟨r,hr,hper,_,_⟩ := B.periodic_states hf hd hp
  obtain ⟨i,hi⟩ := (B.frequent_zero hf hd hp).exists
  obtain ⟨x,hx⟩ := B.states_nonempty hf hd hp (i+1)
  have aux (j : ℕ) (y : K × BoundaryLabel f l)
      (hy : y ∈ B.states hf hd hp j) (hzero : y ∈ residueZero f l) :
      ∃ p : BoundaryLabel f l, StrictReturns f p.val d ∧
        ∃ r : ℕ, 0 < r ∧ (movingState B)^[r] (0,p) = (0,p) := by
    have hp' := (hper j).2 y hy
    obtain ⟨z,hz,he,_⟩ := hy
    have h := (w.exceptional hf hd hp l hl j z hz).2
    have hlabel : y.2.val = w.c.ν j z := congrArg Subtype.val he
    have h0 : y = (0,y.2) := Prod.ext hzero rfl
    exact ⟨y.2,hlabel.symm ▸ h,r,hr,by rwa [← h0]⟩
  rcases hi x hx with h|h
  · exact aux _ x hx h
  exact aux i (movingState B x) ((B.states_image hf hd hp i).le (mem_image_of_mem _ hx)) h

end DML.ProjectivePlane
