import OriginalMarkedChain
import MovingParameterUnit

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

def BoundaryLabel {K : Type} [Field K] (f : space K ⟶ space K) (l : Line K) :=
  {p : space K // p ∈ l.carrier ∧ p ∈ exceptionalPoints f}

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {l : Line K}

def labelStep (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (p : BoundaryLabel f l) :
    BoundaryLabel f l :=
  ⟨f p.val, hl.ge p.property.1, by simpa using exceptional_stable f p.property.2 1⟩

theorem labelStep_square (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (p : BoundaryLabel f l) :
    labelStep hl (labelStep hl p) = p := by
  apply Subtype.ext
  exact line_exceptional_square hf hd hp l hl p.property.1 p.property.2

theorem boundaryLabel_finite (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d)) :
    Finite (BoundaryLabel f l) := by
  have := integral K
  have := (rank_two (base K) (surface K)).smooth
  have he := exceptional_finite (base K) (surface K) f hf (ample K) hd hp
  let _ : Finite ↥(exceptionalPoints f) := he.to_subtype
  exact Finite.of_injective (fun p : BoundaryLabel f l =>
    (⟨p.val,p.property.2⟩ : ↥(exceptionalPoints f))) (fun _ _ h => Subtype.ext (congrArg (fun x : ↥(exceptionalPoints f) => x.val) h))

def OriginalMarked.label {d : ℕ} (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (w : OriginalMarked f l d)
    (i : ℕ) (z : w.c.E i) (hz : z ∈ w.c.places l.carrier i) : BoundaryLabel f l :=
  ⟨w.c.ν i z, hz, (w.exceptional hf hd hp l hl i z hz).1⟩

theorem OriginalMarked.label_step {d : ℕ} (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (w : OriginalMarked f l d)
    (i : ℕ) (z : w.c.E (i+1)) (hz : z ∈ w.c.places l.carrier (i+1)) :
    w.label hf hd hp hl i (w.c.step i z) (by
      rw [← w.c.step_places hl i] at hz
      exact hz) = labelStep hl (w.label hf hd hp hl (i+1) z hz) := by
  apply Subtype.ext
  change w.c.ν i (w.c.step i z) = f (w.c.ν (i+1) z)
  rw [← Scheme.Hom.comp_apply, w.c.comm, Scheme.Hom.comp_apply]

end DML.ProjectivePlane
