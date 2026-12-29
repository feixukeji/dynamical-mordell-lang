module

public import InvariantDirections
public import PencilSingleton
public import FiniteExceptional

/-! Every inverse direction over a point away from the vertex lifts to
an inverse point. Thus an extra exceptional point produces a finite
totally invariant union of lines, without first passing to an iterate. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

variable {p : space K} {hc : IsClosed {p}} {f : space K ⟶ space K} {d : ℕ}
    (B : PencilBase f hc d)
    (h : Pencil f p d)

include h

theorem lift_inverse_direction [IsFinite f] {z : (punctured hc).toScheme}
    {y : source K} (hy : IsClosed {y}) (he : B.b y = B.map z) :
    ∃ w : (punctured hc).toScheme, B.map w = y ∧ B.F w = z := by
  let j := (punctured hc).ι
  obtain ⟨l,hl,hyl⟩ := projection_fibre B.toProjection y hy
  obtain ⟨m,hm,him,_⟩ := h l hl
  obtain ⟨y',_,hym⟩ := line_is_projection_fibre B.toProjection m hm
  obtain ⟨σ,hσ,_⟩ := B.toProjection.transversal
  have hy' : B.map (σ y) = y := congrArg (fun a : source K ⟶ source K => a y) hσ
  have hv : j (σ y) ∈ l.carrier := hyl.le hy'
  have e (t) : j (B.F t) = f (j t) :=
    congrArg (fun a : (punctured hc).toScheme ⟶ space K => a t) B.restrict
  have hm' : j (B.F (σ y)) ∈ m.carrier := by
    rw [e]
    exact him.le (mem_image_of_mem f hv)
  have eq : B.map (B.F (σ y)) = y' := hym.ge hm'
  rw [← Scheme.Hom.comp_apply,B.commute,Scheme.Hom.comp_apply,hy',he] at eq
  obtain ⟨x,hx,hex⟩ := him.ge (show j z ∈ m.carrier from hym.le eq)
  have hn : x ≠ p := fun hx' => off_vertex hc z
    (hex.symm.trans (hx' ▸ pencil_fixes_vertex f p hc h))
  let w : (punctured hc).toScheme := ⟨x,hn⟩
  exact ⟨w,hyl.ge hx,j.isEmbedding.injective ((e w).trans hex)⟩

def NoInvariantLines (f : space K ⟶ space K) : Prop :=
  ∀ I : Set (Line K), I.Finite → I.Nonempty →
    (⇑f) ⁻¹' (⋃ l ∈ I, l.carrier) ≠ ⋃ l ∈ I, l.carrier

include B in
theorem pencil_exceptional [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hn : NoInvariantLines f) : exceptionalPoints f = {p} := by
  have := integral K
  have hs := pencil_singleton hc h
  have hfp : f p = p := hs.ge (mem_singleton _)
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨hc,1,Nat.one_pos,hfp,fun _ hz => hs.le hz⟩)
  intro x hx
  by_contra hne
  let j := (punctured hc).ι
  let S := (⇑j) ⁻¹' exceptionalPoints f
  have hs' : S.Finite := (exceptional_finite (base K) (surface K) f hf
    (ample K) hd hp).preimage j.isEmbedding.injective.injOn
  have hcl (t) (ht : t ∈ S) : IsClosed {t} := by
    have he := (show j t ∈ exceptionalPoints f from ht).1.preimage j.continuous
    have e : (⇑j) ⁻¹' {j t} = {t} := by
      ext z
      exact j.isEmbedding.injective.eq_iff
    rwa [e] at he
  have hv : (⇑B.b) ⁻¹' (B.map '' S) = B.map '' S := by
    ext y
    constructor
    · rintro ⟨z,hz,he⟩
      have hy := IntegralFibers.reflects_closed B.b y
        (by rw [← he]; exact projection_closed B.toProjection (hcl z hz))
      obtain ⟨w,hw,hw'⟩ := lift_inverse_direction B h hy he.symm
      refine ⟨w,exceptional_back f ?_,hw⟩
      have he' : f (j w) = j z := by rw [← Scheme.Hom.comp_apply,← B.restrict,Scheme.Hom.comp_apply,hw']
      rw [he']
      exact hz
    · rintro ⟨z,hz,rfl⟩
      refine ⟨B.F z,?_,congrArg (fun a : (punctured hc).toScheme ⟶ source K => a z) B.commute⟩
      change j (B.F z) ∈ exceptionalPoints f
      rw [← Scheme.Hom.comp_apply,B.restrict,Scheme.Hom.comp_apply]
      exact exceptional_stable f (show j z ∈ exceptionalPoints f from hz) 1
  have hne' : (B.map '' S).Nonempty := (show S.Nonempty from ⟨⟨x,hne⟩,hx⟩).image _
  obtain ⟨I,hi,hneI,_,heI⟩ := invariant_directions B hs (hs'.image _) hne'
    (by rintro _ ⟨z,hz,rfl⟩; exact projection_closed B.toProjection (hcl z hz)) hv
  exact hn I hi hneI heI

end DML.ProjectivePlane
