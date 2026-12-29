import PlaneWandering
import PrimeAscent

/-! Plane DML over all extension fields if a single wandering critical
prime misses the totally invariant finite point set. Consequently every
wandering critical prime must meet that set in any counterexample. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification Extension

variable {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K)

theorem field_avoidance (h : AvoidingPrime (geometricMap f hf)) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,d,hd,hp⟩ := failure_expands f hf bad
  have := geometric K
  let j := geomProj (base K)
  let q := geomπ (base K)
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have sq : IsPullback j q (base K) (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  obtain ⟨_,_⟩ := finite_geometric f hf
  have hdim := (Extension.dimension (base K) (geomBase K) j q sq).trans (surface K)
  have hp' := pull_polarization j (Extension.square (base K) f hf (geomBase K)).w.symm hp
  apply bad
  apply FieldDML.of_extension
  intro F _ e
  have : CharZero F := charZero_of_injective_ringHom (Sp.pre e).injective
  obtain ⟨g,hg,he,hdown⟩ := plane_change_map e f hf
  obtain ⟨a,b,p,h'⟩ := geometric_square (base K) (base F) _ e (plane_square e) f hf g hg he
  apply hdown
  apply scheme_avoidance g hg
  exact avoiding_up q hdim (geomπ (base F)) a b p (geometricMap f hf)
    (Extension.over (base K) f hf _) (geometricMap g hg) (Extension.over (base F) g hg _)
    h' ((ample K).pull_affine j) hd hp' h

theorem necessary_branch (bad : ¬ FieldDML (base K) f hf) :
    let G := geometricMap f hf
    (exceptionalPoints G).Nonempty ∧ (exceptionalPoints G).Finite ∧
      (⇑G) ⁻¹' exceptionalPoints G = exceptionalPoints G ∧
      (∃ x ∈ primes G, Function.Injective (fun n : ℕ => (⇑G)^[n] x)) ∧
      ∀ x ∈ primes G, Function.Injective (fun n : ℕ => (⇑G)^[n] x) →
        (closure {x} ∩ exceptionalPoints G).Nonempty := by
  have := geometric K
  obtain ⟨_,_,d,hd,hp⟩ := failure_expands f hf bad
  obtain ⟨_,_⟩ := finite_geometric f hf
  let j := geomProj (base K)
  let q := geomπ (base K)
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have sq : IsPullback j q (base K) (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have hdim := (Extension.dimension (base K) (geomBase K) j q sq).trans (surface K)
  have hp' := pull_polarization j (Extension.square (base K) f hf (geomBase K)).w.symm hp
  have hfin := exceptional_finite q hdim (geometricMap f hf) (Extension.over _ _ _ _)
    ((ample K).pull_affine j) hd hp'
  obtain ⟨z,hz⟩ := exceptional_cycle f hf bad
  refine ⟨⟨z,hz⟩,hfin,exceptional_invariant _,field_wandering f hf bad,?_⟩
  intro x hx hi
  by_contra h
  exact bad (field_avoidance f hf ⟨x,hx,hi,Set.disjoint_left.mpr
    (fun y h₁ h₂ => h ⟨y,h₁,h₂⟩)⟩)

end DML.ProjectivePlane
