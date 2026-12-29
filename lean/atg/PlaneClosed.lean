import PlaneWitness
import FixedExceptions

/-! For a plane over an algebraically closed field, the exceptional set
and the critical curves can be taken directly on that plane. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)

theorem closed_avoidance (h : AvoidingPrime f) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,d,hd,hp⟩ := failure_expands f hf bad
  have := integral K
  have sq : IsPullback (geomProj (base K)) (geomπ (base K)) (base K) (geomBase K) :=
    .of_hasPullback ..
  apply bad
  apply field_avoidance f hf
  exact avoiding_up (base K) (surface K) _ _ _ sq f hf (geometricMap f hf)
    (Extension.over _ _ _ _) (Extension.square (base K) f hf _).w.symm (ample K) hd hp h

theorem closed_obstruction (bad : ¬ FieldDML (base K) f hf) :
    (exceptionalPoints f).Nonempty ∧ (exceptionalPoints f).Finite ∧
      (⇑f) ⁻¹' exceptionalPoints f = exceptionalPoints f ∧
      (∃ x ∈ primes f, Function.Injective (fun n : ℕ => (⇑f)^[n] x)) ∧
      ∀ x ∈ primes f, Function.Injective (fun n : ℕ => (⇑f)^[n] x) →
        (closure {x} ∩ exceptionalPoints f).Nonempty := by
  have := integral K
  have := IsProjective.isProper (base K)
  have := IsProjective.isQuasiProjective (base K)
  obtain ⟨_,_,d,hd,hp⟩ := failure_expands f hf bad
  obtain ⟨x,hx,hfull⟩ := dense_prime (base K) (surface K) f hf bad
  have hi := wandering (base K) (surface K) f x hx.1 hfull
  have hall (w : space K) (hw : w ∈ primes f)
      (hi' : Function.Injective (fun n : ℕ => (⇑f)^[n] w)) :
      (closure {w} ∩ exceptionalPoints f).Nonempty := by
    by_contra h
    exact bad (closed_avoidance f hf ⟨w,hw,hi',Set.disjoint_left.mpr
      (fun y h₁ h₂ => h ⟨y,h₁,h₂⟩)⟩)
  obtain ⟨z,_,hz⟩ := hall x hx hi
  exact ⟨⟨z,hz⟩,exceptional_finite (base K) (surface K) f hf (ample K) hd hp,
    exceptional_invariant f,⟨x,hx,hi⟩,hall⟩

theorem closed_no_finite_set
    (hn : ∀ S : Set (space K), S.Finite → (∀ z ∈ S, IsClosed {z}) →
      (⇑f) ⁻¹' S = S → S = ∅) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨hne,hfin,he,_⟩ := closed_obstruction f hf bad
  exact hne.ne_empty (hn _ hfin (fun _ hz => hz.1) he)

theorem clean_critical {x : space K} (hx : x ∈ primes f)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x))
    (he : ∀ z ∈ closure {x}, IsClosed {z} → ∀ n : ℕ, 0 < n → (⇑f)^[n] z = z →
      ∃ w, (⇑f)^[n] w = z ∧ w ≠ z) : FieldDML (base K) f hf := by
  apply closed_avoidance f hf
  refine ⟨x,hx,hi,Set.disjoint_left.mpr ?_⟩
  rintro z hz ⟨hc,n,hn,ht,hu⟩
  obtain ⟨w,hw,hne⟩ := he z hz hc n hn ht
  exact hne (hu w hw)

end DML.ProjectivePlane
