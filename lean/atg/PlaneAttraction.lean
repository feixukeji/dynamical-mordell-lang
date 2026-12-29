import PlanePower
import PlaneDegreeChange
import AttractionDML

/-! An attraction criterion on the projective plane for arbitrary
characteristic-zero fields, including targets defined after base change. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification Extension

variable {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

theorem rate_restrict [IsFinite f] [IsDominant f] {F : Type} [Field F] [CharZero F]
    (e : Sp F ⟶ Sp K) (g : space F ⟶ space F) (hg : g ≫ base F = base F)
    (he : g ≫ prod.map e (𝟙 (PSpace (Fin 3))) = prod.map e (𝟙 _) ≫ f)
    (h : AvoidsMaximal (geometricMap g hg) d) :
    AvoidsMaximal (geometricMap f hf) d := by
  have := geometric K
  let j := geomProj (base K)
  let q := geomπ (base K)
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have sq : IsPullback j q (base K) (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have hdim := (Extension.dimension (base K) (geomBase K) j q sq).trans (surface K)
  obtain ⟨_,_⟩ := finite_geometric f hf
  obtain ⟨a,b,p,h'⟩ := geometric_square (base K) (base F) _ e (plane_square e) f hf g hg he
  exact maximal_branch_down q hdim (geomπ (base F)) a b p (geometricMap f hf)
    (Extension.over (base K) f hf _) _ (Extension.over (base F) g hg _) h' h

include hd hp

theorem rate_scheme (h : AvoidsMaximal (geometricMap f hf) d) : SchemeDML f := by
  by_contra bad
  obtain ⟨E,hE,g,hg,hbad,he⟩ := descend_failure f hf bad
  have fg := IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hE)
  obtain ⟨_,_,r,_,hpol⟩ := failure_expands g hg (fun hb => hbad (FieldDML.to_scheme _ _ _ hb))
  let e := Sp.map (algebraMap E K)
  have eq := unique_degree f hp (change_weight g hpol e f he)
  subst r
  have := geometric E
  exact hbad (attraction_scheme_dml (base E) (surface E) g hg (ample E) hd hpol
    (geometric_rank E) (rate_restrict g hg e f hf he h) fg)

theorem rate_field (h : AvoidsMaximal (geometricMap f hf) d) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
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
  apply rate_scheme g hg hd (change_weight f hp e g he)
  exact maximal_branch_up q hdim (geomπ (base F)) a b p (geometricMap f hf)
    (Extension.over (base K) f hf _) (geometricMap g hg) (Extension.over (base F) g hg _)
    h' ((ample K).pull_affine j) hd hp' h

theorem rate_obstruction (bad : ¬ FieldDML (base K) f hf) :
    let G := geometricMap f hf
    ∀ x ∈ primes G, Function.Injective (fun k : ℕ => (⇑G)^[k] x) →
      (closure {x} ∩ maximalCycles G d).Nonempty := by
  intro G x hx hi
  by_contra h
  exact bad (rate_field f hf hd hp ⟨x,hx,hi,Set.disjoint_left.mpr
    (fun y h₁ h₂ => h ⟨y,h₁,h₂⟩)⟩)

theorem no_maximal_cycles (h : maximalCycles (geometricMap f hf) d = ∅) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨x,hx,hi⟩ := field_wandering f hf bad
  obtain ⟨z,_,hz⟩ := rate_obstruction f hf hd hp bad x hx hi
  exact Set.notMem_empty z (h ▸ hz)

theorem closed_rate [IsAlgClosed K] (h : AvoidsMaximal f d) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  have := integral K
  have sq : IsPullback (geomProj (base K)) (geomπ (base K)) (base K) (geomBase K) :=
    .of_hasPullback ..
  apply bad
  apply rate_field f hf hd hp
  exact maximal_branch_up (base K) (surface K) _ _ _ sq f hf (geometricMap f hf)
    (Extension.over _ _ _ _) (Extension.square (base K) f hf _).w.symm (ample K) hd hp h

end DML.ProjectivePlane
