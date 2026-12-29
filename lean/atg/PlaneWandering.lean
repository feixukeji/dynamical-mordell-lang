import PlaneAvoidance

/-! A failure over an arbitrary field extension forces a wandering
critical prime already on the original geometric plane. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification Extension

variable {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K)

theorem geometric_wandering (bad : ¬ SchemeDML f) :
    ∃ x ∈ primes (geometricMap f hf),
      Function.Injective (fun n : ℕ => (⇑(geometricMap f hf))^[n] x) := by
  have := geometric K
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ (base K))
  have sq : IsPullback (geomProj (base K)) (geomπ (base K)) (base K) (geomBase K) :=
    .of_hasPullback ..
  have : IsProjective (geomπ (base K)) := IsProjective.of_isPullback sq inferInstance
  have dim := (Extension.dimension (base K) _ _ _ sq).trans (surface K)
  have hbad : ¬ FieldDML (geomπ (base K)) (geometricMap f hf)
      (Extension.over (base K) f hf (geomBase K)) := fun h =>
    bad (scheme_down (base K) f hf _ (FieldDML.to_scheme _ _ _ h))
  have := IsProjective.isQuasiProjective (geomπ (base K))
  obtain ⟨x,hx,hd⟩ := dense_prime _ dim _ _ hbad
  obtain ⟨_,_,_⟩ := failure_expands f hf (fun h => bad (FieldDML.to_scheme _ _ _ h))
  have := (finite_geometric f hf).1
  have := IsProjective.isProper (geomπ (base K))
  exact ⟨x,hx,wandering (geomπ (base K)) dim (geometricMap f hf) x hx.1 hd⟩

theorem field_wandering (bad : ¬ FieldDML (base K) f hf) :
    ∃ x ∈ primes (geometricMap f hf),
      Function.Injective (fun n : ℕ => (⇑(geometricMap f hf))^[n] x) := by
  have := geometric K
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ (base K))
  have sq : IsPullback (geomProj (base K)) (geomπ (base K)) (base K) (geomBase K) :=
    .of_hasPullback ..
  have : IsProjective (geomπ (base K)) := IsProjective.of_isPullback sq inferInstance
  have dim := (Extension.dimension (base K) _ _ _ sq).trans (surface K)
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨_,_⟩ := finite_geometric f hf
  by_contra h
  apply bad
  apply FieldDML.of_extension
  intro F _ e
  have : CharZero F := charZero_of_injective_ringHom (Sp.pre e).injective
  obtain ⟨g,hg,he,hdown⟩ := plane_change_map e f hf
  apply hdown
  by_contra hb
  obtain ⟨z,hz,hi⟩ := geometric_wandering g hg hb
  obtain ⟨a,b,p,ha⟩ := geometric_square (base K) (base F) _ e (plane_square e) f hf g hg he
  have hov := Extension.over (base K) f hf (geomBase K)
  have hgo := Extension.over (base F) g hg (geomBase F)
  have hx := prime_projects _ _ a b p dim _ hov _ hgo ha hz
  exact h ⟨_,hx,images_distinct _ _ a b p _ hov _ hgo ha hz.1 hx.1 hi⟩

end DML.ProjectivePlane
