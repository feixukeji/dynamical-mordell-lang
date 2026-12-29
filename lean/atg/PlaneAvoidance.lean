import PlaneField
import PrimeDescent

/-! Descend one geometric critical prime together with a bad orbit on
the plane. The transverse multiplicity estimate requires just this prime,
not avoidance by every component. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification Extension

variable {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)

omit [CharZero K] in
theorem finite_geometric [IsFinite f] [IsDominant f] :
    IsFinite (geometricMap f hf) ∧ IsDominant (geometricMap f hf) := by
  have sq := Extension.square (base K) f hf (geomBase K)
  have : AlgebraicGeometry.Surjective (geometricMap f hf) :=
    MorphismProperty.of_isPullback sq (inferInstance : AlgebraicGeometry.Surjective f)
  exact ⟨MorphismProperty.of_isPullback sq (inferInstance : IsFinite f),
    ⟨(geometricMap f hf).surjective.denseRange⟩⟩

theorem avoiding_restrict [IsFinite f] [IsDominant f] {F : Type} [Field F]
    (e : Sp F ⟶ Sp K) (g : space F ⟶ space F) (hg : g ≫ base F = base F)
    (he : g ≫ prod.map e (𝟙 (PSpace (Fin 3))) = prod.map e (𝟙 _) ≫ f)
    (h : AvoidingPrime (geometricMap g hg)) : AvoidingPrime (geometricMap f hf) := by
  have := geometric K
  let j := geomProj (base K)
  let q := geomπ (base K)
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have sq : IsPullback j q (base K) (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have hd := (Extension.dimension (base K) (geomBase K) j q sq).trans (surface K)
  obtain ⟨_,_⟩ := finite_geometric f hf
  obtain ⟨a,b,p,h'⟩ := geometric_square (base K) (base F) _ e (plane_square e) f hf g hg he
  exact avoiding_down q (geomπ (base F)) a b p (geometricMap f hf)
    (Extension.over (base K) f hf _) _ (Extension.over (base F) g hg _) h' hd h

theorem scheme_avoidance (h : AvoidingPrime (geometricMap f hf)) : SchemeDML f := by
  by_contra bad
  obtain ⟨E,hE,g,hg,hbad,he⟩ := descend_failure f hf bad
  have fg := IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hE)
  obtain ⟨_,_,d,hd,hp⟩ := failure_expands g hg (fun hb => hbad (FieldDML.to_scheme _ _ _ hb))
  let e := Sp.map (algebraMap E K)
  obtain ⟨x,hx,hi,hdis⟩ := avoiding_restrict g hg e f hf he h
  have := geometric E
  exact hbad (avoidance_scheme_dml (base E) (surface E) g hg (ample E) hd hp
    (geometric_rank E) hx hi hdis fg)

theorem uniform_avoidance (fg : (⊤ : IntermediateField ℚ K).FG)
    (h : AvoidingPrime (geometricMap f hf))
    [IsDominant f] {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    (Z : Set (pullback (base K) (Sp.map (algebraMap K F)) : Scheme.{0})) (hz : IsClosed Z) :
    let e := Sp.map (algebraMap K F)
    let g := Extension.baseMap (base K) f hf e
    ∃ a p : ℕ, 0 < p ∧ ∀ u : sectionsOf (pullback.snd (base K) e), ∀ z : Sp F, ∀ n ≥ a,
      (⇑g)^[n+p] (u.val z) ∈ Z ↔ (⇑g)^[n] (u.val z) ∈ Z := by
  have := integral K
  have := geometric K
  have := projective_finite (base K) (surface K).le f hf
  obtain ⟨x,hx,hi,hdis⟩ := h
  obtain ⟨d,hpos,hp⟩ := positive_degree f hf
  have hd : 1 < d := by
    by_contra! hn
    have he := hp (hyperplane K)
    rw [show d = 1 by omega,pow_one] at he
    have := Picard.unit_weight_iso (base K) (surface K) f hf (ample K) he
    have : IsIso (geometricMap f hf) := (Extension.square (base K) f hf _).isIso_snd_of_isIso
    exact hx.2 ((geometricMap f hf).etaleAt x)
  exact avoidance_uniform (base K) (surface K) f hf (ample K) hd (hp _)
    (geometric_rank K) hx hi hdis fg Z hz

end DML.ProjectivePlane
