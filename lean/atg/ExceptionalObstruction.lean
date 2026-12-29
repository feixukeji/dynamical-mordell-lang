import FiniteExceptional
import RankOneDML

/-! The obstruction for the actual arithmetic candidate. Every wandering
critical curve meets the same finite totally invariant set. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (hr : Module.finrank ℝ (NOne (geom π)) = 1)
    (fg : (⊤ : IntermediateField ℚ K).FG)

include dim hf ha hp hd hr fg in
theorem exceptional_obstruction
    (bad : ¬ SchemeDML (Extension.baseMap π f hf (geomBase K))) :
    let g := Extension.baseMap π f hf (geomBase K)
    (exceptionalPoints g).Nonempty ∧ (exceptionalPoints g).Finite ∧
      (⇑g) ⁻¹' exceptionalPoints g = exceptionalPoints g ∧
      ∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
        (closure {x} ∩ exceptionalPoints g).Nonempty := by
  obtain ⟨⟨x,hx,hi⟩,hall⟩ := rank_one_obstruction π dim f hf ha hd hp hr fg bad
  obtain ⟨z,_,hz⟩ := hall x hx hi
  let g := Extension.baseMap π f hf (geomBase K)
  let q := geomπ π
  let j := geomProj π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have := IsProjective.isProper q
  have hdim := (Extension.dimension π (geomBase K) j q sq).trans dim
  have hg : g ≫ q = q := Extension.over π f hf _
  have hp' := pull_polarization j (Extension.square π f hf (geomBase K)).w.symm hp
  have : IsFinite g := finite_of_wandering q hdim g hg (ha.pull_affine j) hd hp' hi
  have : IsDominant g := by
    have e : g (genericPoint (geom π)) = genericPoint (geom π) :=
      full_height (rank_two q hdim) ((height_image q g _).trans (generic_height hdim))
    exact ⟨fun y => (genericPoint_specializes y).mem_closed isClosed_closure
      (subset_closure ⟨_,e⟩)⟩
  exact ⟨⟨z,hz⟩,exceptional_finite q hdim g hg (ha.pull_affine j) hd hp',
    exceptional_invariant g,hall⟩

include dim hf ha hp hd hr fg in
theorem rank_one_no_finite_set
    (hn : ∀ S : Set (geom π), S.Finite → (∀ z ∈ S, IsClosed {z}) →
      (⇑(Extension.baseMap π f hf (geomBase K))) ⁻¹' S = S → S = ∅) :
    SchemeDML f ∧ ∀ (F : Type) [Field F] [Algebra K F] [Algebra.IsAlgebraic K F],
      SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) := by
  have h : SchemeDML (Extension.baseMap π f hf (geomBase K)) := by
    by_contra bad
    obtain ⟨hne,hfin,he,_⟩ := exceptional_obstruction π dim f hf ha hd hp hr fg bad
    exact hne.ne_empty (hn _ hfin (fun _ h => h.1) he)
  exact ⟨Extension.scheme_down π f hf _ h,fun _ _ _ _ => Extension.from_closure π f hf h⟩

theorem ArithmeticCandidate.exceptional_cycle (t : ArithmeticCandidate)
    [IsProjective t.r.c.π] [Smooth t.r.c.π] {H : t.r.c.X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 1 < d) (hp : (t.r.c.f.lineMap H).Isomorphic (H^d))
    (hr : Module.finrank ℝ (NOne (geom t.r.c.π)) = 1) :
    ∃ x ∈ primes t.geometricMap,
      Function.Injective (fun n : ℕ => (⇑t.geometricMap)^[n] x) ∧
      ∃ z ∈ closure {x}, IsClosed {z} ∧ ∃ a : ℕ, 0 < a ∧
        (⇑t.geometricMap)^[a] z = z ∧ ∀ y, (⇑t.geometricMap)^[a] y = z → y = z := by
  have := t.geometric
  have bad : ¬ SchemeDML t.geometricMap := fun h => t.layer_bad
    (Extension.scheme_down t.r.c.π t.r.c.f t.r.c.over (geomBase t.K) h
      _ _ (t.r.c.chain.layer 0).minimal.closed)
  obtain ⟨⟨x,hx,hi⟩,hall⟩ := rank_one_obstruction t.r.c.π t.r.c.dim t.r.c.f
    t.r.c.over ha hd hp hr t.fg bad
  obtain ⟨z,hz,he⟩ := hall x hx hi
  exact ⟨x,hx,hi,z,hz,he⟩

end DML
