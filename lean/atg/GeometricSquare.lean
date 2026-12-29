module

public import InvariantExtension

/-! Compare the two geometric fibres of a field extension, with the
compatible endomorphism on each fibre. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry

variable {K F : Type} [Field K] [Field F] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (q : Y ⟶ Sp F) (j : Y ⟶ X) (e : Sp F ⟶ Sp K)
    (sq : IsPullback j q π e)
    (f : X ⟶ X) (hf : f ≫ π = π) (g : Y ⟶ Y) (hg : g ≫ q = q)
    (he : g ≫ j = j ≫ f)

include sq hf hg he in
theorem dynamic_square : IsPullback j g f j :=
  IsPullback.of_bot (by rw [hg,hf]; exact sq) he.symm sq

include sq he in
theorem geometric_square :
    ∃ (a : geom q ⟶ geom π) (b : Sp (AlgebraicClosure F) ⟶ Sp (AlgebraicClosure K)),
      IsPullback a (geomπ q) (geomπ π) b ∧
      baseMap q g hg (geomBase F) ≫ a = a ≫ baseMap π f hf (geomBase K) := by
  let σ := Sp.pre (geomBase F ≫ e)
  let _ := σ.toAlgebra
  let τ : AlgebraicClosure K →ₐ[K] AlgebraicClosure F := IsAlgClosed.lift
  let b := Sp.map τ.toRingHom
  have hb : b ≫ geomBase K = geomBase F ≫ e := by
    rw [← Sp.map_pre (geomBase F ≫ e)]
    unfold b geomBase
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext τ.commutes)
  have px : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have py : IsPullback (geomProj q) (geomπ q) q (geomBase F) := .of_hasPullback ..
  let v := geomProj q ≫ j
  have p : IsPullback v (geomπ q) π (b ≫ geomBase K) := by
    rw [hb]
    exact py.paste_horiz sq
  let a := px.lift v (geomπ q ≫ b) (by rw [Category.assoc]; exact p.w)
  have h₁ : a ≫ geomProj π = v := px.lift_fst ..
  have h₂ : a ≫ geomπ π = geomπ q ≫ b := px.lift_snd ..
  refine ⟨a,b,IsPullback.of_right (by rw [h₁]; exact p) h₂ px,?_⟩
  let G := baseMap q g hg (geomBase F)
  let H := baseMap π f hf (geomBase K)
  have hu : H ≫ geomProj π = geomProj π ≫ f := (square π f hf _).w.symm
  have hv : G ≫ v = v ≫ f := by
    have hk : G ≫ geomProj q = geomProj q ≫ g := (square q g hg _).w.symm
    unfold v
    rw [← Category.assoc,hk,Category.assoc,he,Category.assoc]
  change G ≫ a = a ≫ H
  apply px.hom_ext
  · rw [Category.assoc,h₁,hv,Category.assoc a H,hu,← Category.assoc a,h₁]
  · rw [Category.assoc,h₂,Category.assoc,show H ≫ geomπ π = geomπ π from over ..,
      h₂,← Category.assoc,show G ≫ geomπ q = geomπ q from over ..]

def HasFiniteSet (f : X ⟶ X) : Prop :=
  ∃ S : Set X, S.Finite ∧ S.Nonempty ∧ (∀ x ∈ S, IsClosed {x}) ∧ (⇑f) ⁻¹' S = S

include sq he in
theorem geometric_finite_ascent [IsProjective π]
    (h : HasFiniteSet (baseMap π f hf (geomBase K))) :
    HasFiniteSet (baseMap q g hg (geomBase F)) := by
  obtain ⟨a,b,p,ha⟩ := geometric_square π q j e sq f hf g hg he
  have : IsProjective (geomπ π) := IsProjective.of_isPullback
    (IsPullback.of_hasPullback π (geomBase K)) inferInstance
  obtain ⟨S,hs,hn,hc,ht⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := preimage_finite_nonempty_closed _ _ _ _ p hs hn hc
  exact ⟨_,h₁,h₂,h₃,preimage_invariant a _ _ ht ha⟩

end DML.Extension
