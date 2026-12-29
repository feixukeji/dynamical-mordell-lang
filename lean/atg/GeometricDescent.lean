module

public import RankOnePrime

/-! Project the scheme-point DML assertion along a field extension. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π)

theorem scheme_down {L : Type} [Field L] (e : Sp L ⟶ Sp K)
    (h : SchemeDML (baseMap π f hf e)) : SchemeDML f := by
  intro x T ht
  obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := π) (g := e)
    x (IsLocalRing.closedPoint L) (Subsingleton.elim ..)
  rw [← hz,← lift_visits _ (square π f hf e).w.symm]
  exact h _ _ (ht.preimage (pullback.fst π e).continuous)

theorem scheme_tower {F L : Type} [Field F] [Field L] (e : Sp F ⟶ Sp K)
    (u : Sp L ⟶ Sp K) (b : Sp L ⟶ Sp F) (hb : b ≫ e = u)
    (h : SchemeDML (baseMap π f hf u)) : SchemeDML (baseMap π f hf e) := by
  let p := pullback.snd π u
  let j := pullback.fst π u
  let q := pullback.snd π e
  let i := pullback.fst π e
  have pb : IsPullback i q π e := .of_hasPullback ..
  have sq : IsPullback j p π u := .of_hasPullback ..
  let a := pb.lift j (p ≫ b) (by rw [Category.assoc,hb,sq.w])
  have ha : a ≫ i = j := pb.lift_fst ..
  have hq : a ≫ q = p ≫ b := pb.lift_snd ..
  have sq' : IsPullback a p q b := IsPullback.of_right (by rw [ha,hb]; exact sq) hq pb
  have hb' : Surjective b := ⟨fun _ => ⟨IsLocalRing.closedPoint L,Subsingleton.elim ..⟩⟩
  have : Surjective a := MorphismProperty.of_isPullback sq'.flip hb'
  let g := baseMap π f hf u
  let t := baseMap π f hf e
  have hi : t ≫ i = i ≫ f := (square π f hf e).w.symm
  have hj : g ≫ j = j ≫ f := (square π f hf u).w.symm
  have eq : g ≫ a = a ≫ t := by
    apply pb.hom_ext
    · rw [Category.assoc,ha,hj,Category.assoc,hi,← Category.assoc,ha]
    · rw [Category.assoc,hq,Category.assoc,show t ≫ q = q from over ..,hq,
        ← Category.assoc,show g ≫ p = p from over ..]
  intro x T ht
  obtain ⟨z,rfl⟩ := a.surjective x
  exact (lift_visits a eq _ T).mp (h z _ (ht.preimage a.continuous))

theorem from_closure {F : Type} [Field F] [Algebra K F] [Algebra.IsAlgebraic K F]
    (h : SchemeDML (baseMap π f hf (geomBase K))) :
    SchemeDML (baseMap π f hf (Sp.map (algebraMap K F))) := by
  let b : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine scheme_tower π f hf _ _ (Sp.map b.toRingHom) ?_ h
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext b.commutes)

end DML.Extension
