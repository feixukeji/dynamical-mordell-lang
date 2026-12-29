module

public import BranchBaseChange
public import CriticalDescent

/-! Descent along a union of fields, for a fixed endomorphism.
Only the closed target has to descend. The starting point projects
to the chosen finite stage. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    (f : X ⟶ X) (hf : f ≫ π = π)

def onBase {S : Scheme.{0}} (e : S ⟶ Sp K) : pullback π e ⟶ pullback π e :=
  pullback.lift (pullback.fst π e ≫ f) (pullback.snd π e)
    (by rw [Category.assoc,hf,pullback.condition])

theorem tower_dml [IsFP π] {I : Type} [Preorder I] [OrderTop I] [Stages I]
    {S : Tower I} [S.Good] [IsLocallyNoetherian (S.obj ⊤)]
    {e : ∀ i, S.obj i ⟶ Sp K} (he : S.Natural (Tower.const I (Sp K)) e)
    (h : ∀ i, i ≠ ⊤ → SchemeDML (onBase π f hf (e i))) :
    SchemeDML (onBase π f hf (e ⊤)) := by
  let hc := Tower.cartesian_const (I := I) π
  let Z := Tower.pb hc.natural he
  have hcart := hc.pb_snd he
  have hfp (i) : IsFP (pullback.snd π (e i)) := inferInstance
  have : Z.Good := hcart.good hfp
  have : IsLocallyNoetherian (Z.obj ⊤) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd π (e ⊤))
  intro x B hb
  obtain ⟨i,hi,Y,hy,hY⟩ := (Critical.descend_closed (Z := Z) hb).exists_stage
  let j := Z.map (i := i) le_top
  have hj : j ≫ pullback.fst π (e i) = pullback.fst π (e ⊤) :=
    (Tower.natural_pb_fst hc.natural he le_top).trans (Category.comp_id _)
  have hq : j ≫ pullback.snd π (e i) = pullback.snd π (e ⊤) ≫ S.map le_top :=
    (hcart le_top).w
  have eq : onBase π f hf (e ⊤) ≫ j = j ≫ onBase π f hf (e i) := by
    apply pullback.hom_ext
    · unfold onBase
      rw [Category.assoc,Category.assoc,hj,pullback.lift_fst,pullback.lift_fst,
        ← Category.assoc,hj]
    · unfold onBase
      rw [Category.assoc,Category.assoc,hq,pullback.lift_snd,← Category.assoc,
        pullback.lift_snd,hq]
  exact hY ▸ (lift_visits j eq x Y).mpr (h i hi (j x) Y hy)

theorem algebraic_dml [IsFP π] {F : Type} [Field F] [Algebra K F] [Algebra.IsAlgebraic K F]
    (h : ∀ (E : Type) [Field E] (e : Sp E ⟶ Sp K) [IsFinite e],
      SchemeDML (baseMap π f hf e)) :
    SchemeDML (baseMap π f hf (Sp.map (algebraMap K F))) := by
  classical
  let I := WithTop (Finset F)
  let S := (RingTower.alg K F).spec
  let E (i : Finset F) := IntermediateField.adjoin K (i : Set F)
  let a : S.obj ⊥ ⟶ Sp K := Sp.map (algebraMap K (E ⊥))
  let e (i : I) := S.map (i := ⊥) (j := i) bot_le ≫ a
  have he : S.Natural (Tower.const I (Sp K)) e :=
    (Tower.natural_bot S).comp (Tower.cartesian_const a).natural
  have et : e ⊤ = Sp.map (algebraMap K F) := by
    change Sp.map ((E ⊥).val.toRingHom) ≫ Sp.map (algebraMap K (E ⊥)) = _
    rw [← Sp.map_comp]
    rfl
  have : IsLocallyNoetherian (S.obj ⊤) := inferInstanceAs (IsLocallyNoetherian (Sp F))
  change SchemeDML (onBase π f hf (show S.obj ⊤ ⟶ Sp K from Sp.map (algebraMap K F)))
  rw [← et]
  apply tower_dml π f hf he
  intro i hi
  lift i to Finset F using hi
  have ei : e i = Sp.map (algebraMap K (E i)) := by
    let b := IntermediateField.inclusion (show E ⊥ ≤ E i from
      IntermediateField.adjoin.mono K _ _ (by simp))
    change Sp.map b.toRingHom ≫ Sp.map (algebraMap K (E ⊥)) = _
    rw [← Sp.map_comp]
    rfl
  have : FiniteDimensional K (E i) := RingTower.finite_alg K F i
  have : IsFinite (Sp.map (algebraMap K (E i))) := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  rw [ei]
  exact h _ _

end DML.Extension
