import FibrationLocalDegree

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

def overFibreMap {X T B S : Scheme.{0}} (p : X ⟶ B) (q : T ⟶ B) (w : X ⟶ T)
    (hw : w ≫ q = p) (i : S ⟶ B) : pullback p i ⟶ pullback q i :=
  pullback.lift (pullback.fst p i ≫ w) (pullback.snd p i)
    (by rw [Category.assoc, hw, pullback.condition])

@[simp] theorem overFibreMap_fst {X T B S : Scheme.{0}} (p : X ⟶ B) (q : T ⟶ B)
    (w : X ⟶ T) (hw : w ≫ q = p) (i : S ⟶ B) :
    overFibreMap p q w hw i ≫ pullback.fst q i = pullback.fst p i ≫ w :=
  pullback.lift_fst ..

@[simp] theorem overFibreMap_snd {X T B S : Scheme.{0}} (p : X ⟶ B) (q : T ⟶ B)
    (w : X ⟶ T) (hw : w ≫ q = p) (i : S ⟶ B) :
    overFibreMap p q w hw i ≫ pullback.snd q i = pullback.snd p i :=
  pullback.lift_snd ..

set_option maxHeartbeats 2000000 in
theorem overFibreMap_square {X T B S : Scheme.{0}} (p : X ⟶ B) (q : T ⟶ B)
    (w : X ⟶ T) (hw : w ≫ q = p) (i : S ⟶ B) :
    IsPullback (pullback.fst p i) (overFibreMap p q w hw i) w (pullback.fst q i) := by
  refine .mk' (overFibreMap_fst ..).symm ?_ ?_
  · intro W a b ha hb
    apply pullback.hom_ext
    · exact ha
    · have hh := congrArg (fun t => t ≫ pullback.snd q i) hb
      simpa only [Category.assoc, overFibreMap_snd] using hh
  · intro W a b h
    have h' : a ≫ p = (b ≫ pullback.snd q i) ≫ i := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← h, Category.assoc, hw]
    let l := pullback.lift a (b ≫ pullback.snd q i) h'
    have hl : l ≫ pullback.fst p i = a := pullback.lift_fst ..
    have hl' : l ≫ pullback.snd p i = b ≫ pullback.snd q i := pullback.lift_snd ..
    refine ⟨l, hl, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, overFibreMap_fst, ← Category.assoc, hl, h]
    · rw [Category.assoc, overFibreMap_snd, hl']

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem overFibreMap_length {K : Type} [Field K] [IsAlgClosed K]
    {X T B : Scheme.{0}} (p : X ⟶ B) (q : T ⟶ B) (w : X ⟶ T) (hw : w ≫ q = p)
    (i : Sp K ⟶ B) [IsClosedImmersion i] [LocallyOfFiniteType q] [LocallyOfFiniteType (pullback.snd p i)]
    [IsFinite w] (z : (pullback p i : Scheme)) (hz : IsClosed {z}) :
    localLength (overFibreMap p q w hw i) z = localLength w (pullback.fst p i z) := by
  classical
  let u := overFibreMap p q w hw i
  let a := pullback.fst p i
  let b := pullback.fst q i
  have sq : IsPullback a u w b := overFibreMap_square p q w hw i
  have : IsFinite u := MorphismProperty.of_isPullback sq (inferInstance : IsFinite w)
  have hzu : IsClosed {u z} := by simpa using u.isClosedMap _ hz
  have : LocallyOfFiniteType (pullback.snd q i) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback q i) (inferInstance : LocallyOfFiniteType q)
  let j := pointOfClosedPoint (pullback.snd q i) (u z) hzu
  have hj : j ≫ pullback.snd q i = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id _ j hj
  have he : ∃ k, j k = u z :=
    ⟨IsLocalRing.closedPoint K, pointOfClosedPoint_apply ..⟩
  exact fibre_pullback_le a u w b sq z j he

open DML.Extension IsLocalRing

theorem localLength_comp_iso {X Y Z : Scheme.{0}} (u : X ⟶ Y) (v : Y ⟶ Z)
    [IsIso v] (x : X) : localLength (u ≫ v) x = localLength u x := by
  change Module.length (X.Os x) (X.Os x ⧸ fibreIdeal (u ≫ v) x) = _
  rw [fibre_comp]
  have hv : fibreIdeal v (u x) = maximalIdeal (Y.Os (u x)) :=
    map_maximalIdeal_of_surjective _ (v.stalkMap_surjective (u x))
  rw [hv]
  rfl

def fibrationFibreMap {X B S : Scheme.{0}} (p : X ⟶ B) (f : X ⟶ X) (g : B ⟶ B)
    (hf : f ≫ p = p ≫ g) (i : S ⟶ B) :
    pullback p i ⟶ pullback p (i ≫ g) :=
  overFibreMap p (pullback.snd p g) (fibrationLift p f g hf)
    (fibrationLift_snd ..) i ≫ (pullbackLeftPullbackSndIso p g i).hom

@[simp] theorem fibrationFibreMap_fst {X B S : Scheme.{0}} (p : X ⟶ B)
    (f : X ⟶ X) (g : B ⟶ B) (hf : f ≫ p = p ≫ g) (i : S ⟶ B) :
    fibrationFibreMap p f g hf i ≫ pullback.fst p (i ≫ g) = pullback.fst p i ≫ f := by
  dsimp [fibrationFibreMap]
  rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst, ← Category.assoc,
    overFibreMap_fst, Category.assoc, fibrationLift_fst]

@[simp] theorem fibrationFibreMap_snd {X B S : Scheme.{0}} (p : X ⟶ B)
    (f : X ⟶ X) (g : B ⟶ B) (hf : f ≫ p = p ≫ g) (i : S ⟶ B) :
    fibrationFibreMap p f g hf i ≫ pullback.snd p (i ≫ g) = pullback.snd p i := by
  dsimp [fibrationFibreMap]
  rw [Category.assoc, pullbackLeftPullbackSndIso_hom_snd, overFibreMap_snd]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fibration_fibre_length {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} (p : X ⟶ B) (f : X ⟶ X) (g : B ⟶ B)
    (hf : f ≫ p = p ≫ g) (i : Sp K ⟶ B) [IsClosedImmersion i]
    [LocallyOfFiniteType p] [IsFinite (fibrationLift p f g hf)]
    (z : (pullback p i : Scheme)) (hz : IsClosed {z}) :
    localLength (fibrationFibreMap p f g hf i) z =
      localLength (fibrationLift p f g hf) (pullback.fst p i z) := by
  have : LocallyOfFiniteType (pullback.snd p g) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p g) (inferInstance : LocallyOfFiniteType p)
  have : LocallyOfFiniteType (pullback.snd p i) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p i) (inferInstance : LocallyOfFiniteType p)
  rw [fibrationFibreMap, localLength_comp_iso]
  exact overFibreMap_length p (pullback.snd p g) (fibrationLift p f g hf)
    (fibrationLift_snd ..) i z hz

end DML.Ramification
