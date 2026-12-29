module

public import InvariantProjection
public import OAI.NumberTheory.Transcendence.Geo.PD.Equations

/-! Identify the extension of the maximal ideal at the generic point of a reduced prime. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.Scheme.Pullback DML.Ramification

theorem prime_ideal_change {K F : Type} [Field K] [Field F] [CharZero K]
    [IsAlgClosed K] [IsAlgClosed F] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] (q : Y ⟶ Sp F) (j : Y ⟶ X)
    (e : Sp F ⟶ Sp K) (sq : IsPullback j q π e) (y : Y)
    (hy : closure {y} = (⇑j) ⁻¹' closure {j y}) :
    (maximalIdeal (X.Os (j y))).map (j.mapOs y) = maximalIdeal (Y.Os y) := by
  let x := j y
  let i := pullback.fst j (incl x)
  let b := pullback.snd j (incl x)
  have p : IsPullback i b j (incl x) := .of_hasPullback ..
  have : IsClosedImmersion i := MorphismProperty.of_isPullback p.flip inferInstance
  have := geom_integral_of_closed (incl x ≫ π)
  have pp : IsPullback b (i ≫ q) (incl x ≫ π) e := by
    exact p.flip.paste_vert sq
  have : AlgebraicGeometry.IsIntegral (pullback j (incl x)) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ pp
  let z := genericPoint (pullback j (incl x) : Scheme)
  have hr : Set.range (⇑i) = (⇑j) ⁻¹' closure {x} := by
    change Set.range (⇑(pullback.fst j (incl x))) = _
    rw [Scheme.Pullback.range_fst, locus_range]
  have hgen : IsGenericPoint (i z) (Set.range (⇑i)) := by
    have h := (genericPoint_spec (pullback j (incl x) : Scheme)).image i.continuous
    rw [Set.image_univ, i.isClosedMap.isClosed_range.closure_eq] at h
    exact h
  have hi : i z = y := by
    apply IsGenericPoint.eq (S := closure {y}) ?_ (show IsGenericPoint y (closure {y}) from rfl)
    rwa [hr, ← hy] at hgen
  have hzx : j (i z) = x := congrArg (fun u => j u) hi
  have hk : RingHom.ker (i.mapOs z) = maximalIdeal (Y.Os (i z)) := by
    let g := i.mapOs z
    let _ := (pullback j (incl x)).fieldGeneric
    apply le_antisymm (le_maximalIdeal (RingHom.ker_ne_top g))
    intro a ha
    exact of_not_not fun hn => mem_nonunits_iff.mp ha
      (IsUnit.of_map g a (isUnit_iff_ne_zero.mpr hn))
  have ht : (incl x).ker.stalk (j (i z)) = maximalIdeal (X.Os (j (i z))) := by
    rw [hzx]
    exact stalk_at_prime x
  have hm : (maximalIdeal (X.Os (j (i z)))).map (j.mapOs (i z)) =
      maximalIdeal (Y.Os (i z)) := by
    rw [← ht, ← stalk_comap, ← ker_of_closed_pullback p, i.stalk_ker, hk]
  rw [← hi]
  exact hm

end DML.Extension
