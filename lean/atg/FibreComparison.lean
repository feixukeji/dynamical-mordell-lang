module

public import FibreLength

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing

private theorem quotient_length_le {S T : Type} [CommRing S] [CommRing T]
    (ψ : S →+* T) (hs : Function.Surjective ψ) (I : Ideal S) :
    Module.length T (T ⧸ I.map ψ) ≤ Module.length S (S ⧸ I) := by
  let : Algebra S T := ψ.toAlgebra
  let q := Ideal.quotientMap (I.map ψ) ψ Ideal.le_comap_map
  have hq : Function.Surjective q := Ideal.quotientMap_surjective hs
  have he : Module.length S (T ⧸ I.map ψ) = Module.length T (T ⧸ I.map ψ) :=
    Module.length_eq_of_surjective hs
  rw [← he]
  let l : (S ⧸ I) →ₗ[S] (T ⧸ I.map ψ) :=
    { toFun := q
      map_add' := map_add q
      map_smul' := by
        intro s x
        change q (s • x) = s • q x
        obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
        change q (Ideal.Quotient.mk I (s * x)) = _
        simp only [map_mul]
        simp only [Algebra.smul_def]
        change _ = (Ideal.Quotient.mk (I.map ψ)) (ψ s) * _
        rfl }
  exact Module.length_le_of_surjective l hq

private theorem length_at {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X) (y : Y)
    (h : f x = y) :
    localLength f x = Module.length (X.Os x)
      (X.Os x ⧸ (maximalIdeal (Y.Os y)).map (f.mapOs' x y h)) := by
  subst y
  rfl

theorem fibre_comparison {W X Y : Scheme.{0}} (j : W ⟶ X) [IsClosedImmersion j]
    (g : X ⟶ Y) (z : W) : localLength (j ≫ g) z ≤ localLength g (j z) := by
  have hs : Function.Surjective (j.mapOs z) := j.stalkMap_surjective z
  have hh := quotient_length_le (j.mapOs z) hs
    ((maximalIdeal (Y.Os (g (j z)))).map (g.mapOs (j z)))
  rw [length_at (j ≫ g) z _ (Scheme.Hom.comp_apply ..), j.comp_mapOs' g z (j z) (g (j z)) rfl rfl,
    ← Ideal.map_map]
  exact hh

private theorem length_pullback_point {X Y W : Scheme.{0}} {K : Type} [Field K]
    (f : X ⟶ Y) (i : Sp K ⟶ Y) [IsClosedImmersion i]
    (a : W ⟶ X) (g : W ⟶ Sp K) (sq : IsPullback a g f i)
    (z : W) : localLength f (a z) = Module.length (W.Os z) (W.Os z) := by
  have : IsClosedImmersion a := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsClosedImmersion i)
  rw [← a.colength_ker, Scheme.IdealSheafData.ker_of_closed_pullback sq,
    Scheme.IdealSheafData.colength, Scheme.IdealSheafData.stalk_comap]
  have he : f (a z) = i (g z) := (Scheme.Hom.comp_apply ..).symm.trans
    ((congrArg (fun h : W ⟶ Y => h z) sq.w).trans (Scheme.Hom.comp_apply ..))
  have hk : i.ker.stalk (f (a z)) = maximalIdeal (Y.Os (f (a z))) := by
    rw [he, length_at_point]
  rw [hk]
  rfl

theorem fibre_pullback_le {X Y W Z : Scheme.{0}} (a : W ⟶ X) (g : W ⟶ Z)
    (f : X ⟶ Y) (b : Z ⟶ Y) (sq : IsPullback a g f b) (z : W)
    {K : Type} [Field K] (i : Sp K ⟶ Z) [IsClosedImmersion i]
    [IsClosedImmersion (i ≫ b)] (hz : ∃ p, i p = g z) :
    localLength g z = localLength f (a z) := by
  obtain ⟨p,hp⟩ := hz
  let r := Limits.pullback.fst g i
  let s := Limits.pullback.snd g i
  have t : IsPullback r s g i := .of_hasPullback ..
  obtain ⟨v,hv,_⟩ := Scheme.Pullback.exists_preimage_pullback z p hp.symm
  have h1 := length_pullback_point g i r s t v
  have h2 := length_pullback_point f (i ≫ b) (r ≫ a) s (t.paste_horiz sq) v
  change r v = z at hv
  rw [hv] at h1
  rw [Scheme.Hom.comp_apply, hv] at h2
  exact h1.trans h2.symm

end DML.Ramification
