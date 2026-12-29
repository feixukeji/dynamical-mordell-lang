module

public import InvariantProjection
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
public import Mathlib.RingTheory.Unramified.LocalRing

/-! The local unramified criterion via residue transcendence degree and separability. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

theorem etaleAt_of_stalk_unramified {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Flat f] [LocallyOfFinitePresentation f] (z : X)
    (h : (f.mapOs z).FormallyUnramified) : f.EtaleAt z := by
  have he := f.eventually_formallyUnramified_mapOs h
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp he
  let V : X.Opens := ⟨U,ho⟩
  have hfu : FormallyUnramified (V.ι ≫ f) := by
    apply Scheme.Hom.formallyUnramified_iff_forall_mapOs.mpr
    intro w
    rw [Scheme.Hom.comp_mapOs]
    exact RingHom.FormallyUnramified.comp (hU w.property) (FormallyUnramified.stalkMap V.ι w)
  have : Etale (V.ι ≫ f) := Etale.of_formallyUnramified_of_flat _
  exact (Scheme.Hom.etaleAt (V.ι ≫ f) (show V from ⟨z,hz⟩)).of_open

theorem mapRes_trdeg_zero {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [LocallyOfFiniteType π]
    (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π) (z : X) :
    (f.mapRes z).trdegENat = 0 := by
  have he : π.resTrdeg (f z) = π.resTrdeg z := by
    change (π.pt (X.ptRes (f z))).toRingHom.trdegENat =
      (π.pt (X.ptRes z)).toRingHom.trdegENat
    rw [← π.height_eq_trdeg, ← π.height_eq_trdeg, DML.Ramification.height_image π f]
  have hh := Scheme.Hom.resTrdeg_comp f π z
  rw [hf,he] at hh
  have hn : π.resTrdeg z ≠ ⊤ := by
    change (π.pt (X.ptRes z)).toRingHom.trdegENat ≠ ⊤
    rw [← π.height_eq_trdeg]
    exact (π.height_lt_top z).ne
  apply (WithTop.add_left_inj hn).mp
    (show π.resTrdeg z + (f.mapRes z).trdegENat = π.resTrdeg z + 0 by simpa using hh.symm)

theorem stalk_unramified_of_map {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [LocallyOfFiniteType π] (f : X ⟶ X) [IsFinite f]
    (hf : f ≫ π = π) (z : X)
    (hm : (maximalIdeal (X.Os (f z))).map (f.mapOs z) = maximalIdeal (X.Os z)) :
    (f.mapOs z).FormallyUnramified := by
  let r := f.mapOs z
  let _ := r.toAlgebra
  have : IsLocalHom (algebraMap (X.Os (f z)) (X.Os z)) := by
    rw [RingHom.algebraMap_toAlgebra]
    infer_instance
  have : Algebra.EssFiniteType (X.Os (f z)) (X.Os z) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact (LocallyOfFiniteType.stalkMap f z)
  have : CharZero (IsLocalRing.ResidueField (X.Os (f z))) :=
    charZero_of_injective_ringHom (π.pt (X.ptRes (f z))).toRingHom.injective
  have : Algebra.IsAlgebraic (IsLocalRing.ResidueField (X.Os (f z)))
      (IsLocalRing.ResidueField (X.Os z)) := by
    apply trdeg_eq_zero_iff.mp
    apply Cardinal.toENat_eq_zero.mp
    rw [← RingHom.trdegENat_algebraMap]
    exact mapRes_trdeg_zero π f hf z
  have : PerfectField (IsLocalRing.ResidueField (X.Os (f z))) := inferInstance
  have : Algebra.IsSeparable (IsLocalRing.ResidueField (X.Os (f z)))
      (IsLocalRing.ResidueField (X.Os z)) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  change r.FormallyUnramified
  rw [← RingHom.algebraMap_toAlgebra r, RingHom.formallyUnramified_algebraMap]
  exact Algebra.FormallyUnramified.of_map_maximalIdeal hm

theorem map_maximalIdeal_ne_of_not_etale {K : Type} [Field K] [CharZero K]
    [IsAlgClosed K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) (z : X)
    (hz : ¬ f.EtaleAt z) :
    (maximalIdeal (X.Os (f z))).map (f.mapOs z) ≠ maximalIdeal (X.Os z) := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have h := DML.Ramification.rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun w => by rw [h.rdim,h.rdim])
  intro hm
  exact hz (etaleAt_of_stalk_unramified f z (stalk_unramified_of_map π f hf z hm))

end DML.Extension
