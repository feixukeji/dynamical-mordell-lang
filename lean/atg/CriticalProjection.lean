module

public import ExceptionalChange

/-! Project critical primes along geometric field extensions. For the
reverse direction, equality of mapped maximal ideals descends through the
faithfully flat local ring map. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {X Y Z : Scheme.{0}}

def fibreIdeal (p : Y ⟶ X) (z : Y) : Ideal (Y.Os z) :=
  (maximalIdeal (X.Os (p z))).map (p.mapOs z)

theorem fibre_comp (p : Y ⟶ X) (u : Z ⟶ Y) (z : Z) :
    fibreIdeal (u ≫ p) z = (fibreIdeal p (u z)).map (u.mapOs z) := by
  rw [fibreIdeal,fibreIdeal,Ideal.map_map,Scheme.Hom.comp_mapOs]
  rfl

theorem fibre_descends (j : Y ⟶ X) [Flat j] (f : X ⟶ X) (g : Y ⟶ Y)
    (he : g ≫ j = j ≫ f) (z : Y) (h : fibreIdeal j (g z) = maximalIdeal (Y.Os (g z)))
    (het : g.EtaleAt z) : fibreIdeal f (j z) = maximalIdeal (X.Os (j z)) := by
  have eq : (fibreIdeal f (j z)).map (j.mapOs z) = maximalIdeal (Y.Os z) := by
    rw [← fibre_comp,← he,fibre_comp,h,het.map_maximalIdeal]
  let _ := (j.mapOs z).toAlgebra
  have : Module.Flat (X.Os (j z)) (Y.Os z) := Flat.stalkMap j z
  have : IsLocalHom (algebraMap (X.Os (j z)) (Y.Os z)) :=
    inferInstanceAs (IsLocalHom (j.mapOs z))
  have : Module.FaithfullyFlat (X.Os (j z)) (Y.Os z) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  apply le_antisymm (map_maximalIdeal_le (f.mapOs (j z)))
  have hle : (maximalIdeal (X.Os (j z))).map (j.mapOs z) ≤
      (fibreIdeal f (j z)).map (j.mapOs z) := (map_maximalIdeal_le _).trans eq.ge
  exact (Ideal.map_le_iff_le_comap.mp hle).trans
    (Ideal.comap_map_eq_self_of_faithfullyFlat (B := Y.Os z) _).le

variable {K F : Type} [Field K] [Field F] (π : X ⟶ Sp K) (q : Y ⟶ Sp F)
    (j : Y ⟶ X) (e : Sp F ⟶ Sp K) (sq : IsPullback j q π e)

include sq in
theorem flat_projection_map : Flat j := by
  have : Flat e := by
    rw [← Sp.map_pre e]
    exact Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField K) _)
  exact MorphismProperty.of_isPullback sq.flip this

variable [IsProjective π] [IsAlgClosed K] [CharZero K] [Smooth π]
    [AlgebraicGeometry.IsIntegral X] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (g : Y ⟶ Y) (hg : g ≫ q = q) (he : g ≫ j = j ≫ f)

include sq dim hf hg he in
theorem prime_projects {z : Y} (hz : z ∈ primes g) : j z ∈ primes f := by
  have hn : ¬ f.EtaleAt (j z) := fun h => hz.2
    (Scheme.Hom.EtaleAt.baseChange (dynamic_square π q j e sq f hf g hg he) h)
  obtain ⟨x,hx,hm⟩ := critical_cover f π dim hf hn
  have hle : j z ≤ x := specializes_iff_mem_closure.mpr hm
  have hb : Order.height (j z) ≤ 1 := (Order.height_mono hle).trans_eq hx.1
  refine ⟨hb.antisymm (Order.one_le_iff_ne_zero.mpr ?_),hn⟩
  intro h
  have hc : IsClosed {j z} := by
    apply isClosed_of_closure_subset
    intro w hw
    have hs : j z ⤳ w := specializes_iff_mem_closure.mpr hw
    exact Set.mem_singleton_iff.mpr ((show w ⤳ j z from
      Order.height_eq_zero.mp h hs).antisymm hs).eq
  have hcl := (fiber_finite_closed π q j e sq (j z) hc).2 z rfl
  exact one_ne_zero (hz.1.symm.trans (height_zero_of_closed hcl))

end DML.Extension
