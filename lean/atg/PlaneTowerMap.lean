module

public import PlaneChange

/-! Compare two changes of field in the standard coordinates. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Vojta.Geometry

variable {K L F : Type} [Field K] [Field L] [Field F]

abbrev dropPlane (e : Sp L ⟶ Sp K) : space L ⟶ space K :=
  prod.map e (𝟙 (PSpace (Fin 3)))

theorem drop_comp (a : Sp F ⟶ Sp L) (e : Sp L ⟶ Sp K) :
    dropPlane a ≫ dropPlane e = dropPlane (a ≫ e) := by
  rw [dropPlane,dropPlane,prod.map_map,Category.id_comp]

theorem change_middle (a : Sp F ⟶ Sp L) (e : Sp L ⟶ Sp K)
    {f : space K ⟶ space K} {g : space L ⟶ space L} {u : space F ⟶ space F}
    (hg : g ≫ base L = base L) (hu : u ≫ base F = base F)
    (h₁ : g ≫ dropPlane e = dropPlane e ≫ f)
    (h₂ : u ≫ dropPlane (a ≫ e) = dropPlane (a ≫ e) ≫ f) :
    u ≫ dropPlane a = dropPlane a ≫ g := by
  have sq : IsPullback (dropPlane e) (base L) (base K) e := plane_square e
  apply sq.hom_ext
  · rw [Category.assoc,drop_comp,h₂,Category.assoc,h₁,← Category.assoc,drop_comp]
  · have h : dropPlane a ≫ base L = base F ≫ a := prod.map_fst ..
    rw [Category.assoc,h,← Category.assoc,hu,Category.assoc,hg,h]

theorem lift_plane_field [IsAlgClosed F] (e : Sp F ⟶ Sp K) :
    ∃ b : Sp F ⟶ Sp (AlgebraicClosure K), b ≫ geomBase K = e := by
  let σ := Sp.pre e
  let _ := σ.toAlgebra
  let τ : AlgebraicClosure K →ₐ[K] F := IsAlgClosed.lift
  refine ⟨Sp.map τ.toRingHom,?_⟩
  unfold geomBase
  rw [← Sp.map_comp]
  exact (congrArg Sp.map (show τ.toRingHom.comp (algebraMap K (AlgebraicClosure K)) =
    Sp.pre e from RingHom.ext τ.commutes)).trans (Sp.map_pre e)

end DML.ProjectivePlane
