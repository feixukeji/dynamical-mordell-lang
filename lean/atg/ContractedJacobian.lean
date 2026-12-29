module

public import ClosedCoordinates
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Shrink

/-! A morphism between smooth varieties of the same dimension
has nonunit Jacobian at any nonclosed point mapping to a closed
point. For a dominant morphism in characteristic zero its Jacobian
is a nonzero germ everywhere. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}}

theorem closed_of_etale {u : Y ⟶ X} {y : Y} (hu : u.EtaleAt y)
    (hc : IsClosed {u y}) [LocallyOfFiniteType u] : IsClosed {y} := by
  apply isClosed_of_closure_subset
  intro z hz
  have hs := specializes_iff_mem_closure.mpr hz
  exact (hu.quasiFiniteAt.specializes hs (show u z = u y from
    (hs.map u.continuous).mem_closed hc rfl).symm).symm

variable {K : Type} [Field K] {π : X ⟶ Sp K} {q : Y ⟶ Sp K}
    {n : ℕ} (h : SmoothN π n) (w : SmoothN q n)
    (u : Y ⟶ X) (hu : u ≫ π = q)

theorem etale_of_det (y : Y) (hj : IsUnit (h.jacobian w hu y)) : u.EtaleAt y := by
  obtain ⟨z,hz⟩ := h.exists_chart (u y)
  have hv : IsUnit (w.volume y (u.mapOs y ∘ z)) := by
    rw [h.volume_pull w hu]
    exact hj.mul ((h.volume_chart hz).map _)
  have hc : (u ≫ π).Chart y (u.mapOs y ∘ z) := by
    rw [hu]
    exact chart_of_volume q w y _ hv
  exact hc.etaleAt_of_comp hz

theorem nonunit_of_contract (y : Y) (hy : ¬ IsClosed {y}) (hc : IsClosed {u y}) :
    ¬ IsUnit (h.jacobian w hu y) := by
  have := w.smooth
  have := h.smooth
  have : LocallyOfFinitePresentation (u ≫ π) := by rw [hu]; infer_instance
  have := IsFP.lfp_of_comp u π
  exact fun hj => hy (closed_of_etale (etale_of_det h w u hu y hj) hc)

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [CharZero K] [IsDominant u]

include h w hu in
theorem generic_etale : u.EtaleAt (genericPoint Y) := by
  have := h.smooth
  have := w.smooth
  have : LocallyOfFinitePresentation (u ≫ π) := by rw [hu]; infer_instance
  have := IsFP.lfp_of_comp u π
  let y := genericPoint Y
  let _ := Y.fieldGeneric
  have hfield : IsField (X.Os (u y)) := by
    rw [show u y = genericPoint X from u.genericPoint_map]
    exact Field.toIsField X.Fn
  let _ := hfield.toField
  have : CharZero (Y.Os y) := charZero_of_injective_ringHom q.spFn.injective
  have : CharZero (X.Os (u y)) := (u.mapOs y).charZero
  have hs : u.SmoothAt y := by
    let _ := (u.mapOs y).toAlgebra
    have : Algebra.EssFiniteType (X.Os (u y)) (Y.Os y) := (u.fpAt y).essFiniteType
    exact ⟨u.fpAt y,Algebra.FormallySmooth.of_perfectField⟩
  refine Scheme.Hom.etaleAt_iff_rdim.mpr ⟨hs,?_⟩
  have he := hs.rdim_comp (π.smoothAt _)
  rw [hu,w.rdim,h.rdim] at he
  change u.rdim y = 0
  omega

theorem jacobian_ne_zero (y : Y) : h.jacobian w hu y ≠ 0 := by
  apply (Numerical.reg_ne_zero_iff (h.reg_jacobian w hu) y).mp
  intro e
  exact (h.isUnit_jacobian w hu (generic_etale h w u hu)).ne_zero (congrFun e _)

end DML.Ramification
