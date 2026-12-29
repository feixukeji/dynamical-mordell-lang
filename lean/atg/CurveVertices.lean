module

public import UniformStates
public import WanderingPrime

/-! The curve vertices of the backward graph are represented by
their generic points. Inside a proper closed set only finitely many
such vertices occur, with finitely many residual rational points. -/
@[expose] public noncomputable section
namespace DML.Graph
open AlgebraicGeometry CategoryTheory Function Set TopologicalSpace Order

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (R : Set X)

omit [AlgebraicGeometry.IsNoetherian X] in
def vertices (R : Set X) : Set X :=
  {z | z ≠ genericPoint X ∧ (R ∩ closure {z}).Infinite}

omit [AlgebraicGeometry.IsNoetherian X] in
theorem vertex_not_closed {z : X} (h : z ∈ vertices R) : ¬ IsClosed {z} := by
  intro hc
  apply h.2
  rw [hc.closure_eq]
  exact (finite_singleton _).subset inter_subset_right

omit [AlgebraicGeometry.IsNoetherian X] in
theorem vertex_map (f : X ⟶ X) [IsFinite f] [IsDominant f] (hr : MapsTo f R R) :
    MapsTo f (vertices R) (vertices R) := by
  intro z hz
  constructor
  · intro he
    exact hz.1 (IntegralFibers.incomparable f (genericPoint_specializes z)
      ((fixes_generic f).trans he.symm)).symm
  · intro h
    apply hz.2
    apply (f.finite_preimage h).subset
    rintro x ⟨hx,hz'⟩
    exact ⟨hr hx,specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hz').map f.continuous)⟩

variable {Y : Set X} (hy : IsClosed Y) (hp : genericPoint X ∉ Y)
include hy hp

theorem vertices_finite (dim : topologicalKrullDim X ≤ 2) : (vertices R ∩ Y).Finite := by
  obtain ⟨C,hfin,hcl,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hy
  let _ := hfin.to_subtype
  let g (c : C) := (hi c c.property).genericPoint
  apply (finite_range g).subset
  rintro x ⟨hx,hy'⟩
  obtain ⟨B,hb,hxB⟩ := he.le hy'
  let b : C := ⟨B,hb⟩
  have hg : IsGenericPoint (g b) B := (hi B hb).isGenericPoint_genericPoint (hcl B hb)
  have hn : g b ≠ genericPoint X := fun e =>
    hp (he.ge ⟨B,hb,e ▸ hg.mem⟩)
  exact ⟨b,surface_specialization dim (hg.specializes hxB) hn (vertex_not_closed R hx)⟩

def residual (R Y : Set X) :=
  {z ∈ R ∩ Y | ∀ y ∈ vertices R ∩ Y, z ∉ closure {y}}

theorem residual_finite : (residual R Y).Finite := by
  obtain ⟨C,hfin,hcl,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hy
  have hfin' : {B ∈ C | (R ∩ B).Finite}.Finite := hfin.subset (fun _ h => h.1)
  apply (hfin'.biUnion (t := fun B => R ∩ B) (fun _ h => h.2)).subset
  rintro z ⟨⟨hz,hzy⟩,havoid⟩
  obtain ⟨B,hb,hzB⟩ := he.le hzy
  have hg := (hi B hb).isGenericPoint_genericPoint (hcl B hb)
  have hmem := he.ge (show (hi B hb).genericPoint ∈ ⋃₀ C from ⟨B,hb,hg.mem⟩)
  have hn : (hi B hb).genericPoint ≠ genericPoint X := fun e => hp (e ▸ hmem)
  by_cases h : (R ∩ B).Finite
  · exact mem_iUnion₂.mpr ⟨B,⟨hb,h⟩,hz,hzB⟩
  · exact (havoid _ ⟨⟨hn,by rwa [hg.def]⟩,hmem⟩ (by rwa [hg.def])).elim

end DML.Graph
