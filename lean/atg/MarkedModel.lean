module

public import BoundaryTransport
public import TwoPlaces

/-! The boundary estimate holds on the very same smooth models
used to lift the dynamical maps. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}

theorem CurveModel.two_places {x : X} (c : CurveModel π x)
    {D : Set X} (hc : IsClosed D) (hx : x ∉ D)
    (hn : ¬ LogGeneral (incl x ≫ π) ((⇑(incl x)) ⁻¹' D)) :
    (⇑c.map ⁻¹' D).Finite ∧ (⇑c.map ⁻¹' D).ncard ≤ 2 ∧
      degree (canonical (c.map ≫ π)) + ((⇑c.map ⁻¹' D).ncard : ℤ) ≤ 0 := by
  have := c.smooth.smooth
  have : SmoothOfRelativeDimension 1 (c.map ≫ π) :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨c.smooth.smooth,c.smooth.rdim⟩
  have hcl := hc.preimage c.map.continuous
  have hne : ⇑c.map ⁻¹' D ≠ univ := by
    intro h
    have h' : c.map (genericPoint c.C) ∈ D := h.ge (mem_univ _)
    exact hx (c.generic ▸ h')
  have hs := Lang.curve_snc (c.map ≫ π) hcl hne
  apply Marked.two_marks _ (dim_curve c.smooth) hs hne
  intro hb
  apply hn
  have e : c.j ≫ incl x ≫ π = c.map ≫ π := (Category.assoc _ _ _).symm
  refine ⟨c.C,c.j,⟨inferInstance,by rw [e]; infer_instance,c.birat,?_⟩,?_⟩
  · rw [e]; exact hs
  · rw [e]; exact hb

namespace NormalizedChain

variable {f : X ⟶ X} (c : NormalizedChain π f) (D : Set X)

def places (i : ℕ) : Set (c.E i) := (⇑(c.ν i)) ⁻¹' D

def MarkedLow : Prop := ∀ i : ℕ, (c.places D i).Finite ∧ (c.places D i).ncard ≤ 2 ∧
    degree (canonical (c.base i)) + ((c.places D i).ncard : ℤ) ≤ 0

theorem marked_low (hc : IsClosed D) (hx : ∀ i, c.x i ∉ D)
    (hn : ∀ i, ¬ LogGeneral (incl (c.x i) ≫ π) ((⇑(incl (c.x i))) ⁻¹' D)) :
    c.MarkedLow D :=
  fun i => (c.curves i).two_places hc (hx i) (hn i)

theorem MarkedLow.low {c : NormalizedChain π f} {D : Set X}
    (h : c.MarkedLow D) : LowCanonical c := by
  intro i
  have hh := (h i).2.2
  exact ⟨canonical_floor (c.curves i).smooth,by omega⟩

end NormalizedChain
end DML.Ramification
