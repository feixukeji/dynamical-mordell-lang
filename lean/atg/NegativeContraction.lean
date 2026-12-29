import NegativeCurvePeriod
import ContractReturn
import ContractionOpenTransfer

/-! Once a negative curve has a contraction to a smooth closed
point, an iterate descends and field DML lifts back. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
variable [GeometricallyIntegral π] (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) (hdeg : 1 < coverDegree f)
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (ρ : Y ⟶ Sp K) [IsProjective ρ] [Smooth ρ] [GeometricallyIntegral ρ]
    (dy : topologicalKrullDim Y = 2)
    (s : X ⟶ Y) [IsProper s] (hs : s ≫ ρ = π) (hb : Birat s)
    {x : X} (hx : x ∈ NegativePrime X) {p : Y} (hc : IsClosed {p})
    (hD : (⇑s) ⁻¹' {p} = closure {x})
    (hiso : ∀ z, z ∉ closure {x} → s z ∈ isoLocus s)

include π dim f hf hdeg ρ dy hs hb hx hc hD hiso

theorem negative_contraction :
    ∃ n : ℕ, 0<n ∧ (⇑(morphismIterate f n)) ⁻¹' {x} = {x} ∧ ∃ g : Y ⟶ Y, g ≫ ρ = ρ ∧
      morphismIterate f n ≫ s = s ≫ g ∧ IsFinite g ∧ IsDominant g ∧
      (⇑g) ⁻¹' {p} = {p} ∧
      ∀ hg : g ≫ ρ = ρ, FieldDML ρ g hg → FieldDML π f hf := by
  obtain ⟨n,hn,hret,hinv⟩ := negative_return π dim f hf hdeg hx
  have := IsProjective.isProper π
  have := IsProjective.isQuasiProjective π
  let F := morphismIterate f n
  have hF : F ≫ π = π := iterate_over f π hf n
  have hu (z : X) (hz : z ∉ closure {x}) : (⇑s) ⁻¹' {s z} = {z} :=
    DML.Extension.fibre_singleton_of_isoLocus s z (hiso z hz)
  obtain ⟨g,hg,hcomm⟩ := contract_return π ρ s hs hb (normal_of_smooth ρ) hc hD hu F hF
    (fun _ hz => hinv.ge hz)
  have := hb.isDominant
  have := iterate_dominant f n
  have hgs : IsDominant (F ≫ s) := inferInstance
  have : IsDominant (s ≫ g) := hcomm ▸ hgs
  have hgD : IsDominant g := IsDominant.of_comp s g
  have hgfin : IsFinite g := DML.projective_finite ρ dy.le g hg
  have hp' : closure {x} ≠ (univ : Set X) := by
    intro h
    have hxe : x = genericPoint X := (show IsGenericPoint x univ from h).eq (genericPoint_spec X)
    have hheight := generic_height dim
    rw [← hxe,hx.1] at hheight
    exact (by decide : (1:ℕ∞) ≠ 2) hheight
  have hsf := surjective_of_isDominant_of_isClosed_range s s.isClosedMap.isClosed_range
  have hgp : (⇑g) ⁻¹' {p} = {p} := by
    ext y
    obtain ⟨z,rfl⟩ := hsf.surj y
    change g (s z) = p ↔ s z = p
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
    exact ⟨fun he => hD.ge (hinv.le (hD.le he)),
      fun he => hD.ge (hinv.ge (hD.le he))⟩
  refine ⟨n,hn,hret,g,hg,hcomm.symm,hgfin,hgD,hgp,fun hg' hdml => ?_⟩
  exact FieldDML.of_iterate π f hf hn
    (DML.Extension.contraction_field_dml_open π ρ dim.le s hs F g hF hg' hcomm.symm
      (closure {x}) isClosed_closure hp' hinv hiso hdml)

end DML.Ramification
