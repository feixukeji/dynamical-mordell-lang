module
public import VolumeDerivative
public import HorizontalDegree
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Difference

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem radial_derivation {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (p : space K) (hp : IsClosed {p}) (X Y : (space K).Os p)
    (hxy : maximalIdeal ((space K).Os p) = Ideal.span {X} ⊔ Ideal.span {Y}) :
    ∃ D : (space K).Os p → (space K).Os p,
      Leibniz D ∧ (∀ c : K, D ((base K).spOs p c) = 0) ∧ D X = X ∧ D Y = Y := by
  classical
  have := integral K
  have h := rank_two (base K) (surface K)
  have := h.smooth
  have := (base K).isRegularLocalRing p
  let R := (space K).Os p
  have hd := (base K).rdim_eq p
  rw [h.rdim, height_zero_of_closed hp, zero_add, Scheme.coheight_of_regular] at hd
  have hd' : embeddingDim R = 2 := by
    exact_mod_cast hd.symm
  have hX : X ∈ maximalIdeal R := by
    change X ∈ maximalIdeal ((space K).Os p)
    rw [hxy]
    exact (show Ideal.span {X} ≤ Ideal.span {X} ⊔ Ideal.span {Y} from le_sup_left)
      (Ideal.subset_span (mem_singleton _))
  have hY : Y ∈ maximalIdeal R := by
    change Y ∈ maximalIdeal ((space K).Os p)
    rw [hxy]
    exact (show Ideal.span {Y} ≤ Ideal.span {X} ⊔ Ideal.span {Y} from le_sup_right)
      (Ideal.subset_span (mem_singleton _))
  let z : Fin 2 → maximalIdeal R := ![⟨X,hX⟩, ⟨Y,hY⟩]
  have hz : Ideal.span (Set.range fun i => (z i).val) = maximalIdeal R := by
    apply le_antisymm
    · exact Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (z i).property)
    · change maximalIdeal ((space K).Os p) ≤ _
      refine hxy.le.trans (sup_le ?_ ?_)
      · apply Ideal.span_le.mpr
        intro x hx
        rw [mem_singleton_iff] at hx
        subst x
        exact Ideal.subset_span ⟨0,rfl⟩
      · apply Ideal.span_le.mpr
        intro x hx
        rw [mem_singleton_iff] at hx
        subst x
        exact Ideal.subset_span ⟨1,rfl⟩
  have htop : Submodule.span (ResidueField R) (Set.range fun i => jet R (z i)) = ⊤ := by
    rw [← Ideal.cotangentImage_span_range, hz]
    apply top_unique
    intro t _
    obtain ⟨r,rfl⟩ := (maximalIdeal R).toCotangent_surjective t
    exact Ideal.mem_cotangentImage.mpr ⟨r,r.property,rfl⟩
  have hi : LinearIndependent (ResidueField R) (fun i => jet R (z i)) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
    simpa [embeddingDim] using hd'.symm
  have hc0 := ((base K).smoothAt p).coord_iff_jet z |>.mpr hi
  have hc := hc0.chart (show (base K).rdim p ≤ Nat.card (Fin 2) by rw [h.rdim]; simp)
  have hfc := (Sp.chart_iff.mp hc).2
  rw [(base K).pt_ptOs_sp, Sp.toRingHom_pt] at hfc
  let f := (base K).spOs p
  let Z : Fin 2 → R := fun i => (z i).val
  have hchart : f.FormalChart Z := hfc
  let d0 := f.partDeriv Z 0
  let d1 := f.partDeriv Z 1
  let D : R → R := fun t => X * d0 t + Y * d1 t
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a b
      change X * d0 (a + b) + Y * d1 (a + b) = _
      simp only [map_add]
      dsimp [D]
      ring
    · intro a b
      change X * d0 (a*b) + Y * d1 (a*b) = _
      rw [d0.leibniz, d1.leibniz]
      dsimp [D]
      ring
  · intro c
    change X * d0 (f c) + Y * d1 (f c) = 0
    rw [d0.base, d1.base, mul_zero, mul_zero, add_zero]
  · change X * d0 (Z 0) + Y * d1 (Z 0) = X
    rw [show d0 (Z 0) = _ from hchart.partDeriv_coord 0 0,
      show d1 (Z 0) = _ from hchart.partDeriv_coord 1 0]
    simp
  · change X * d0 (Z 1) + Y * d1 (Z 1) = Y
    rw [show d0 (Z 1) = _ from hchart.partDeriv_coord 0 1,
      show d1 (Z 1) = _ from hchart.partDeriv_coord 1 1]
    simp

end DML.ProjectivePlane
