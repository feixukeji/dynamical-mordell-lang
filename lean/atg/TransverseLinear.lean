import MovingFibre
import CrossingFibre

/-! At a singleton fibre of nonzero differential, every equation
transverse to the image line pulls back to a unit multiple of
the source line equation, modulo terms of order at least two. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Extension Function
variable [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))

omit [IsFinite f] [IsDominant f] [IsAlgClosed K] [CharZero K] in
theorem pull_line_range {m : Line K} (hl : (⇑f) ⁻¹' m.carrier = l.carrier) :
    range (l.incl ≫ f) ⊆ m.carrier := by
  rintro _ ⟨z,rfl⟩
  exact hl.ge (mem_range_self z)

include hf hp in
theorem transverse_linear (hs : Sole f p) (hn : ¬ FullAt f p)
    {m r : Line K} (hl : (⇑f) ⁻¹' m.carrier = l.carrier)
    (hpl : p ∈ l.carrier) (hr : f p ∈ r.carrier) (hne : m.carrier ≠ r.carrier)
    {s t : (space K).Raw} (h₁ : (hyperplane K).Reg s) (h₂ : (hyperplane K).Reg t)
    (e₁ : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (e₂ : ∀ z, ¬ IsUnit (t z) ↔ z ∈ r.carrier) :
    ∃ a : (space K).Os p, IsUnit a ∧
      f.rawMap t p - s p * a ∈ maximalIdeal ((space K).Os p)^2 := by
  have hd : 1 < (2:ℕ) := by decide
  let M := maximalIdeal ((space K).Os p)
  obtain ⟨v,hv,ev⟩ := m.equation
  have hstep := moving_boundary_power hf hd hp l m hl hs.1 h₁ hv e₁ ev
  have hsm : s p ∈ M := mem_nonunits_iff.mpr ((e₁ _).mpr hpl)
  have hvm : f.rawMap v p ∈ M^2 :=
    (Ideal.span_singleton_le_iff_mem _).mp (by
      rw [Ideal.span_singleton_eq_span_singleton.mpr hstep]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hsm 2))
  have htm : f.rawMap t p ∉ M^2 := by
    intro ht
    apply hn
    rw [full_fibre_iff,fibreIdeal,line_pair_germs m r hne (image_closed f hs.1) (hl.ge hpl)
      hr hv h₂ ev e₂,Ideal.map_sup,Ideal.map_span,Ideal.map_span,image_singleton,image_singleton]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hvm)
      ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  have hi : f.rawMap t p ∈ fibreIdeal f p :=
    Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr ((e₂ _).mpr hr))
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp
    (moving_fibre_mod_line f hf hd hp hs.1 hs.2 l m hpl (pull_line_range hl) h₁ e₁ hi)
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hc
  refine ⟨a,?_,by rw [← he,add_sub_cancel_right]; exact hb⟩
  by_contra hna
  have hprod : s p*a ∈ M^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hsm (mem_nonunits_iff.mpr hna)
  exact htm (he ▸ (M^2).add_mem hb hprod)

end DML.ProjectivePlane
