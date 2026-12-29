module

public import FiniteExceptional

/-! A section with maximal order at a point cannot have another zero unless it is zero. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] (w : C ⟶ Sp K) [IsProjective w]
    (hw : SmoothN w 1)

omit [IsAlgClosed K] [IsProjective w] in
include hw in
private theorem fullZero_dim : topologicalKrullDim C = 1 := by
  have := hw.smooth
  have h := w.rdim_eq_dim (genericPoint C)
  rw [hw.rdim] at h
  exact_mod_cast h.symm

omit [IsAlgClosed K] [AlgebraicGeometry.IsIntegral C] [IsProjective w] in
include hw in
private theorem fullZero_length {t : C.Raw} {z : C} (hz : IsClosed {z})
    (n : ℕ) (ht : t z ∈ (maximalIdeal (C.Os z))^n) :
    (n : ℕ∞) ≤ vanishing t z := by
  have := hw.smooth
  have := w.isRegularLocalRing z
  have := w.isDomain_os z
  have h := w.rdim_eq z
  rw [hw.rdim, height_zero_of_closed hz, zero_add, Scheme.coheight_of_regular] at h
  have := dvr_of_embedding_dim (C.Os z) (Nat.cast_injective (R := ℕ∞) h.symm)
  rw [← IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (C.Os z),
    vanishing, Module.length_quotient, Module.length_quotient]
  exact Order.coheight_anti ((Ideal.span_singleton_le_iff_mem _).mpr ht)

include hw in
/-- A section of degree \(d\) cannot vanish to order \(d\) at one closed point
and also vanish at a distinct point. -/
theorem section_zero_of_order_and_nonunit (L : C.Line) (d : ℕ)
    (hdeg : degree L = (d : ℤ)) {t : C.Raw} (ht : L.Reg t)
    {z z' : C} (hz : IsClosed {z}) (hne : z' ≠ z)
    (hord : t z ∈ (maximalIdeal (C.Os z))^d) (hunit : ¬ IsUnit (t z')) :
    t = 0 := by
  classical
  by_contra hzero
  have hf := finiteZeros w (fullZero_dim w hw).le ht hzero
  have he := degree_eq_zeros w (fullZero_dim w hw) ht hzero
  rw [hdeg] at he
  have hl : d ≤ (vanishing t z).toNat := by
    have hh := fullZero_length w hw hz d hord
    exact_mod_cast (show (d : ℕ∞) ≤ vanishing t z from hh) |> fun hh' =>
      ENat.toNat_le_toNat hh' (hf.length z).ne
  have hl' : 0 < (vanishing t z').toNat :=
    ENat.toNat_pos (mt (vanishing_eq_zero z').mp hunit) (hf.length z').ne
  have hp : (vanishing t z).toNat + (vanishing t z').toNat ≤ zeros t := by
    let A := insert z (insert z' hf.finite.toFinset)
    have hs : Function.support (fun x => (vanishing t x).toNat) ⊆ (A : Set C) := by
      intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hf.finite.mem_toFinset.mpr (fun he => hx (congrArg ENat.toNat he))))
    change _ ≤ ∑ᶠ x : C, (vanishing t x).toNat
    rw [finsum_eq_sum_of_support_subset _ hs]
    rw [← Finset.sum_pair (f := fun x => (vanishing t x).toNat) hne.symm]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    · intros
      exact Nat.zero_le _
  have he' : zeros t = d := by exact_mod_cast he.symm
  omega

end DML.Ramification
