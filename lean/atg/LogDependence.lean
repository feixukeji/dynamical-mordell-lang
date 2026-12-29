module

public import OAI.NumberTheory.Transcendence.Fields.Kaehler
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! A qualitative unit-equation argument on a curve. If the logarithmic
derivatives lie in a single constant line, a scalar multiple of the
derivation has all terms as eigenvectors. A linear relation forces
a repeated eigenvalue and hence a constant ratio. -/
@[expose] public noncomputable section
namespace DML.LogCurve
open OAI.NumberTheory.Transcendence Set Function
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem constants_of_relative_trdeg (tr : Algebra.trdeg k L = 1)
    (E : IntermediateField k L) (h : ¬ Algebra.IsAlgebraic E L) : Algebra.IsAlgebraic k E := by
  have hr : 1 ≤ Algebra.trdeg E L :=
    Cardinal.one_le_iff_ne_zero.mpr (mt trdeg_eq_zero_iff.mp h)
  apply trdeg_eq_zero_iff.mp
  by_contra hn
  have hs := Cardinal.one_le_iff_ne_zero.mpr hn
  have ht := add_le_add hs hr
  rw [trdeg_add_eq,tr,one_add_one_eq_two] at ht
  norm_num at ht

theorem dlog_eigen {d : Derivation k L L} {x t : L} (hx : x ≠ 0) (ht : t ≠ 0)
    {r : k} (he : d x / x = algebraMap k L r * t) :
    Module.End.HasEigenvector (t⁻¹ • d.toLinearMap : Module.End k L) r x := by
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,hx⟩
  change t⁻¹ * d x = r • x
  rw [Algebra.smul_def,(div_eq_iff hx).mp he]
  field_simp

theorem constant_ratio {ι : Type} [Fintype ι] [Nonempty ι]
    (d : Derivation k L L) (ker : ∀ x, d x = 0 → ∃ r : k, algebraMap k L r = x)
    (t : L) (ht : t ≠ 0) (u : ι → L) (hu : ∀ i, u i ≠ 0)
    (line : ∀ i, ∃ r : k, d (u i) / u i = algebraMap k L r * t)
    (a : ι → k) (ha : ∀ i, a i ≠ 0) (sum : ∑ i, a i • u i = 0) :
    ∃ i j, i ≠ j ∧ ∃ r : k, u i = algebraMap k L r * u j := by
  choose μ hμ using line
  have hn : ¬ Injective μ := by
    intro hi
    have h := Module.End.eigenvectors_linearIndependent'
      (t⁻¹ • d.toLinearMap : Module.End k L) μ hi u (fun i => dlog_eigen (hu i) ht (hμ i))
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ha i (Fintype.linearIndependent_iff.mp h a sum i)
  unfold Injective at hn
  push Not at hn
  obtain ⟨i,j,he,hij⟩ := hn
  have hz : d (u i / u j) = 0 := by
    rw [d.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      (div_eq_iff (hu i)).mp (hμ i),(div_eq_iff (hu j)).mp (hμ j),he]
    ring
  obtain ⟨r,hr⟩ := ker _ hz
  exact ⟨i,j,hij,r,(div_eq_iff (hu j)).mp hr.symm⟩

end DML.LogCurve
