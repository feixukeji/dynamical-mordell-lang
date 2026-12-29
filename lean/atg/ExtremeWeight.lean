module
public import ShiftDirection
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open Matrix Set
open scoped Matrix

set_option backward.isDefEq.respectTransparency false in
theorem extreme_weight {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (M : Mat K) (h : ∀ a : K, (shift M a)^3 ≠ 0) :
    ∃ (w : K →ₗ[ℚ] ℚ) (μ : K),
      (∃ x : Triple K, x ≠ 0 ∧ M *ᵥ x = μ • x) ∧
      (∀ ν : K, (∃ x : Triple K, x ≠ 0 ∧ M *ᵥ x = ν • x) → ν ≠ μ → w ν < w μ) ∧
      Module.finrank K (Module.End.maxGenEigenspace M.toLin' μ) ≤ 1 := by
  classical
  let E : Set K := {μ | ∃ x : Triple K, x ≠ 0 ∧ M *ᵥ x = μ • x}
  obtain ⟨hE, _⟩ := eigenvalues_finite_card M
  change E.Finite at hE
  have hM : M^3 ≠ 0 := by simpa [shift] using h 0
  obtain ⟨μ, _, x, hx, hμ⟩ := nonzero_eigenvalue M hM
  have hμE : μ ∈ E := ⟨x,hx,hμ⟩
  obtain ⟨ν, hν, y, hy, hνy⟩ := nonzero_eigenvalue (shift M μ) (h μ)
  have hνE : ν+μ ∈ E := by
    refine ⟨y,hy,?_⟩
    have hh : M *ᵥ y - μ • y = ν • y := by
      simpa [shift, Matrix.sub_mulVec, Matrix.smul_mulVec] using hνy
    rw [add_smul]
    exact sub_eq_iff_eq_add.mp hh
  have hdiff : ν+μ ≠ μ := by simpa using hν
  let _ := hE.to_subtype
  let J := {p : E × E // p.1 ≠ p.2}
  let _ : Fintype J := Fintype.ofFinite J
  let l (p : J) : Module.Dual ℚ (Module.Dual ℚ K) :=
    (Module.Dual.eval ℚ K) (p.val.1.val - p.val.2.val)
  have hl (p : J) : ∃ w : Module.Dual ℚ K, l p w ≠ 0 := by
    have hp : p.val.1.val - p.val.2.val ≠ 0 := sub_ne_zero.mpr
      (fun he => p.property (Subtype.ext he))
    obtain ⟨w,hw⟩ := Module.Projective.exists_dual_eq_one ℚ hp
    exact ⟨w, by change w _ ≠ 0; rw [hw]; exact one_ne_zero⟩
  obtain ⟨w, hw⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists l hl
  have hw' {a b : K} (ha : a ∈ E) (hb : b ∈ E) (hne : a ≠ b) : w a ≠ w b := by
    have hh := hw (⟨(⟨a,ha⟩,⟨b,hb⟩), fun he => hne (congrArg Subtype.val he)⟩ : J)
    change w (a-b) ≠ 0 at hh
    exact sub_ne_zero.mp (by rwa [← map_sub])
  have hEn : hE.toFinset.Nonempty := hE.toFinset_nonempty.mpr ⟨μ,hμE⟩
  obtain ⟨u,hu,hu'⟩ := hE.toFinset.exists_max_image w hEn
  obtain ⟨v,hv,hv'⟩ := hE.toFinset.exists_min_image w hEn
  have huE : u ∈ E := hE.mem_toFinset.mp hu
  have hvE : v ∈ E := hE.mem_toFinset.mp hv
  have huv : u ≠ v := by
    intro he
    have he' (a : K) (ha : a ∈ E) : w a = w u := by
      have h1 := hu' a (hE.mem_toFinset.mpr ha)
      have h2 := hv' a (hE.mem_toFinset.mpr ha)
      rw [he] at h1
      exact (le_antisymm h1 h2).trans (congrArg w he).symm
    exact hdiff (by
      by_contra hn
      exact hw' hνE hμE hn ((he' _ hνE).trans (he' _ hμE).symm))
  let A : Module.End K (Triple K) := M.toLin'
  have hdj : Disjoint (Module.End.maxGenEigenspace A u) (Module.End.maxGenEigenspace A v) :=
    (Module.End.independent_maxGenEigenspace A).pairwiseDisjoint huv
  have hdim : Module.finrank K ↥(Module.End.maxGenEigenspace A u) +
      Module.finrank K ↥(Module.End.maxGenEigenspace A v) ≤ 3 := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq
      (Module.End.maxGenEigenspace A u) (Module.End.maxGenEigenspace A v)
    rw [hdj.eq_bot] at hh
    have hle := (Module.End.maxGenEigenspace A u ⊔ Module.End.maxGenEigenspace A v).finrank_le
    rw [Module.finrank_pi, Fintype.card_fin] at hle
    simp only [finrank_bot, add_zero] at hh
    omega
  by_cases hsmall : Module.finrank K ↥(Module.End.maxGenEigenspace A u) ≤ 1
  · refine ⟨w,u,huE,?_,hsmall⟩
    intro a ha hne
    exact lt_of_le_of_ne (hu' a (hE.mem_toFinset.mpr ha)) (hw' ha huE hne)
  · have hsmall' : Module.finrank K ↥(Module.End.maxGenEigenspace A v) ≤ 1 := by omega
    refine ⟨-w,v,hvE,?_,hsmall'⟩
    intro a ha hne
    change -(w a) < -(w v)
    exact neg_lt_neg (lt_of_le_of_ne (hv' a (hE.mem_toFinset.mpr ha)) (hw' hvE ha hne.symm))

end DML.ProjectivePlane
