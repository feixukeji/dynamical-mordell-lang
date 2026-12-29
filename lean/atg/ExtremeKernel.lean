module

public import LinearTransport
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Module
open scoped Matrix

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem extreme_kernel {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (M : Mat K) (μ : K)
    (hμ : ∃ x : Triple K, x ≠ 0 ∧ M *ᵥ x = μ • x)
    (hd : Module.finrank K (Module.End.maxGenEigenspace M.toLin' μ) ≤ 1) :
    ∃ a : Fin 3 → K, a ≠ 0 ∧
      (∀ x : Triple K, (∑ i, a i * (M *ᵥ x) i) = μ * (∑ i, a i * x i)) ∧
      ∀ L : Submodule K (Triple K),
        (∀ ν : K, ν ≠ μ → Module.End.maxGenEigenspace M.toLin' ν ≤ L) →
        ∀ x : Triple K, (∑ i, a i * x i) = 0 → x ∈ L := by
  classical
  let f := M.toLin'
  let p := Module.End.maxGenEigenspace f μ
  let q := ⨆ ν : K, ⨆ (_ : ν ≠ μ), Module.End.maxGenEigenspace f ν
  have hdis : Disjoint p q := by
    have hh := (Module.End.independent_maxGenEigenspace f).disjoint_biSup
      (show μ ∉ ({μ}ᶜ : Set K) by simp)
    simpa [p,q] using hh
  have hsup : p ⊔ q = ⊤ := by
    apply top_unique
    rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
    apply iSup_le
    intro ν
    by_cases h : ν = μ
    · subst ν
      exact le_sup_left
    · exact (le_iSup_of_le ν (le_iSup (fun _ : ν ≠ μ => Module.End.maxGenEigenspace f ν) h)).trans le_sup_right
  have hc : IsCompl p q := IsCompl.of_eq hdis.eq_bot hsup
  obtain ⟨v,hv,hfv⟩ := hμ
  have hv' : v ∈ Module.End.eigenspace f μ := Module.End.mem_eigenspace_iff.mpr hfv
  have hvp : v ∈ p := Module.End.eigenspace_le_maxGenEigenspace hv'
  have hp0 : p ≠ ⊥ := fun h => hv (by simpa [h] using hvp)
  have hp1 : Module.finrank K p = 1 := by
    have hn : Module.finrank K p ≠ 0 := fun h => hp0 (Submodule.finrank_eq_zero.mp h)
    exact Nat.le_antisymm hd (Nat.one_le_iff_ne_zero.mpr hn)
  have heig : Module.End.eigenspace f μ = p := by
    apply Submodule.eq_of_le_of_finrank_le Module.End.eigenspace_le_maxGenEigenspace
    have hn : Module.finrank K ↥(Module.End.eigenspace f μ) ≠ 0 := by
      intro hn
      have he := Submodule.finrank_eq_zero.mp hn
      exact hv (by simpa [he] using hv')
    change Module.finrank K p ≤ _
    rw [hp1]
    exact Nat.one_le_iff_ne_zero.mpr hn
  have hqf : q ≤ q.comap f := by
    apply iSup_le
    intro ν
    apply iSup_le
    intro hν x hx
    have hh := Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) ν hx
    exact (show Module.End.maxGenEigenspace f ν ≤ q from
      le_iSup_of_le ν (le_iSup (fun _ : ν ≠ μ => Module.End.maxGenEigenspace f ν) hν)) hh
  let e : p ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by simp [hp1])
  let ℓ : Triple K →ₗ[K] K := e.toLinearMap.comp (p.projectionOnto q hc)
  have hker (x : Triple K) : ℓ x = 0 ↔ x ∈ q := by
    change e ((p.projectionOnto q hc) x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective, Submodule.projectionOnto_apply_eq_zero_iff]
  have heig' (x : Triple K) : ℓ (f x) = μ * ℓ x := by
    obtain ⟨y,hy,z,hz,hx⟩ := Submodule.mem_sup.mp
      (show x ∈ p ⊔ q by rw [hsup]; trivial)
    have hy' : f y = μ • y := Module.End.mem_eigenspace_iff.mp (heig.symm ▸ hy)
    have hz' : ℓ (f z) = 0 := (hker _).mpr (hqf hz)
    rw [← hx, map_add, hy']
    simp only [map_add, map_smul, hz', (hker _).mpr hz, add_zero, smul_eq_mul]
  let a : Fin 3 → K := fun i => ℓ (Pi.single i 1)
  have hval (x : Triple K) : (∑ i, a i * x i) = ℓ x := by
    have hx : (∑ i, x i • Pi.single i (1:K)) = x := by
      ext j
      simp [Pi.single_apply, mul_ite]
    calc
      _ = ℓ (∑ i, x i • Pi.single i (1:K)) := by
        simp [a, map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = _ := congrArg ℓ hx
  have ha : a ≠ 0 := by
    intro ha
    have hh : ℓ v = 0 := by rw [← hval, ha]; simp
    have hvq : v ∈ q := (hker _).mp hh
    have hvb : v ∈ (⊥ : Submodule K (Triple K)) := hdis.le_bot ⟨hvp,hvq⟩
    exact hv (by simpa using hvb)
  refine ⟨a,ha,?_,?_⟩
  · intro x
    rw [hval, hval]
    exact heig' x
  · intro L hL x hx
    apply (show q ≤ L from iSup_le fun ν => iSup_le fun hν => hL ν hν)
    exact (hker _).mp (by rwa [← hval])

end DML.ProjectivePlane
