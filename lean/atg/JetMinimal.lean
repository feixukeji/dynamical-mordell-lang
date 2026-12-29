module

public import StrictLift
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DML.Eigen

private theorem triangleExp_inj (k : ℕ) : Function.Injective (triangleExponent (k := k)) := by
  intro ⟨i,j⟩ ⟨i',j'⟩ h
  have hi : i = i' := Fin.ext (by
    have hh := DFunLike.congr_fun h (0 : Fin 2)
    simpa [triangleExponent, Finsupp.single_apply] using hh)
  subst i'
  have hj : j = j' := Fin.ext (by
    have hh := DFunLike.congr_fun h (1 : Fin 2)
    simpa [triangleExponent, Finsupp.single_apply] using hh)
  subst j'
  rfl

theorem jet_assemble (K : Type) [Field K] (k : ℕ) (p : Triangle k → K) :
    jet K k (assemble K k p) = p := by
  classical
  ext t
  change (assemble K k p).coeff (triangleExponent t) = p t
  change (∑ s : Triangle k, MvPolynomial.monomial (triangleExponent s) (p s)).coeff
    (triangleExponent t) = p t
  rw [MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_monomial, (triangleExp_inj k).eq_iff]

private theorem exists_nonzero_jet {K : Type} [Field K] (P : Poly K) (hp : P ≠ 0) :
    ∃ n : ℕ, jet K (n+1) P ≠ 0 := by
  classical
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hp
  let n := m 0 + m 1
  have h0 : m 0 < n+1 := by dsimp [n]; omega
  have h1 : m 1 < n+1 - m 0 := by dsimp [n]; omega
  let t : Triangle (n+1) := ⟨⟨m 0,h0⟩,⟨m 1,h1⟩⟩
  have he : triangleExponent t = m := by
    ext i
    fin_cases i <;> simp [triangleExponent,t,Finsupp.add_apply]
  refine ⟨n, fun h => ?_⟩
  have hh := congrFun h t
  change P.coeff (triangleExponent t) = 0 at hh
  exact (MvPolynomial.mem_support_iff.mp hm) (he ▸ hh)

theorem minimum_jet {K : Type} [Field K] (S : Set (Poly K)) (h : ∃ P ∈ S, P ≠ 0) :
    ∃ r : ℕ, (∀ P ∈ S, jet K r P = 0) ∧ ∃ P ∈ S, jet K (r+1) P ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ P ∈ S, jet K (n+1) P ≠ 0 := by
    obtain ⟨P,hP,hp⟩ := h
    obtain ⟨n,hn⟩ := exists_nonzero_jet P hp
    exact ⟨n,P,hP,hn⟩
  let r := Nat.find hex
  refine ⟨r,?_,Nat.find_spec hex⟩
  intro P hP
  by_cases hr : r = 0
  · rw [hr]
    ext t
    exact Fin.elim0 t.1
  · have hh := Nat.find_min hex (show r-1 < Nat.find hex by change r-1 < r; omega)
    by_contra hn
    apply hh
    exact ⟨P,hP,by rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr)]⟩

theorem poly_kernel_nonzero {K U : Type} [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (L : Poly K →ₗ[K] U) :
    ∃ P : Poly K, P ≠ 0 ∧ L P = 0 := by
  classical
  by_contra! h
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun P hp => by
    by_contra hn
    exact (h P hn) hp
  let n := Module.finrank K U
  let k := 2*n+2
  have hj : Function.Injective (L.comp (assemble K k)) := hi.comp (assemble_injective K k)
  have hh := LinearMap.finrank_le_finrank_of_injective hj
  rw [Module.finrank_pi] at hh
  have hc := triangle_card k
  have hh' : Fintype.card (Triangle k) ≤ n := hh
  dsimp [k] at hc hh'
  nlinarith

end DML.Eigen
