import StrictMultiplicity

/-! Reduce the quotient t^d / s in the normalization at a closed branch. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

omit [CharZero K] in
theorem residue_unique {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] (p : X)
    (hc : IsClosed {p}) (α β : X.Os p →+* K) [IsLocalHom α] [IsLocalHom β]
    (hα : ∀ k, α (π.spOs p k) = k) (hβ : ∀ k, β (π.spOs p k) = k) :
    α = β := by
  ext r
  obtain ⟨k,h⟩ := residue_lifts π p hc r
  have aux (γ : X.Os p →+* K) [IsLocalHom γ] (hγ : ∀ k, γ (π.spOs p k) = k) :
      γ r = k := by
    have hc' : γ (r-π.spOs p k) ∈ maximalIdeal K := by
      change r-π.spOs p k ∈ Ideal.comap γ (maximalIdeal K)
      rwa [maximalIdeal_comap]
    have he := not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr (mem_nonunits_iff.mp hc'))
    rwa [map_sub,hγ,sub_eq_zero] at he
  exact (aux α hα).trans (aux β hβ).symm

def BranchValue {C : Scheme.{0}} (ν : C ⟶ space K) (s t : (space K).Raw)
    (d : ℕ) (z : C) (x : K) : Prop :=
  ∃ (r : C.Os z) (σ : C.Os z →+* K), IsLocalHom σ ∧ (∀ k, σ ((ν ≫ base K).spOs z k) = k) ∧
    (ν.rawMap t z)^d = ν.rawMap s z * r ∧ σ r = x

omit [IsAlgClosed K] [CharZero K] in
theorem BranchValue.assoc {C : Scheme.{0}} {ν : C ⟶ space K} {s t : (space K).Raw}
    {d : ℕ} {z : C} {x : K} (h : BranchValue ν s t d z x) (hn : x ≠ 0) :
    Associated (ν.rawMap s z) ((ν.rawMap t z)^d) := by
  obtain ⟨r,σ,_,_,he,rfl⟩ := h
  have hu := IsUnit.of_map σ r (isUnit_iff_ne_zero.mpr hn)
  exact ⟨hu.unit,he.symm⟩

omit [CharZero K] in
theorem BranchValue.unique {C : Scheme.{0}} {ν : C ⟶ space K} {s t : (space K).Raw}
    [IsProjective (ν ≫ base K)] {d : ℕ} {z : C} [IsDomain (C.Os z)]
    (hz : IsClosed {z}) (hn : ν.rawMap s z ≠ 0) {x y : K}
    (h : BranchValue ν s t d z x) (h' : BranchValue ν s t d z y) : x = y := by
  obtain ⟨r,σ,_,hσ,he,rfl⟩ := h
  obtain ⟨r',σ',_,hσ',he',rfl⟩ := h'
  rw [mul_left_cancel₀ hn (he.symm.trans he'),residue_unique _ _ hz σ σ' hσ hσ']

end DML.ProjectivePlane
