module

public import RadialQuotient
public import RadialChainRule
public import RadialPrime

/-! A ramified prime must lie over a linear prime if the affine
family of pulled-back linear forms splits into radial factors. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open IsLocalRing DML.Ramification

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R]

namespace Radial
variable {ι : K →+* R} {x y : R} {D : R → R} (r : Radial ι x y D)
variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [CharZero K] (φ : R →+* R) [IsLocalHom φ] (hφ : ∀ c, φ (ι c) = ι c)
    (hc : ∀ q, Prime q → q ∣ φ x → q ∣ φ y → False)
    (hne : ∀ c : K, φ x + ι c * φ y ≠ 0)
    (hf : ∀ (c : K) (q : R), Prime q → q ∣ φ x + ι c * φ y →
      ∃ w, D w = w ∧ w ∉ maximalIdeal R ^ 2 ∧ q ∣ w)
include r hφ hc hne hf

theorem intertwine : ∃ a : R, IsUnit a ∧ ∀ z, D (φ z) = φ (D z) * a := by
  have h₀ : φ x ≠ 0 := by simpa using hne 0
  have hx : φ x ∈ maximalIdeal R := show x ∈ (maximalIdeal R).comap φ by
    rw [maximalIdeal_comap]; exact r.xm
  have hy : φ y ∈ maximalIdeal R := show y ∈ (maximalIdeal R).comap φ by
    rw [maximalIdeal_comap]; exact r.ym
  obtain ⟨a,ha,hu⟩ := r.log_unit _ h₀ (mem_nonunits_iff.mp hx)
    (fun q hq hd => hf 0 q hq (by simpa using hd))
  have he := r.proportional (φ x) (φ y) hc
    (fun c => mem_nonunits_iff.mp (add_mem hx (Ideal.mul_mem_left _ _ hy))) hne
    (fun c => by
      obtain ⟨_,b,hb,_⟩ := r.log_count _ (hne c) (hf c)
      exact ⟨b,hb⟩)
  refine ⟨a,hu,r.chain φ hφ a ha ?_⟩
  apply mul_left_cancel₀ h₀
  rw [← he,ha,mul_assoc,mul_comm a]

theorem image_line [IsAlgClosed K] (I : Ideal R) [I.IsPrime]
    (hn : I.comap φ ≠ ⊥) (hr : ∀ z, φ z ∈ I → D (φ z) ∈ I) :
    ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ φ (ι α * x + ι β * y) ∈ I := by
  obtain ⟨a,ha,he⟩ := r.intertwine φ hφ hc hne hf
  apply r.prime_line (I.comap φ) hn
  intro z hz
  have h := hr z hz
  rw [he,mul_comm] at h
  exact (I.unit_mul_mem_iff_mem ha).mp h

end Radial

end DML.ProjectivePlane
