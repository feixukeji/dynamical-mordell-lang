module

public import TangentKernel
public import StalkCoefficients

/-! In three homogeneous coordinates a nonzero square-zero differential
admits a linear equation through the point whose pullback vanishes to
second order. Work in the stalk with a retraction to the ground field. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R]
    (ι : K →+* R) (σ : R →+* K) [IsLocalHom σ] (hι : ∀ a, σ (ι a) = a)

include hι in
theorem subtract_constant (x : R) : x - ι (σ x) ∈ maximalIdeal R := by
  rw [← maximalIdeal_comap σ]
  change σ (x - ι (σ x)) ∈ maximalIdeal K
  rw [map_sub,hι,sub_self]
  exact zero_mem _

variable [IsNoetherianRing R] (φ : R →+* R) (hres : ∀ x, φ x - x ∈ maximalIdeal R)
    (hd : embeddingDim R = 2) (hs : ∀ x ∈ maximalIdeal R, φ (φ x) ∈ maximalIdeal R^2)
    {u : R} (hu : u ∈ maximalIdeal R) (hne : φ u ∉ maximalIdeal R^2)
include hι hres hd hs hu hne

theorem first_jet_scalar (x : R) :
    ∃ b : K, φ x - φ (ι (σ x)) - φ (ι b) * φ u ∈ maximalIdeal R^2 := by
  have ht := subtract_constant ι σ hι x
  obtain ⟨r,hr⟩ := kernel_scalar φ hres hd hs hu hne
    (maps_max φ hres _ ht) (hs _ ht)
  refine ⟨σ r,?_⟩
  have h₁ : r - φ (ι (σ r)) ∈ maximalIdeal R := by
    simpa only [sub_sub_sub_cancel_right] using
      sub_mem (subtract_constant ι σ hι r) (hres (ι (σ r)))
  have h₂ := Ideal.mul_mem_mul h₁ (maps_max φ hres _ hu)
  rw [← pow_two] at h₂
  rw [map_sub] at hr
  rw [show φ x - φ (ι (σ x)) - φ (ι (σ r)) * φ u =
    (φ x - φ (ι (σ x)) - r * φ u) + (r - φ (ι (σ r))) * φ u by ring]
  exact add_mem hr h₂

theorem kernel_combination (a : Fin 3 → R) :
    ∃ c : Fin 3 → K, c ≠ 0 ∧ (∑ i, ι (c i) * a i) ∈ maximalIdeal R ∧
      φ (∑ i, ι (c i) * a i) ∈ maximalIdeal R^2 := by
  choose b hb using fun i => first_jet_scalar ι σ hι φ hres hd hs hu hne (a i)
  let A : Fin 2 → Fin 3 → K := ![σ ∘ a,b]
  obtain ⟨c,hc,h⟩ := Equations.dependent (by decide : 2 < 3) A
  have he : ∑ i, c i * σ (a i) = 0 := h 0
  have hf : ∑ i, c i * b i = 0 := h 1
  refine ⟨c,hc,?_,?_⟩
  · rw [← maximalIdeal_comap σ]
    change σ _ ∈ maximalIdeal K
    simp only [map_sum,map_mul,hι,he,zero_mem]
  have hz : (∑ i, φ (ι (c i)) * φ (ι (σ (a i)))) = 0 := by
    simpa only [map_sum,map_mul,map_zero] using congrArg (fun x => φ (ι x)) he
  have hz' : (∑ i, φ (ι (c i)) * φ (ι (b i))) = 0 := by
    simpa only [map_sum,map_mul,map_zero] using congrArg (fun x => φ (ι x)) hf
  have H : (∑ i, φ (ι (c i)) * (φ (a i) - φ (ι (σ (a i))) - φ (ι (b i)) * φ u))
      ∈ maximalIdeal R ^ 2 :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ (φ (ι (c i))) (hb i)
  simp only [mul_sub,← mul_assoc,Finset.sum_sub_distrib,hz,← Finset.sum_mul,hz',
    zero_mul,sub_zero] at H
  simpa only [map_sum,map_mul] using H

end DML.Ramification
