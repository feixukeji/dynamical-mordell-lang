module

public import TangentNilpotence

/-! For a nonzero square-zero differential on a smooth surface, the
image and kernel are the same line. Lift the relation to the local ring. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing Module

theorem kernel_line {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hd : finrank K V = 2) (D : Module.End K V)
    (v u : V) (he : D v = u) (hu : u ≠ 0) (hk : D u = 0) (w : V) (hw : D w = 0) :
    ∃ c : K, w = c • u := by
  have hr : D.range ≠ ⊥ := D.range.ne_bot_iff.mpr ⟨u,⟨v,he⟩,hu⟩
  have hn : D.ker ≠ ⊥ := D.ker.ne_bot_iff.mpr ⟨u,hk,hu⟩
  have h1 : finrank K D.range ≠ 0 := mt Submodule.finrank_eq_zero.mp hr
  have h2 : finrank K D.ker ≠ 0 := mt Submodule.finrank_eq_zero.mp hn
  have h := D.finrank_range_add_finrank_ker
  have one : finrank K D.ker = 1 := by omega
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one one (x := (⟨u,hk⟩ : D.ker))
    (fun h => hu (congrArg Subtype.val h)) (⟨w,hw⟩ : D.ker)
  exact ⟨c,congrArg Subtype.val hc.symm⟩

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (φ : R →+* R) (hres : ∀ a, φ a - a ∈ maximalIdeal R)
    (hd : embeddingDim R = 2) (hs : ∀ t ∈ maximalIdeal R, φ (φ t) ∈ maximalIdeal R^2)
    {u : R} (hu : u ∈ maximalIdeal R) (hne : φ u ∉ maximalIdeal R^2)
include hres hd hs hu hne

theorem kernel_scalar {t : R} (ht : t ∈ maximalIdeal R) (hφ : φ t ∈ maximalIdeal R^2) :
    ∃ r : R, t - r * φ u ∈ maximalIdeal R^2 := by
  let m := maximalIdeal R
  let v : m := ⟨u,hu⟩
  let b : m := ⟨φ u,maps_max φ hres u hu⟩
  let w : m := ⟨t,ht⟩
  have hn : m.toCotangent b ≠ 0 := fun e => hne ((m.toCotangent_eq_zero b).mp e)
  have hk : tangent φ hres (m.toCotangent b) = 0 := by
    rw [tangent_apply]
    exact (m.toCotangent_eq_zero _).mpr (hs u hu)
  have hw : tangent φ hres (m.toCotangent w) = 0 := by
    rw [tangent_apply]
    exact (m.toCotangent_eq_zero _).mpr hφ
  obtain ⟨c,hc⟩ := kernel_line hd (tangent φ hres) _ _ (tangent_apply φ hres v)
    hn hk _ hw
  obtain ⟨r,rfl⟩ := residue_surjective c
  change m.toCotangent w = r • m.toCotangent b at hc
  rw [← map_smul] at hc
  exact ⟨r,m.toCotangent_eq.mp hc⟩

theorem kernel_vanishes {B : Type} [CommRing B] [IsLocalRing B]
    (ψ : R →+* B) [IsLocalHom ψ] (hψ : ψ (φ u) ∈ maximalIdeal B^2)
    {t : R} (ht : t ∈ maximalIdeal R) (hφ : φ t ∈ maximalIdeal R^2) :
    ψ t ∈ maximalIdeal B^2 := by
  obtain ⟨r,hr⟩ := kernel_scalar φ hres hd hs hu hne ht hφ
  have hm := Ideal.mem_map_of_mem ψ hr
  rw [Ideal.map_pow,map_sub,map_mul] at hm
  have hk := Ideal.pow_right_mono (map_maximalIdeal_le ψ) 2 hm
  simpa using add_mem hk (Ideal.mul_mem_left _ (ψ r) hψ)

end DML.Ramification
