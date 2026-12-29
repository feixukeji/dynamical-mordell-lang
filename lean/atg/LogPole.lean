module

public import LogDependence
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! A logarithmic derivative has at most a simple pole in a DVR.
The coefficient c allows an arbitrary choice of frame at the generic
point, and s may be any element of the maximal ideal. -/
@[expose] public noncomputable section
namespace DML.LogCurve
open IsLocalRing

variable {k L : Type} [Field k] [Field L] [Algebra k L] (d : Derivation k L L)

def slope (f : L) := d f / f

theorem slope_mul {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) :
    slope d (f*g) = slope d f + slope d g := by
  unfold slope
  rw [d.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

theorem slope_pow {f : L} (hf : f ≠ 0) (n : ℕ) :
    slope d (f^n) = n • slope d f := by
  induction n with
  | zero => simp [slope]
  | succ n ih => rw [pow_succ,slope_mul d (pow_ne_zero _ hf) hf,ih,add_nsmul,one_nsmul]

theorem slope_div {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) :
    slope d (f/g) = slope d f - slope d g := by
  have h := slope_mul d (div_ne_zero hf hg) hg
  rw [div_mul_cancel₀ _ hg] at h
  exact eq_sub_of_add_eq h.symm

variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A L] [IsFractionRing A L] {c : L}
    (hd : ∀ a : A, c * d (algebraMap A L a) ∈ (algebraMap A L).range)
    (s : A) (hs : s ∈ maximalIdeal A)
include hd hs

theorem simple_pole (f : L) (hf : f ≠ 0) :
    c * slope d f * algebraMap A L s ∈ (algebraMap A L).range := by
  let j := algebraMap A L
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hp : j π ≠ 0 := fun h => hπ.ne_zero (IsFractionRing.injective A L
    (h.trans (map_zero j).symm))
  have good : c * slope d (j π) * j s ∈ j.range := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
      Ideal.mem_span_singleton] at hs
    obtain ⟨a,rfl⟩ := hs
    rw [map_mul,slope,show c * (d (j π) / j π) * (j π * j a) = c * d (j π) * j a by
      field_simp]
    exact j.range.mul_mem (hd π) ⟨a,rfl⟩
  have aux (a : A) (ha : j a ≠ 0) : c * slope d (j a) * j s ∈ j.range := by
    have hn : a ≠ 0 := fun h => ha (by rw [h,map_zero])
    obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hn hπ
    have hj : j a * j u = j π ^ n := by rw [← map_mul,hu,map_pow]
    have he := slope_mul d ha (u.isUnit.map j).ne_zero
    rw [hj,slope_pow d hp] at he
    rw [show slope d (j a) = n • slope d (j π) - slope d (j u) from
      eq_sub_of_add_eq he.symm,mul_sub,sub_mul]
    apply j.range.sub_mem
    · rw [nsmul_eq_mul,mul_left_comm c, mul_assoc]
      exact j.range.mul_mem (natCast_mem _ _) good
    · rw [slope,div_eq_mul_inv,← mul_assoc,← map_units_inv]
      exact j.range.mul_mem (j.range.mul_mem (hd u) ⟨_,rfl⟩) ⟨_,rfl⟩
  obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective A f
  change j a / j b = f at he
  subst f
  have hn : j a ≠ 0 ∧ j b ≠ 0 := ⟨fun h => hf (by rw [h,zero_div]), fun h => hf (by rw [h,div_zero])⟩
  rw [slope_div d hn.1 hn.2,mul_sub,sub_mul]
  exact j.range.sub_mem (aux a hn.1) (aux b hn.2)

end DML.LogCurve
