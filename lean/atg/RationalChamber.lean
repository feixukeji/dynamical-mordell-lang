module

public import IntegralWeights
import Mathlib.Tactic.Positivity

/-! Choose a primitive integral ray inside the open chamber of the
two pullbacks. Along its approximating sequence the pullback identity
holds simultaneously on every nonzero element of the field. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Filter Function Set
open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]
namespace Chart

variable {C : Chart K F} {w : ℝ × ℝ} {v : AddValuation F (WithTop ℝ)}

variable {φ : F →ₐ[K] F} {d : ℕ}

theorem chamber (h : Realizes K C.z w v) (ha : 0 < w.1) (hb : 0 < w.2)
    (he : ∀ i, v (φ (C.z i)) = d • v (C.z i)) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧
      ∀ᶠ i in atTop, C.Fits φ d (shear w m n i) := by
  let U := {u | C.Fits φ d u}
  have hu : w ∈ interior U := mem_interior_iff_mem_nhds.mpr (fits_near h φ d he)
  obtain ⟨c,hc,m,n,hm,hn,hco,hin⟩ :=
    exists_coprime_weights ha hb isOpen_interior hu
  refine ⟨m,n,hm,hn,hco,?_⟩
  have ht : Tendsto (fun i => c • (scale w i • shear w m n i)) atTop
      (𝓝 (c • ((m:ℝ),(n:ℝ)))) :=
    (shear_tendsto ha hb hm hn).const_smul c
  have hm' : c • ((m:ℝ),(n:ℝ)) ∈ interior U := hin
  filter_upwards [ht.eventually (isOpen_interior.mem_nhds hm')] with i hi
  have hf : c • (scale w i • shear w m n i) ∈ U := interior_subset hi
  exact Fits.unscale (scale_pos ha i) (Fits.unscale hc hf)

theorem eigen_limit (h : Realizes K C.z w v) (ha : 0 < w.1) (hb : 0 < w.2)
    (hd : 0 < d) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : ∀ᶠ i in atTop, C.Fits φ d (shear w m n i))
    (r : F) (hr : r ≠ 0) :
    C.value ((m:ℝ),(n:ℝ)) (φ r) = d * C.value ((m:ℝ),(n:ℝ)) r := by
  have ht := shear_tendsto ha hb hm hn
  have lhs := ((C.continuous_value (φ r)).tendsto _).comp ht
  have rhs := (tendsto_const_nhds (x := (d:ℝ))).mul (((C.continuous_value r).tendsto _).comp ht)
  apply tendsto_nhds_unique_of_eventuallyEq lhs rhs
  filter_upwards [he] with i hi
  obtain ⟨_,hv⟩ := realize_shear h m n i hn
  change C.value (scale w i • shear w m n i) (φ r) =
    (d:ℝ) * C.value (scale w i • shear w m n i) r
  rw [C.scale_value _ _ _ (scale_pos ha i),C.scale_value _ _ _ (scale_pos ha i),
    eigen_at hv hd hi r hr,mul_left_comm]

end Chart

end DML.Eigen
