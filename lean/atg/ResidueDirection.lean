module
public import WeightChart
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace DML.Eigen
open Filter Polynomial
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
theorem residue_direction {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (V : AddValuation F (WithTop ℤ)) (x y : F)
    (v : ℕ → AddValuation F (WithTop ℝ)) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hv : ∀ i, TrivialOn K (v i)) (hxy : ∀ i, v i x ≠ v i y)
    (hx : V x = 1) (hy : V y = 1)
    (ht : ∀ a : F, a ≠ 0 → ∀ t : ℤ, V a = ↑t →
      Tendsto (fun i => c i * ((v i a).untopD 0)) atTop (𝓝 (t : ℝ))) :
    ∀ P : Polynomial K, P ≠ 0 → V (aeval (x/y) P) = 0 := by
  classical
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, V.map_zero] at hx
    exact (by norm_num : (⊤ : WithTop ℤ) ≠ 1) hx
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, V.map_zero] at hy
    exact (by norm_num : (⊤ : WithTop ℤ) ≠ 1) hy
  have ht0 : V (x/y) = 0 := by rw [V.map_div, hx, hy]; norm_num
  have ht0' : x/y ≠ 0 := div_ne_zero hx0 hy0
  have hval (i : ℕ) (a : F) (ha : a ≠ 0) :
      (↑((v i a).untopD 0) : WithTop ℝ) = v i a := by
    have hh := (v i).ne_top_iff.mpr ha
    have he : (v i a).untopD 0 = (v i a).untop hh :=
      WithTop.untopD_eq_iff.mpr (Or.inl (WithTop.coe_untop _ hh).symm)
    exact (congrArg (fun r : ℝ => (r : WithTop ℝ)) he).trans (WithTop.coe_untop _ hh)
  have hVconst (k : K) (hk : k ≠ 0) : V (algebraMap K F k) = 0 := by
    have hk0 : algebraMap K F k ≠ 0 := (map_ne_zero (algebraMap K F)).mpr hk
    obtain ⟨t, hta⟩ := WithTop.ne_top_iff_exists.mp (V.ne_top_iff.mpr hk0)
    have ht' := ht _ hk0 t hta.symm
    have he : Tendsto (fun i => c i * ((v i (algebraMap K F k)).untopD 0))
        atTop (𝓝 (0 : ℝ)) := by
      simp [hv _ k hk]
    have ht0'' : t = 0 := by exact_mod_cast tendsto_nhds_unique ht' he
    simpa [ht0''] using hta.symm
  have hlin (k : K) : V (x/y - algebraMap K F k) = 0 := by
    by_cases hk : k = 0
    · simpa [hk] using ht0
    have hvxy (i : ℕ) : v i (x/y) ≠ 0 := by
      intro he
      have hh := congrArg (v i) (div_mul_cancel₀ x hy0)
      rw [(v i).map_mul, he, zero_add] at hh
      exact hxy i hh.symm
    have hneq (i : ℕ) : v i (x/y) ≠ v i (algebraMap K F k) := by
      rw [hv i k hk]
      exact hvxy i
    have hdiff : x/y - algebraMap K F k ≠ 0 := by
      intro he
      exact hneq 0 (congrArg (v 0) (sub_eq_zero.mp he))
    have heq (i : ℕ) :
        ((v i (x/y - algebraMap K F k)).untopD 0) =
          min ((v i (x/y)).untopD 0) 0 := by
      have he : v i (x/y - algebraMap K F k) =
          min (v i (x/y)) (v i (algebraMap K F k)) := by
        rw [sub_eq_add_neg, (v i).map_add_of_distinct_val, (v i).map_neg]
        simpa only [(v i).map_neg] using hneq i
      have hh := congrArg (WithTop.untopD (0 : ℝ)) he
      rw [hv i k hk, ← hval i (x/y) ht0'] at hh
      simpa only [← WithTop.coe_zero, ← WithTop.coe_min, WithTop.untopD_coe] using hh
    have hlim : Tendsto
        (fun i => c i * ((v i (x/y - algebraMap K F k)).untopD 0)) atTop (𝓝 (0 : ℝ)) := by
      have hh := (ht (x/y) ht0' 0 (by simpa using ht0)).min
        (tendsto_const_nhds (x := (0 : ℝ)))
      simp only [Int.cast_zero, min_self] at hh
      apply hh.congr'
      filter_upwards [] with i
      rw [heq, mul_min_of_nonneg _ _ (hc i).le, mul_zero]
    obtain ⟨t, ht'⟩ := WithTop.ne_top_iff_exists.mp (V.ne_top_iff.mpr hdiff)
    have he : t = 0 := by
      exact_mod_cast tendsto_nhds_unique (ht _ hdiff t ht'.symm) hlim
    simpa [he] using ht'.symm
  intro P hP
  have hp : V (algebraMap K F P.leadingCoeff) = 0 :=
    hVconst _ (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hprod (s : Multiset K) :
      V ((s.map fun k => x/y - algebraMap K F k).prod) = 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons k s ih => simp [V.map_mul, hlin, ih]
  rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, V.map_mul, Polynomial.aeval_C, hp, zero_add]
  simpa only [map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C] using hprod P.roots

end DML.Eigen
