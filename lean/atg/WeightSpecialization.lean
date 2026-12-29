module

public import RationalChamber

/-! Specialize simultaneously on all rational functions, not only
on the two coordinate functions defining the map. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Filter Function Set
open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]
namespace Chart

variable {C : Chart K F} {w : ℝ × ℝ} {v : AddValuation F (WithTop ℝ)}

structure Specialization (C : Chart K F) (m n : ℕ)
    (W : AddValuation F (WithTop ℤ)) : Prop where
  law : ∀ r : F, r ≠ 0 → ∃ j : ℤ, W r = ↑j ∧ C.value ((m:ℝ),(n:ℝ)) r = j
  first : W (C.z 0) = ↑(m:ℤ)
  second : W (C.z 1) = ↑(n:ℤ)
  trivial : ∀ c : K, c ≠ 0 → W (algebraMap K F c) = 0

theorem specialize (h : Realizes K C.z w v) (ha : 0 < w.1) (hb : 0 < w.2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : ℕ → AddValuation F (WithTop ℝ)) (hv : ∀ i, Realizes K C.z (shear w m n i) (V i)) :
    ∃ W : AddValuation F (WithTop ℤ), Specialization C m n W := by
  obtain ⟨W,hW⟩ := exists_integral ha hb hm hn V hv
  have aux (r : F) (hr : r ≠ 0) (j : ℤ)
      (hj : ∀ i, C.value (scale w i • shear w m n i) r = (j:ℝ)) : W r = ↑j := by
    obtain ⟨k,hk,he⟩ := hW r hr
    have ht := ((C.continuous_value r).tendsto _).comp (shear_tendsto ha hb hm hn)
    have hj' : C.value ((m:ℝ),(n:ℝ)) r = (j:ℝ) :=
      tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds (Eventually.of_forall hj)
    rw [hk,Int.cast_injective (he.symm.trans hj')]
  have h0 : C.z 0 ≠ 0 := v.ne_top_iff.mp (by rw [h.first]; exact WithTop.coe_ne_top)
  have h1 : C.z 1 ≠ 0 := v.ne_top_iff.mp (by rw [h.second]; exact WithTop.coe_ne_top)
  have ht := shear_tendsto ha hb hm hn
  have hx : C.value ((m:ℝ),(n:ℝ)) (C.z 0) = (m:ℝ) := by
    apply tendsto_nhds_unique_of_eventuallyEq (((C.continuous_value (C.z 0)).tendsto _).comp ht)
      (continuous_fst.continuousAt.tendsto.comp ht)
    filter_upwards with i
    exact (C.scale_value _ _ _ (scale_pos ha i)).trans
      (congrArg (scale w i * ·) (value_coordinates (hv i)).1)
  have hy : C.value ((m:ℝ),(n:ℝ)) (C.z 1) = (n:ℝ) := by
    apply tendsto_nhds_unique_of_eventuallyEq (((C.continuous_value (C.z 1)).tendsto _).comp ht)
      (continuous_snd.continuousAt.tendsto.comp ht)
    filter_upwards with i
    exact (C.scale_value _ _ _ (scale_pos ha i)).trans
      (congrArg (scale w i * ·) (value_coordinates (hv i)).2)
  refine ⟨W,hW,?_,?_,?_⟩
  · obtain ⟨j,hj,he⟩ := hW _ h0
    rw [hx] at he
    rw [hj,show j = (m:ℤ) by exact_mod_cast he.symm]
  · obtain ⟨j,hj,he⟩ := hW _ h1
    rw [hy] at he
    rw [hj,show j = (n:ℤ) by exact_mod_cast he.symm]
  · intro c hc
    have hc' := (map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr hc
    apply aux _ hc' 0
    intro i
    have e := eval_value (hv i) _ hc'
    rw [(hv i).trivial c hc] at e
    rw [scale_value _ _ _ _ (scale_pos ha i),WithTop.coe_inj.mp
      (show (↑(C.value (shear w m n i) (algebraMap K F c)) : WithTop ℝ) = ↑(0:ℝ)
        from e.symm),mul_zero,Int.cast_zero]

theorem Specialization.eigen {W : AddValuation F (WithTop ℤ)} {m n : ℕ}
    (s : Specialization C m n W) {φ : F →ₐ[K] F} {d : ℕ} (hd : 0 < d)
    (h : ∀ r : F, r ≠ 0 →
      C.value ((m:ℝ),(n:ℝ)) (φ r) = d * C.value ((m:ℝ),(n:ℝ)) r) (r : F) :
    W (φ r) = d • W r := by
  by_cases hz : r = 0
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [hz,map_zero,W.map_zero,succ_nsmul]
    simp
  obtain ⟨i,hi,ei⟩ := s.law r hz
  obtain ⟨j,hj,ej⟩ := s.law (φ r) ((map_ne_zero_iff φ φ.injective).mpr hz)
  have eq := h r hz
  rw [ei,ej] at eq
  rw [hi,hj,← WithTop.coe_nsmul,nsmul_eq_mul]
  exact congrArg (fun z : ℤ => (z : WithTop ℤ)) (by exact_mod_cast eq)

end Chart

end DML.Eigen
