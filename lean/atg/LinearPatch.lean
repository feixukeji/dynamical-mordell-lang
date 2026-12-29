module
public import ConicBasis

@[expose] public noncomputable section
namespace DML.ProjectivePlane

theorem linear_patch {K : Type} [Field K] (a : Triple K) (ha : a ≠ 0) :
    ∃ e : Triple K ≃ₗ[K] Triple K, ∀ v : Triple K, e v 0 = MvPolynomial.eval v (linForm a) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hh
    exact ha (funext hh)
  let f : Triple K →ₗ[K] Triple K := {
    toFun := fun v j => if j = i then ∑ k, a k * v k else v j
    map_add' := by
      intro v w
      ext j
      by_cases hj : j = i
      · simp [hj, mul_add, Finset.sum_add_distrib]
      · simp [hj]
    map_smul' := by
      intro c v
      ext j
      by_cases hj : j = i
      · simp [hj, Finset.mul_sum, mul_left_comm]
      · simp [hj] }
  have hf : Function.Injective f := by
    intro v w h
    have hs : (∑ k, a k * v k) = ∑ k, a k * w k := by
      simpa [f] using congrFun h i
    have he (j : Fin 3) (hj : j ≠ i) : v j = w j := by
      simpa [f, hj] using congrFun h j
    have he' : (∑ k ∈ Finset.univ.erase i, a k * v k) =
        ∑ k ∈ Finset.univ.erase i, a k * w k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [he k (Finset.ne_of_mem_erase hk)]
    have hi' : a i * v i = a i * w i := by
      have hv := Finset.sum_erase_add Finset.univ (fun k => a k * v k) (Finset.mem_univ i)
      have hw := Finset.sum_erase_add Finset.univ (fun k => a k * w k) (Finset.mem_univ i)
      rw [← hv, ← hw, he'] at hs
      exact add_left_cancel hs
    funext j
    by_cases hj : j = i
    · subst j
      exact mul_left_cancel₀ hi hi'
    · exact he j hj
  let e₀ : Triple K ≃ₗ[K] Triple K :=
    LinearEquiv.ofBijective f ⟨hf, LinearMap.injective_iff_surjective.mp hf⟩
  let e := e₀.trans (LinearEquiv.funCongrLeft K K (Equiv.swap 0 i))
  refine ⟨e, ?_⟩
  intro v
  change f v ((Equiv.swap 0 i) 0) = _
  rw [Equiv.swap_apply_left]
  simp [f, eval_linForm]

end DML.ProjectivePlane
