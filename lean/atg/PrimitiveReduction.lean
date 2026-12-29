module
public import FormReduction

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial

private theorem degree_pos_of_nonunit {K : Type} [Field K] {r : Form K}
    (hr : r ≠ 0) (hu : ¬ IsUnit r) : 0 < r.totalDegree := by
  by_contra! hh
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hh)
  have hc : r.coeff 0 ≠ 0 := by
    intro hz
    exact hr (he.trans (by simp [hz]))
  apply hu
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

set_option backward.isDefEq.respectTransparency false in
theorem primitive_reduction {K : Type} [Field K] (n : ℕ) (X : Fin 3 → Form K)
    (hX : ∀ i, (X i).IsHomogeneous n) (hX0 : X ≠ 0) :
    ∃ m k : ℕ, ∃ D : Fin 3 → Form K, ∃ H : Form K,
      m+k=n ∧ H.IsHomogeneous k ∧ H ≠ 0 ∧ (∀ i, (D i).IsHomogeneous m) ∧
      D ≠ 0 ∧ (∀ r : Form K, (∀ i, r ∣ D i) → IsUnit r) ∧ ∀ i, X i=H*D i := by
  classical
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hp : ∀ r : Form K, (∀ i, r ∣ X i) → IsUnit r
    · refine ⟨n,0,X,1,by omega,?_,one_ne_zero,hX,hX0,hp,?_⟩
      · exact MvPolynomial.isHomogeneous_one _ _
      · intro i; simp
    · obtain ⟨r,hr⟩ := not_forall.mp hp
      obtain ⟨hr, hru⟩ := Classical.not_imp.mp hr
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hX0
      have hi' : X i ≠ 0 := hi
      have hr0 : r ≠ 0 := fun he => hi' (by
        obtain ⟨v,hv⟩ := hr i
        rw [he, zero_mul] at hv
        exact hv)
      choose D hD using hr
      have hDi (j : Fin 3) (hj : X j ≠ 0) : D j ≠ 0 :=
        fun he => hj (by rw [hD j, he, mul_zero])
      have hrd : r.IsHomogeneous r.totalDegree :=
        (homogeneous_factors (hX i) hi' (hD i)).1
      have hdeg (j : Fin 3) (hj : X j ≠ 0) :
          n = r.totalDegree + (D j).totalDegree := by
        have hh := (hX j).totalDegree hj
        rw [hD j, MvPolynomial.totalDegree_mul_of_isDomain hr0 (hDi j hj)] at hh
        exact hh.symm
      have hlt : n-r.totalDegree < n := by
        have := degree_pos_of_nonunit hr0 hru
        have := hdeg i hi'
        omega
      have hDh (j : Fin 3) : (D j).IsHomogeneous (n-r.totalDegree) := by
        by_cases hj : X j = 0
        · have hj' : D j = 0 := by
            have he : r * D j = 0 := (hD j).symm.trans hj
            exact (mul_eq_zero.mp he).resolve_left hr0
          rw [hj']
          exact MvPolynomial.isHomogeneous_zero _ _ _
        · have hh := (homogeneous_factors (hX j) hj (hD j)).2
          have he : (D j).totalDegree = n-r.totalDegree := by
            have := hdeg j hj
            omega
          rwa [he] at hh
      have hD0 : D ≠ 0 := fun he => hDi i hi' (by rw [he]; rfl)
      obtain ⟨m,k,E,H,hm,hH,hH0,hE,hE0,hprim,he⟩ :=
        ih (n-r.totalDegree) hlt D hDh hD0
      refine ⟨m,r.totalDegree+k,E,r*H,?_,hrd.mul hH,mul_ne_zero hr0 hH0,hE,hE0,hprim,?_⟩
      · have := hdeg i hi'
        omega
      · intro j
        rw [hD j, he j, mul_assoc]

end DML.ProjectivePlane
