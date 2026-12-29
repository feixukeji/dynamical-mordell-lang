module
public import ConicBasis

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial

private theorem conic_squares_nonzero {K : Type} [Field K] [IsAlgClosed K]
    {P : Form K} (hp : P.IsHomogeneous 2) (h : Prime P)
    (A : Fin 3 → Form K) (ha : ∀ i, (A i).IsHomogeneous 1)
    (he : P = A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2) : ∀ i, A i ≠ 0 := by
  classical
  intro i hi
  fin_cases i
  · apply conic_not_two_squares hp h (ha 1) (ha 2)
    simpa [show A 0 = 0 from hi] using he
  · apply conic_not_two_squares hp h (ha 0) (ha 2)
    simpa [show A 1 = 0 from hi] using he
  · apply conic_not_two_squares hp h (ha 0) (ha 1)
    simpa [show A 2 = 0 from hi] using he

private theorem conic_standard {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (z : Fin 3 → K) (hz : ∀ i, z i ≠ 0) :
    ∃ g : Triple K ≃ₗ[K] Triple K, ∀ v,
      (g v 0) * (g v 2) - (g v 1)^2 = ∑ i, (z i * v i)^2 := by
  classical
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  have ht0 : t ≠ 0 := by
    intro hh
    rw [hh] at ht
    norm_num at ht
  let f : Triple K →ₗ[K] Triple K :=
    { toFun := fun v => ![z 0 * v 0 + t * z 1 * v 1, t * z 2 * v 2,
                            z 0 * v 0 - t * z 1 * v 1]
      map_add' := by
        intro a b
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c a
        funext i
        fin_cases i <;> simp <;> ring }
  have hf : Function.Injective f := by
    intro v w hh
    have h0 : z 0 * v 0 + t * z 1 * v 1 = z 0 * w 0 + t * z 1 * w 1 := congrFun hh 0
    have h1 : t * z 2 * v 2 = t * z 2 * w 2 := congrFun hh 1
    have h2 : z 0 * v 0 - t * z 1 * v 1 = z 0 * w 0 - t * z 1 * w 1 := congrFun hh 2
    have h0' : z 0 * v 0 = z 0 * w 0 := by
      linear_combination (1 / 2 : K) * h0 + (1 / 2 : K) * h2
    have h1' : (t * z 1) * v 1 = (t * z 1) * w 1 := by
      linear_combination (1 / 2 : K) * h0 - (1 / 2 : K) * h2
    funext i
    fin_cases i
    · exact mul_left_cancel₀ (hz 0) h0'
    · exact mul_left_cancel₀ (mul_ne_zero ht0 (hz 1)) h1'
    · exact mul_left_cancel₀ (mul_ne_zero ht0 (hz 2)) h1
  have hs : Function.Surjective f := LinearMap.injective_iff_surjective.mp hf
  refine ⟨LinearEquiv.ofBijective f ⟨hf,hs⟩,?_⟩
  intro v
  change (z 0 * v 0 + t * z 1 * v 1) * (z 0 * v 0 - t * z 1 * v 1) -
    (t * z 2 * v 2)^2 = _
  rw [Fin.sum_univ_three]
  linear_combination -((z 1 * v 1)^2 + (z 2 * v 2)^2) * ht

theorem conic_normal {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {P : Form K} (hp : P.IsHomogeneous 2) (h : Prime P) :
    ∃ e : Triple K ≃ₗ[K] Triple K, ∀ v : Triple K,
      MvPolynomial.eval v P = (e v 0)*(e v 2) - (e v 1)^2 := by
  classical
  obtain ⟨w,e,he⟩ := conic_diagonal hp
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (w i) (by decide : 0 < 2)
  let A := fun i => C (z i) * conicCoord e i
  have ha (i : Fin 3) : (A i).IsHomogeneous 1 :=
    (conicCoord_homogeneous e i).C_mul _
  have he' : P = A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 := by
    apply MvPolynomial.funext
    intro v
    rw [he v, Fin.sum_univ_three]
    simp only [map_add, map_pow, map_mul, eval_C, A, conicCoord_eval]
    rw [← hz 0, ← hz 1, ← hz 2]
    ring
  have hn := conic_squares_nonzero hp h A ha he'
  have zn (i : Fin 3) : z i ≠ 0 := by
    intro hi
    apply hn i
    simp [A, hi]
  obtain ⟨g,hg⟩ := conic_standard z zn
  refine ⟨e.trans g,?_⟩
  intro v
  change MvPolynomial.eval v P = (g (e v) 0) * (g (e v) 2) - (g (e v) 1)^2
  rw [hg, he v]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hz i]
  ring

end DML.ProjectivePlane
