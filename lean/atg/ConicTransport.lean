module
public import ConicNormal

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial

theorem eval_plane_subst {K : Type} [Field K] (v : Triple K)
    (F : Fin 3 → Form K) (p : Form K) :
    eval v (aeval F p) = eval (fun i => eval v (F i)) p := by
  have he : (eval v).comp (aeval F : Form K →ₐ[K] Form K).toRingHom =
      eval (fun i => eval v (F i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  exact DFunLike.congr_fun he p

theorem transport_forms {K : Type} [Field K] {d : ℕ}
    (e : Triple K ≃ₗ[K] Triple K) (F : Fin 3 → Form K)
    (hh : ∀ i, (F i).IsHomogeneous d)
    (hb : ∀ v : Triple K, v ≠ 0 → (fun i => eval v (F i)) ≠ 0) :
    ∃ G : Fin 3 → Form K, (∀ i, (G i).IsHomogeneous d) ∧
      (∀ v : Triple K, v ≠ 0 → (fun i => eval v (G i)) ≠ 0) ∧
      ∀ v : Triple K, (fun i => eval v (G i)) = e (fun j => eval (e.symm v) (F j)) := by
  classical
  let M := LinearMap.toMatrix' e.toLinearMap
  let G : Fin 3 → Form K := fun i =>
    ∑ j, C (M i j) * aeval (conicCoord e.symm) (F j)
  have hg (v : Triple K) : (fun i => eval v (G i)) =
      e (fun j => eval (e.symm v) (F j)) := by
    have hs (p : Form K) : eval v (aeval (conicCoord e.symm) p) =
        eval (e.symm v) p := by
      rw [eval_plane_subst]
      simp only [conicCoord_eval]
    funext i
    have hm := congrFun (LinearMap.toMatrix'_mulVec e.toLinearMap
      (fun j => eval (e.symm v) (F j))) i
    change _ = e (fun j => eval (e.symm v) (F j)) i at hm
    simpa only [G, map_sum, map_mul, eval_C, hs, M, Matrix.mulVec, dotProduct] using hm
  refine ⟨G,?_,?_,hg⟩
  · intro i
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    have hj := (hh j).aeval (conicCoord e.symm) (conicCoord_homogeneous e.symm)
    simpa using hj.C_mul (M i j)
  · intro v hv hz
    rw [hg] at hz
    have hz' := e.injective (hz.trans (map_zero e).symm)
    exact hb (e.symm v) (by intro hv'; apply hv; simpa using congrArg e hv') hz'

theorem conic_transport {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {P : Form K} (hp : P.IsHomogeneous 2) (h : Prime P) {d : ℕ}
    (F : Fin 3 → Form K) (hh : ∀ i, (F i).IsHomogeneous d)
    (hb : ∀ v : Triple K, v ≠ 0 → (fun i => eval v (F i)) ≠ 0)
    {c : K} (he : aeval F P = C c * P^d) :
    ∃ G : Fin 3 → Form K, (∀ i, (G i).IsHomogeneous d) ∧
      (∀ v : Triple K, v ≠ 0 → (fun i => eval v (G i)) ≠ 0) ∧
      ∀ v : Triple K, eval v (G 0) * eval v (G 2) - (eval v (G 1))^2 =
        c * (v 0 * v 2 - (v 1)^2)^d := by
  classical
  obtain ⟨e,heq⟩ := conic_normal hp h
  obtain ⟨G,hG,hfree,hg⟩ := transport_forms e F hh hb
  refine ⟨G,hG,hfree,?_⟩
  intro v
  have he' := congrArg (eval (e.symm v)) he
  rw [eval_plane_subst, map_mul, eval_C, map_pow, heq (e.symm v),
    e.apply_symm_apply] at he'
  have hv := heq (fun j => eval (e.symm v) (F j))
  rw [hv] at he'
  simpa only [← hg v] using he'

end DML.ProjectivePlane
