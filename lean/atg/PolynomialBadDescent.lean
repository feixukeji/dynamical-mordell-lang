module
public import PlaneDescent

@[expose] public noncomputable section
namespace DML.Plane
open MvPolynomial Set Function

theorem polynomial_bad_descent {K : Type} [Field K] [CharZero K]
    (P : Fin 2 → Poly K) (x : Fin 2 → K) (H : Poly K) (bad : ¬ Zeros P x {H}) :
    ∃ (L : IntermediateField ℚ K) (_ : L.FG) (Q : Fin 2 → Poly L) (y : Fin 2 → L)
      (G : Poly L), (∀ i, MvPolynomial.map L.val (Q i) = P i) ∧
        (∀ i, L.val (y i) = x i) ∧ MvPolynomial.map L.val G = H ∧ ¬ Zeros Q y {G} := by
  classical
  let T := insert H (Finset.univ.image P)
  let S := (Finset.univ.image x) ∪ T.biUnion MvPolynomial.coeffs
  let L := IntermediateField.adjoin ℚ (S : Set K)
  let φ := L.val.toRingHom
  have hx (i : Fin 2) : x i ∈ L := IntermediateField.subset_adjoin _ _ (by simp [S])
  let y : Fin 2 → L := fun i => ⟨x i, hx i⟩
  have lift (p : Poly K) (hp : p ∈ T) : ∃ q : Poly L, MvPolynomial.map φ q = p := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    exact ⟨⟨c, IntermediateField.subset_adjoin _ _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p, hp, hc⟩))⟩, rfl⟩
  choose Q hQ using fun i => lift (P i) (by simp [T])
  obtain ⟨G, hG⟩ := lift H (by simp [T])
  have eq : (fun i => MvPolynomial.map φ (Q i)) = P := funext hQ
  have he (n : ℕ) :
      eval x ((⇑(aeval P))^[n] H) = φ (eval y ((⇑(aeval Q))^[n] G)) := by
    rw [← eq, ← hG, ← base_change, show x = φ ∘ y from rfl, eval_map, eval₂_comp]
  have hf : L.FG := IntermediateField.fg_adjoin_finset S
  refine ⟨L, hf, Q, y, G, hQ, fun _ => rfl, hG, ?_⟩
  intro h
  apply bad
  unfold Zeros at *
  simpa only [Set.mem_singleton_iff, forall_eq] using
    (show PeriodicTail (fun n => eval x ((⇑(aeval P))^[n] H) = 0) from by
      simpa only [Set.mem_singleton_iff, forall_eq, he, map_eq_zero_iff φ φ.injective] using h)

end DML.Plane
