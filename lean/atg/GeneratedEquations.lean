module

public import GeometricBounds

/-! Finite sets of equations over a finitely generated ground field.
The geometric sample may have arbitrarily large field of definition.
Eliminate over the original fields and test only the scalar bounds. -/
@[expose] public noncomputable section
namespace DML.Specialization.Geometric
open DML.Equations Set

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] (g : Geometric K E L) {n : ℕ}

theorem normalize_rows {I : Type} (A : I → Fin n → E) {B : ℝ}
    (h : ∀ i, A i ≠ 0 → g.Projective (A i) B) :
    ∃ Y : I → Fin n → E, (∀ i j, g.Small (Y i j) (max 0 B)) ∧
      ∀ v, Solves A v ↔ Solves Y v := by
  classical
  have row (i : I) : ∃ a : E, a ≠ 0 ∧ ∀ j, g.Small (a * A i j) (max 0 B) := by
    by_cases h0 : A i = 0
    · exact ⟨1,one_ne_zero,fun _ => by simp only [h0,Pi.zero_apply,mul_zero]; exact g.small_zero.mono (le_max_left ..)⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h0
    exact ⟨_,inv_ne_zero hk,fun j =>
      ((h i h0).ratio hk j).mono (le_max_right _ _)⟩
  choose a ha hb using row
  refine ⟨fun i j => a i * A i j,hb,fun v => forall_congr' fun i => ?_⟩
  have e : ∑ j, v j * (a i * A i j) = a i * ∑ j, v j * A i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm ..
  rw [e,mul_eq_zero,or_iff_right (ha i)]

theorem small_relation (σ : K →+* E) (n : ℕ) (B : ℝ) :
    ∃ C : ℝ, ∀ {I J : Type} (A : I → Fin n → K) (Y : J → Fin n → E),
      (∀ i j, g.Small (Y i j) B) →
      (∀ v, Solves (liftRows σ A) v ↔ Solves Y v) →
      (∃ v, v ≠ 0 ∧ Solves Y v) →
      ∃ c : Fin n → K, c ≠ 0 ∧ Solves Y (σ ∘ c) ∧ ∀ j, g.Small (σ (c j)) C := by
  induction n generalizing B with
  | zero =>
    exact ⟨0,fun _ _ _ _ ⟨_,hne,_⟩ => (hne (Subsingleton.elim _ _)).elim⟩
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih (Real.log 2 + (B + (B+B+B)))
    let D := Real.log n + n * (C+B) + B
    refine ⟨max 0 (max C D),?_⟩
    intro I J A Y hY he hdep
    by_cases hf : ∀ i, Y i 0 = 0
    · refine ⟨extend 1 0,fun h => one_ne_zero (show (1:K) = 0 from congrFun h 0),?_,?_⟩
      · rw [lift_extend,map_one,show σ ∘ (0 : Fin n → K) = 0 by ext; simp]
        exact (free_column Y).mpr hf
      · intro j
        cases j using Fin.cases with
        | zero =>
          rw [show extend 1 (0 : Fin n → K) 0 = 1 from rfl,map_one]
          exact g.small_one.mono (le_max_left ..)
        | succ j =>
          rw [show extend 1 (0 : Fin n → K) j.succ = 0 from rfl,map_zero]
          exact g.small_zero.mono (le_max_left ..)
    obtain ⟨q,hq⟩ := not_forall.mp hf
    obtain ⟨p,hp⟩ := not_forall.mp (show ¬ ∀ i, liftRows σ A i 0 = 0 from
      fun h => hf ((free_column Y).mp ((he _).mp ((free_column _).mpr h))))
    have same (v) : Solves (liftRows σ (eliminate A p)) v ↔ Solves (eliminate Y q) v := by
      rw [lift_eliminate,eliminate_iff _ _ hp,eliminate_iff _ _ hq]
      exact exists_congr fun _ => he _
    obtain ⟨v,hv,hsol⟩ := hdep
    obtain ⟨c,hn,hc,hb⟩ := hC (eliminate A p) (eliminate Y q) (fun i j =>
      (hY i j.succ).sub (((hY i 0).div (hY q 0)).mul (hY q j.succ)))
      same (eliminate_nonzero Y q hq v hv hsol)
    let x := first A p c
    have hrow : Solves Y (extend (σ x) (σ ∘ c)) := by
      apply (he _).mp
      apply (row_iff _ p hp _ _).mpr
      exact ⟨lift_first σ A p c,by rw [← lift_eliminate]; exact (same _).mpr hc⟩
    have hx : g.Small (σ x) D := by
      rw [((row_iff Y q hq _ _).mp hrow).1]
      exact (small_sum (a := fun j => σ (c j) * Y q j.succ)
        (fun j => (hb j).mul (hY q j.succ))).neg.div (hY q 0)
    refine ⟨extend x c,?_,by rwa [lift_extend],?_⟩
    · intro h
      exact hn (funext fun j => show c j = 0 from congrFun h j.succ)
    · intro j
      cases j using Fin.cases with
      | zero => exact hx.mono ((le_max_right _ _).trans (le_max_right _ _))
      | succ j => exact (hb j).mono ((le_max_left _ _).trans (le_max_right _ _))

theorem finite_equations (n : ℕ) (B : ℝ) :
    ∃ S : Set (Fin n → K), S.Finite ∧ ∀ {I : Type} {m : ℕ} (A : I → Fin n → K)
      (Y : Fin m → Fin n → E), m < n →
      (∀ i, Y i ≠ 0 → g.Projective (Y i) B) →
      (∀ v, Solves (liftRows (algebraMap K E) A) v ↔ Solves Y v) →
      ∃ c ∈ S, c ≠ 0 ∧ Solves A c := by
  let σ := algebraMap K E
  obtain ⟨C,hC⟩ := g.small_relation σ n (max 0 B)
  refine ⟨{c | ∀ i, g.Small (σ (c i)) C},Set.Finite.pi' (fun _ => g.northcott C),?_⟩
  intro I m A Y hm hh he
  obtain ⟨Z,hz,heq⟩ := g.normalize_rows Y hh
  have h₁ (v) := (he v).trans (heq v)
  obtain ⟨c,hc,hs,hb⟩ := hC A Z hz h₁ (dependent hm Z)
  refine ⟨c,hb,hc,fun i => ?_⟩
  apply σ.injective
  simpa only [map_sum,map_mul,map_zero,liftRows,Function.comp_apply] using (h₁ _).mpr hs i

end DML.Specialization.Geometric
