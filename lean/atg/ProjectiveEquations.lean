module

public import SmallEquation

/-! One finite list of ground-field equations suffices for all
systems of bounded projective row height and deficient rank, when
their nullspaces are defined over the ground field. -/
@[expose] public noncomputable section
namespace DML.Equations
open OAI.NumberTheory.Transcendence.Arith
open Set

theorem dependent {F : Type} [Field F] {m n : ℕ} (h : m < n) (A : Fin m → Fin n → F) :
    ∃ c, c ≠ 0 ∧ Solves A c := by
  let L : (Fin n → F) →ₗ[F] (Fin m → F) :=
    { toFun := fun c i => ∑ j, c j * A i j
      map_add' := fun x y => funext fun i => by simp [add_mul,Finset.sum_add_distrib]
      map_smul' := fun a x => funext fun i => by simp [Finset.mul_sum,mul_assoc] }
  by_contra! bad
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).mpr
    (fun c e => of_not_not fun hc => bad c hc (congrFun e))
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at hh
  exact h.not_ge hh

variable {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {n : ℕ}

theorem ratio_bound (v : Fin n → F) (i j : Fin n) (hi : v i ≠ 0) :
    height ((v i)⁻¹ * v j) ≤ projectiveHeight v := by
  let y := fun k => (v i)⁻¹ * v k
  have he : projectiveHeight y = projectiveHeight v :=
    projectiveHeight_mul (finite_range _) (inv_ne_zero hi)
  rw [← he,← affineHeight_const (ι := Unit)]
  apply projectiveHeight_mono (finite_range _)
  rintro _ ⟨(_|_),rfl⟩
  · exact ⟨i,inv_mul_cancel₀ hi⟩
  · exact ⟨j,rfl⟩

theorem normalize_rows {I : Type} (A : I → Fin n → F) {B : ℝ}
    (h : ∀ i, A i ≠ 0 → projectiveHeight (A i) ≤ B) :
    ∃ Y : I → Fin n → F, (∀ i j, height (Y i j) ≤ max 0 B) ∧
      ∀ v, Solves A v ↔ Solves Y v := by
  classical
  have row (i : I) : ∃ a : F, a ≠ 0 ∧ ∀ j, height (a * A i j) ≤ max 0 B := by
    by_cases h0 : A i = 0
    · exact ⟨1,one_ne_zero,fun _ => by simp [h0]⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h0
    exact ⟨_,inv_ne_zero hk,fun j =>
      (ratio_bound _ k j hk).trans ((h i h0).trans (le_max_right _ _))⟩
  choose a ha hb using row
  refine ⟨fun i j => a i * A i j,hb,fun v => forall_congr' fun i => ?_⟩
  have e : ∑ j, v j * (a i * A i j) = a i * ∑ j, v j * A i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm ..
  rw [e,mul_eq_zero,or_iff_right (ha i)]

variable {K : Type} [Field K] [NumberField K] (σ : K →+* F)
include σ

theorem finite_equations (n : ℕ) (B : ℝ) :
    ∃ S : Set (Fin n → K), S.Finite ∧ ∀ {I : Type} {m : ℕ} (A : I → Fin n → K)
      (Y : Fin m → Fin n → F), m < n →
      (∀ i, Y i ≠ 0 → projectiveHeight (Y i) ≤ B) →
      (∀ v, Solves (liftRows σ A) v ↔ Solves Y v) →
      ∃ c ∈ S, c ≠ 0 ∧ Solves A c := by
  obtain ⟨C,hC⟩ := small_relation σ n (max 0 B)
  refine ⟨{c | ∀ i, height (c i) ≤ C},Set.Finite.pi' (fun _ => finite_height C),?_⟩
  intro I m A Y hm hh he
  obtain ⟨Z,hz,heq⟩ := normalize_rows Y hh
  have h₁ (v) := (he v).trans (heq v)
  obtain ⟨c,hc,hs,hb⟩ := hC A Z hz h₁ (dependent hm Z)
  refine ⟨c,hb,hc,fun i => ?_⟩
  apply σ.injective
  simpa only [map_sum,map_mul,map_zero,liftRows,Function.comp_apply] using (h₁ _).mpr hs i

end DML.Equations
