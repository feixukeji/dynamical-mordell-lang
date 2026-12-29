module

public import ProjectionForms

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

private theorem proportional_of_det {K : Type} [Field K] (r s : Fin 2 → K)
    (hr : r 0 ≠ 0 ∨ r 1 ≠ 0) (hs : s 0 ≠ 0 ∨ s 1 ≠ 0)
    (he : r 1 * s 0 - r 0 * s 1 = 0) :
    ∃ c : Kˣ, ∀ i : Fin 2, r i = (c : K) * s i := by
  classical
  by_cases h : s 0 = 0
  · have hs' : s 1 ≠ 0 := hs.resolve_left (not_not_intro h)
    have hr' : r 1 ≠ 0 := by
      intro hh
      have : r 0 = 0 := (mul_eq_zero.mp (by rw [h, hh] at he; simpa using he : r 0 * s 1 = 0)).resolve_right hs'
      exact hr.elim (fun h₀ => h₀ this) (fun h₁ => h₁ hh)
    refine ⟨Units.mk0 (r 1 / s 1) (div_ne_zero hr' hs'), ?_⟩
    intro i
    fin_cases i
    · have hh : r 0 = 0 :=
        (mul_eq_zero.mp (by rw [h] at he; simpa using he : r 0 * s 1 = 0)).resolve_right hs'
      simp [h, hh]
    · exact (div_mul_cancel₀ _ hs').symm
  · have hr' : r 0 ≠ 0 := by
      intro hh
      have hh' : r 1 = 0 := (mul_eq_zero.mp (by rw [hh] at he; simpa using he : r 1 * s 0 = 0)).resolve_right h
      exact hr.elim (fun h₀ => h₀ hh) (fun h₁ => h₁ hh')
    refine ⟨Units.mk0 (r 0 / s 0) (div_ne_zero hr' h), ?_⟩
    intro i
    fin_cases i
    · exact (div_mul_cancel₀ _ h).symm
    · change r 1 = r 0 / s 0 * s 1
      apply (mul_right_cancel₀ h)
      field_simp
      linear_combination he

set_option backward.isDefEq.respectTransparency false in
private theorem value_linear {K : Type} [Field K] (x : (space K).pt K)
    (hx : x.hom ≫ base K = 𝟙 _) (a b : Fin 3 → K) (r s : K) :
    x.eval (linearSection (r • a + s • b)) =
      r * x.eval (linearSection a) + s * x.eval (linearSection b) := by
  have he (c : Fin 3 → K) : x.eval (linearSection c) =
      ∑ i, c i * x.eval (PSpace.relX (Sp K) i) :=
    DML.Equations.evaluate _ _ _ _ hx
  simp only [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

private theorem nonunit_value {K : Type} [Field K] (x : (space K).pt K)
    (t : (space K).Raw) : ¬ IsUnit (t x.support) ↔ x.eval t = 0 := by
  rw [Scheme.pt.eval_eq_zero_iff]
  exact mem_nonunits_iff.symm

set_option backward.isDefEq.respectTransparency false in
theorem ray_coordinates {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (p : space K) (hp : IsClosed {p}) (a b : Fin 3 → K)
    (ha : ∀ z : space K, (¬ IsUnit (linearSection a z) ∧ ¬ IsUnit (linearSection b z)) ↔ z = p)
    (hab : ∀ α β : K, α ≠ 0 ∨ β ≠ 0 → α • a + β • b ≠ 0)
    (u v : Sp K ⟶ space K) (hu : u ≫ base K = 𝟙 _) (hv : v ≫ base K = 𝟙 _)
    (hx : (⟨u⟩ : (space K).pt K).support ≠ p)
    (hy : (⟨v⟩ : (space K).pt K).support ≠ p) :
    (∃ c : Kˣ, ∀ i : Fin 2,
      (⟨u⟩ : (space K).pt K).eval (linearSection (![a,b] i)) =
        (c : K) * (⟨v⟩ : (space K).pt K).eval (linearSection (![a,b] i))) ↔
      ∃ l : Line K, p ∈ l.carrier ∧
        (⟨u⟩ : (space K).pt K).support ∈ l.carrier ∧
        (⟨v⟩ : (space K).pt K).support ∈ l.carrier := by
  classical
  let x : (space K).pt K := ⟨u⟩
  let y : (space K).pt K := ⟨v⟩
  let r : Fin 2 → K := fun i => x.eval (linearSection (![a,b] i))
  let s : Fin 2 → K := fun i => y.eval (linearSection (![a,b] i))
  have hx' : x.support ≠ p := hx
  have hy' : y.support ≠ p := hy
  have hr : r 0 ≠ 0 ∨ r 1 ≠ 0 := by
    by_contra! hh
    apply hx'
    apply (ha _).mp
    exact ⟨(nonunit_value x _).mpr hh.1, (nonunit_value x _).mpr hh.2⟩
  have hs : s 0 ≠ 0 ∨ s 1 ≠ 0 := by
    by_contra! hh
    apply hy'
    apply (ha _).mp
    exact ⟨(nonunit_value y _).mpr hh.1, (nonunit_value y _).mpr hh.2⟩
  let P : (space K).pt K := ⟨pointOfClosedPoint (base K) p hp⟩
  have hP : P.support = p := pointOfClosedPoint_apply _ _ _ _
  have hPo : P.hom ≫ base K = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have haP : P.eval (linearSection a) = 0 := (nonunit_value P _).mp
    (by rw [hP]; exact ((ha p).mpr rfl).1)
  have hbP : P.eval (linearSection b) = 0 := (nonunit_value P _).mp
    (by rw [hP]; exact ((ha p).mpr rfl).2)
  change (∃ c : Kˣ, ∀ i : Fin 2, r i = (c : K) * s i) ↔ _
  constructor
  · rintro ⟨c, hc⟩
    let d := r 1 • a + (-r 0) • b
    have hd : d ≠ 0 := hab _ _ (by
      rcases hr with h | h
      · exact Or.inr (neg_ne_zero.mpr h)
      · exact Or.inl h)
    obtain ⟨l, hl⟩ := Line.of_combination d hd
    have hl' (z : space K) : ¬ IsUnit (linearSection d z) ↔ z ∈ l.carrier := hl z
    refine ⟨l, ?_, ?_, ?_⟩
    · apply (hl' p).mp
      rw [← hP, nonunit_value]
      change P.eval (linearSection (r 1 • a + (-r 0) • b)) = 0
      rw [value_linear P hPo, haP, hbP]
      simp
    · apply (hl' _).mp
      change ¬ IsUnit (linearSection d x.support)
      rw [nonunit_value]
      change x.eval (linearSection (r 1 • a + (-r 0) • b)) = 0
      rw [value_linear x hu]
      change r 1 * r 0 + -r 0 * r 1 = 0
      ring
    · apply (hl' _).mp
      change ¬ IsUnit (linearSection d y.support)
      rw [nonunit_value]
      change y.eval (linearSection (r 1 • a + (-r 0) • b)) = 0
      rw [value_linear y hv]
      change r 1 * s 0 + -r 0 * s 1 = 0
      rw [hc 0, hc 1]
      ring
  · rintro ⟨m, hmp, hmx, hmy⟩
    let d := r 1 • a + (-r 0) • b
    have hd : d ≠ 0 := hab _ _ (by
      rcases hr with h | h
      · exact Or.inr (neg_ne_zero.mpr h)
      · exact Or.inl h)
    obtain ⟨l, hl⟩ := Line.of_combination d hd
    have hl' (z : space K) : ¬ IsUnit (linearSection d z) ↔ z ∈ l.carrier := hl z
    have hlp : p ∈ l.carrier := (hl' _).mp (by
      rw [← hP, nonunit_value]
      change P.eval (linearSection (r 1 • a + (-r 0) • b)) = 0
      rw [value_linear P hPo, haP, hbP]
      simp)
    have hlx : x.support ∈ l.carrier := (hl' _).mp (by
      rw [nonunit_value]
      change x.eval (linearSection (r 1 • a + (-r 0) • b)) = 0
      rw [value_linear x hu]
      change r 1 * r 0 + -r 0 * r 1 = 0
      ring)
    have heq := Line.pair_unique l m hp hx'.symm hlp hlx hmp hmx
    have hly : y.support ∈ l.carrier := heq.symm ▸ hmy
    have hy0 := (nonunit_value y _).mp ((hl' _).mpr hly)
    change y.eval (linearSection (r 1 • a + (-r 0) • b)) = 0 at hy0
    rw [value_linear y hv] at hy0
    change r 1 * s 0 + -r 0 * s 1 = 0 at hy0
    exact proportional_of_det r s hr hs (by linear_combination hy0)

end DML.ProjectivePlane
