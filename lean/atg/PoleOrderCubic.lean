import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

namespace DML.CubicField

variable {k F G ι : Type} [Field k] [Field F] [Algebra k F]
    [LinearOrderedCommMonoidWithZero G] [Nontrivial G] (v : Valuation F G)

/-- Elements of pairwise distinct valuation are independent over the constants. -/
theorem independent_of_distinct_values
    (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    (w : ι → F) (hn : ∀ i, w i ≠ 0)
    (hi : Function.Injective (fun i => v (w i))) : LinearIndependent k w := by
  classical
  rw [linearIndependent_iff']
  intro s c hs i his
  by_contra hci
  let t := s.filter (fun j => c j ≠ 0)
  have hit : i ∈ t := Finset.mem_filter.mpr ⟨his, hci⟩
  obtain ⟨j, hj, hjmax⟩ := t.exists_max_image (fun j => v (w j)) ⟨i, hit⟩
  have hc' (l : ι) (hl : l ∈ t) : v (c l • w l) = v (w l) := by
    rw [Algebra.smul_def, v.map_mul, hc _ (Finset.mem_filter.mp hl).2, one_mul]
  have hsum : ∑ l ∈ t, c l • w l = 0 := by
    rw [← hs]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro l hl hlt
    have : c l = 0 := by
      by_contra hn
      exact hlt (Finset.mem_filter.mpr ⟨hl, hn⟩)
    simp [this]
  have hlt : ∀ l ∈ t \ {j}, v (c l • w l) < v (c j • w j) := by
    intro l hl
    have hlt' : l ∈ t := (Finset.mem_sdiff.mp hl).1
    have hne : l ≠ j := by simpa using (Finset.mem_sdiff.mp hl).2
    rw [hc' l hlt', hc' j hj]
    exact lt_of_le_of_ne (hjmax l hlt') (fun he => hne (hi he))
  have he := v.map_sum_eq_of_lt hj hlt
  rw [hsum, v.map_zero, hc' j hj] at he
  exact (v.ne_zero_iff.mpr (hn j)) he.symm

end DML.CubicField


namespace DML.CubicField

def cubicMonomials {F : Type} [Field F] (x y : F) : Fin 6 → F :=
  ![1, x, y, x^2, x*y, x^3]

def cubicWeights : Fin 6 → ℕ := ![0, 2, 3, 4, 5, 6]

lemma cubicWeights_injective : Function.Injective cubicWeights := by decide

section

variable {k F G : Type} [Field k] [Field F] [Algebra k F]
    [LinearOrderedCommMonoidWithZero G] [Nontrivial G]
    (v : Valuation F G) {q : G} {x y : F}

omit [Nontrivial G] in
lemma cubicMonomials_value (hx : v x = q^2) (hy : v y = q^3) (i : Fin 6) :
    v (cubicMonomials x y i) = q ^ cubicWeights i := by
  fin_cases i <;> simp [cubicMonomials, cubicWeights, v.map_mul, v.map_pow, hx, hy,
    ← pow_add, ← pow_mul]

lemma cubicMonomials_independent
    (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    (hq : q ≠ 0) (hq' : Function.Injective (fun n : ℕ => q^n))
    (hx : v x = q^2) (hy : v y = q^3) :
    LinearIndependent k (cubicMonomials x y) := by
  apply independent_of_distinct_values v hc
  · intro i
    apply v.ne_zero_iff.mp
    rw [cubicMonomials_value v hx hy]
    exact pow_ne_zero _ hq
  · intro i j h
    change v (cubicMonomials x y i) = v (cubicMonomials x y j) at h
    rw [cubicMonomials_value v hx hy, cubicMonomials_value v hx hy] at h
    exact cubicWeights_injective (hq' h)

end
end DML.CubicField


namespace DML.CubicField

/-- A six-dimensional pole space forces the Weierstrass relation. -/
theorem cubic_relation_of_finrank {k F G : Type} [Field k] [Field F] [Algebra k F]
    [LinearOrderedCommMonoidWithZero G] [Nontrivial G] (v : Valuation F G)
    (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    {q : G} (hq : q ≠ 0) (hq' : Function.Injective (fun n : ℕ => q^n))
    {x y : F} (hx : v x = q^2) (hy : v y = q^3)
    (V : Submodule k F) [Module.Finite k V] (hd : Module.finrank k V ≤ 6)
    (hm : ∀ i, cubicMonomials x y i ∈ V) (hy2 : y^2 ∈ V) :
    ∃ a b c d e f : k,
      y^2 = algebraMap k F a + algebraMap k F b * x + algebraMap k F c * y +
        algebraMap k F d * x^2 + algebraMap k F e * (x*y) + algebraMap k F f * x^3 := by
  classical
  have hi := cubicMonomials_independent v hc hq hq' hx hy
  let W := Submodule.span k (Set.range (cubicMonomials x y))
  have hle : W ≤ V := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hm i)
  have heq : W = V := Submodule.eq_of_le_of_finrank_le hle (by
    change Module.finrank k V ≤ Module.finrank k ↥(Submodule.span k (Set.range (cubicMonomials x y)))
    rw [finrank_span_eq_card hi]
    simpa using hd)
  have hyw : y^2 ∈ W := heq.symm ▸ hy2
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hyw
  refine ⟨a 0, a 1, a 2, a 3, a 4, a 5, ?_⟩
  simpa [Fin.sum_univ_six, cubicMonomials, Algebra.smul_def] using ha.symm

end DML.CubicField


namespace DML.CubicField

section
variable {k F G : Type} [Field k] [Field F] [Algebra k F]
    [LinearOrderedCommMonoidWithZero G] (v : Valuation F G)

lemma value_const_mul_lt
    (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    {m : F} {g : G} (hm : v m < g) (a : k) :
    v (algebraMap k F a * m) < g := by
  by_cases ha : a = 0
  · simpa [ha] using (lt_of_le_of_lt zero_le hm)
  · rwa [v.map_mul, hc a ha, one_mul]

/-- The coefficient of the cube is nonzero, as the other terms have smaller pole order. -/
theorem cubic_coefficient_ne_zero
    (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    {q : G} (hq : 1 < q) {x y : F} (hx : v x = q^2) (hy : v y = q^3)
    {a b c d e f : k}
    (he : y^2 = algebraMap k F a + algebraMap k F b * x + algebraMap k F c * y +
      algebraMap k F d * x^2 + algebraMap k F e * (x*y) + algebraMap k F f * x^3) :
    f ≠ 0 := by
  intro hf
  have hlt {n : ℕ} (hn : n < 6) : q^n < q^6 := pow_lt_pow_right₀ hq hn
  have h0 : v (algebraMap k F a) < q^6 := by
    simpa using value_const_mul_lt v hc (show v (1 : F) < q^6 by simpa using hlt (by decide : 0 < 6)) a
  have h1 : v (algebraMap k F b * x) < q^6 :=
    value_const_mul_lt v hc (hx ▸ hlt (by decide : 2 < 6)) b
  have h2 : v (algebraMap k F c * y) < q^6 :=
    value_const_mul_lt v hc (hy ▸ hlt (by decide : 3 < 6)) c
  have h3 : v (algebraMap k F d * x^2) < q^6 :=
    value_const_mul_lt v hc (by rw [v.map_pow, hx, ← pow_mul]; exact hlt (by decide : 4 < 6)) d
  have h4 : v (algebraMap k F e * (x*y)) < q^6 :=
    value_const_mul_lt v hc (by rw [v.map_mul, hx, hy, ← pow_add]; exact hlt (by decide : 5 < 6)) e
  have hh := v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt h0 h1) h2) h3) h4
  rw [hf, map_zero, zero_mul, add_zero] at he
  rw [← he, v.map_pow, hy, ← pow_mul] at hh
  exact (lt_irrefl _ hh)

end
end DML.CubicField


namespace DML.CubicField

open scoped IntermediateField

/-- Complete the square and shift the abscissa in a cubic relation. The two
    resulting coordinates generate a field containing the original coordinates. -/
theorem exists_short_relation {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
    {x y : F} {a b c d e f : k} (hf : f ≠ 0)
    (he : y^2 = algebraMap k F a + algebraMap k F b * x + algebraMap k F c * y +
      algebraMap k F d * x^2 + algebraMap k F e * (x*y) + algebraMap k F f * x^3) :
    ∃ (X Y : F) (A B : k),
      Y^2 = X^3 + algebraMap k F A * X + algebraMap k F B ∧
      x ∈ k⟮X, Y⟯ ∧ y ∈ k⟮X, Y⟯ := by
  let C := algebraMap k F
  let p := 4*d + e^2
  let r := 2*b + c*e
  let s := 4*a + c^2
  let X := C (36*f) * x + C (3*p)
  let Y := C (108*f) * (2*y - C c - C e*x)
  let A := 648*f*r - 27*p^2
  let B := 11664*f^2*s - 1944*f*r*p + 54*p^3
  have eqn : Y^2 = X^3 + C A * X + C B := by
    dsimp only [Y, X, A, B, p, r, s, C]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (46656 * (algebraMap k F f)^2) * he
  let M := k⟮X, Y⟯
  have hX : X ∈ M := IntermediateField.subset_adjoin k _ (by simp)
  have hY : Y ∈ M := IntermediateField.subset_adjoin k _ (by simp)
  have hf' : C (36*f) ≠ 0 := (map_ne_zero C).mpr (mul_ne_zero (by norm_num) hf)
  have hx : x ∈ M := by
    have he' : x = (X - C (3*p)) / C (36*f) := by
      dsimp only [X]
      field_simp
      ring
    rw [he']
    exact M.div_mem (M.sub_mem hX (M.algebraMap_mem _)) (M.algebraMap_mem _)
  have hy : y ∈ M := by
    have hf'' : C (108*f) ≠ 0 := (map_ne_zero C).mpr (mul_ne_zero (by norm_num) hf)
    have he' : y = (Y / C (108*f) + C c + C e*x) / 2 := by
      have hcancel : Y / C (108*f) = 2*y - C c - C e*x := by
        apply (div_eq_iff hf'').2
        dsimp only [Y]
        ring
      rw [hcancel]
      have h2 : (2 : F) ≠ 0 := by
        simpa only [map_ofNat] using (map_ne_zero C).mpr (by norm_num : (2 : k) ≠ 0)
      apply (eq_div_iff h2).2
      ring
    rw [he']
    exact M.div_mem (M.add_mem (M.add_mem (M.div_mem hY (M.algebraMap_mem _))
      (M.algebraMap_mem _)) (M.mul_mem (M.algebraMap_mem _) hx))
      (by simpa only [map_ofNat] using M.algebraMap_mem (2 : k))
  exact ⟨X, Y, A, B, eqn, hx, hy⟩

end DML.CubicField


namespace DML.CubicField

private theorem singular_coefficients {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {a b : k} (h : 4*a^3 + 27*b^2 = 0) : ∃ r, a = -3*r^2 ∧ b = 2*r^3 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-a/3) (show 0 < 2 by decide)
  obtain rfl : a = -3*r^2 := by rw [hr]; field_simp
  have e : b^2 = (2*r^3)^2 := by linear_combination h/27
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq | eq
  · exact ⟨r, rfl, eq⟩
  · exact ⟨-r, by ring, by rw [eq]; ring⟩

/-- A short cubic with a pole of order two and three is nonsingular if the
    ring of functions regular away from the pole admits no simple pole. -/
theorem short_discriminant_ne_zero {k F G : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero G]
    (v : Valuation F G) (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    {q : G} (hq : 1 < q) (R : Subalgebra k F)
    (hsat : ∀ z : F, z^2 ∈ R → z ∈ R)
    (hno : ∀ z : F, z ∈ R → v z ≠ q)
    {X Y : F} (hX : X ∈ R)
    (hx : v X = q^2) (hy : v Y = q^3)
    {A B : k} (he : Y^2 = X^3 + algebraMap k F A * X + algebraMap k F B) :
    4*A^3 + 27*B^2 ≠ 0 := by
  intro hd
  obtain ⟨r, ha, hb⟩ := singular_coefficients hd
  let C := algebraMap k F
  have hc' (c : k) : v (C c) ≤ 1 := by
    by_cases h : c = 0
    · simp [h]
    · exact (hc c h).le
  have hxr : v (X - C r) = q^2 := by
    rw [v.map_sub_eq_of_lt_left, hx]
    exact (hc' r).trans_lt (hx ▸ (by
      simpa using (pow_lt_pow_right₀ hq (show 0 < 2 by decide))))
  have hn : X - C r ≠ 0 := v.ne_zero_iff.mp (by rw [hxr]; exact pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hq)))
  let z := Y / (X - C r)
  have hz : z^2 = X + C (2*r) := by
    have he' := he
    rw [ha, hb] at he'
    simp only [map_mul, map_neg, map_pow, map_ofNat] at he'
    dsimp only [z]
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ hn)).2
    dsimp only [C] at *
    simp only [map_mul, map_ofNat]
    linear_combination he'
  have hzR : z ∈ R := hsat z (hz ▸ R.add_mem hX (R.algebraMap_mem _))
  have hzv : v z = q := by
    dsimp only [z]
    rw [v.map_div, hy, hxr]
    rw [show q^3 = q * q^2 by rw [pow_succ']]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hq)))
  exact hno z hzR hzv

end DML.CubicField


namespace DML.CubicField

open scoped IntermediateField
open Polynomial

/-- An element of odd pole order cannot belong to the field generated by an
    element of pole order two. -/
theorem not_mem_adjoin_of_pole_parity {k F G : Type} [Field k] [Field F] [Algebra k F]
    [LinearOrderedCommGroupWithZero G] (v : Valuation F G)
    (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    {q : G} (hq : 1 < q) {x y : F} (hx : v x = q^2) (hy : v y = q^3) :
    y ∉ k⟮x⟯ := by
  classical
  let _ : v.IsTrivialOn k := ⟨hc⟩
  have hx' : 1 < v x := by
    rw [hx]
    simpa using (pow_lt_pow_right₀ hq (show 0 < 2 by decide))
  have hy0 : y ≠ 0 := by
    apply v.ne_zero_iff.mp
    rw [hy]
    exact pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hq))
  intro h
  obtain ⟨r, s, he⟩ := (IntermediateField.mem_adjoin_simple_iff k y).mp h
  have hs : s ≠ 0 := by
    rintro rfl
    simp at he
    exact hy0 he
  have hr : r ≠ 0 := by
    rintro rfl
    simp at he
    exact hy0 he
  have hpow : Function.Injective (fun n : ℕ => q^n) :=
    pow_right_injective₀ (zero_lt_one.trans hq) (ne_of_gt hq)
  have hv (p : k[X]) (hp : p ≠ 0) : v (p.aeval x) = q^(2*p.natDegree) := by
    rw [Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
      _ hx' hp, hx, ← pow_mul]
  have eq : q^3 = q^(2*r.natDegree) / q^(2*s.natDegree) := by
    rw [← hy, he, v.map_div, hv r hr, hv s hs]
  have hp : q^(3 + 2*s.natDegree) = q^(2*r.natDegree) := by
    rw [pow_add, eq, div_mul_cancel₀]
    exact pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hq))
  have := hpow hp
  omega

/-- A quadratic extension is generated by the second coordinate once it lies
    outside the first coordinate's rational subfield. -/
theorem adjoin_pair_eq_top_of_rank_two {k F : Type} [Field k] [Field F] [Algebra k F]
    {x y : F} (hr : Module.finrank (k⟮x⟯) F = 2) (hy : y ∉ k⟮x⟯) :
    k⟮x, y⟯ = ⊤ := by
  classical
  let M := k⟮x⟯
  let N := k⟮x, y⟯
  have hm : M ≤ N := IntermediateField.adjoin_le_iff.mpr (by
    intro z hz
    have : z = x := by simpa using hz
    subst z
    exact IntermediateField.subset_adjoin k _ (by simp))
  let P : IntermediateField M F := IntermediateField.extendScalars hm
  have hyP : y ∈ P := IntermediateField.subset_adjoin k _ (by simp)
  have hp : P ≠ ⊥ := by
    intro he
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp (show y ∈ (⊥ : IntermediateField M F) from he ▸ hyP)
    exact hy (hz ▸ z.property)
  have hp' : P = ⊤ := by
    let _ : IsSimpleOrder (IntermediateField M F) :=
      IntermediateField.isSimpleOrder_of_finrank_prime M F
        (show Nat.Prime (Module.finrank M F) by rw [hr]; decide)
    exact (eq_bot_or_eq_top P).resolve_left hp
  apply top_unique
  intro z _
  have hz : z ∈ P := by rw [hp']; trivial
  exact hz

end DML.CubicField


namespace DML.CubicField

section
variable {k F G : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
    [LinearOrderedCommGroupWithZero G] (v : Valuation F G)

lemma normalized_values (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    {q : G} (hq : 1 < q) {x y : F} (hx : v x = q^2) (hy : v y = q^3)
    (c d e f : k) (hf : f ≠ 0) :
    v (algebraMap k F (36*f) * x + algebraMap k F (3*(4*d+e^2))) = q^2 ∧
    v (algebraMap k F (108*f) * (2*y - algebraMap k F c - algebraMap k F e*x)) = q^3 := by
  let C := algebraMap k F
  have hc' (a : k) : v (C a) ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hc a ha).le
  have h2 : v (2 : F) = 1 := by
    simpa only [map_ofNat] using hc 2 (by norm_num)
  have hp2 : 1 < q^2 := by simpa using (pow_lt_pow_right₀ hq (show 0 < 2 by decide))
  have hp3 : q^2 < q^3 := pow_lt_pow_right₀ hq (by decide)
  have h36 : (36*f : k) ≠ 0 := mul_ne_zero (by norm_num) hf
  have h108 : (108*f : k) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hvx : v (C (36*f) * x) = q^2 := by rw [v.map_mul, hc _ h36, one_mul, hx]
  have hvy : v (2*y) = q^3 := by rw [v.map_mul, h2, one_mul, hy]
  constructor
  · change v (C (36*f) * x + C (3*(4*d+e^2))) = _
    rw [v.map_add_eq_of_lt_left, hvx]
    exact (hc' _).trans_lt (by rw [hvx]; exact hp2)
  · change v (C (108*f) * (2*y - C c - C e*x)) = _
    have hcx : v (C e*x) ≤ q^2 := by
      rw [v.map_mul, hx]
      simpa using (mul_le_mul_of_nonneg_right (hc' e) zero_le)
    have hsmall : v (C c + C e*x) < v (2*y) := by
      rw [hvy]
      exact (v.map_add _ _).trans_lt (max_lt ((hc' c).trans_lt (hp2.trans hp3))
        (hcx.trans_lt hp3))
    have hsub : v (2*y - C c - C e*x) = q^3 := by
      rw [sub_sub, v.map_sub_eq_of_lt_left hsmall, hvy]
    rw [v.map_mul, hc _ h108, one_mul, hsub]

end
end DML.CubicField


namespace DML.CubicField

open scoped IntermediateField

/-- Pole spaces of the expected dimensions, together with a quadratic
    generating map, give a nonsingular short cubic presentation. -/
theorem cubic_of_pole_data {k F G : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero G]
    (v : Valuation F G) (hc : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    {q : G} (hq : 1 < q) {x y : F} (hx : v x = q^2) (hy : v y = q^3)
    (R : Subalgebra k F) (hsat : ∀ z : F, z^2 ∈ R → z ∈ R)
    (hno : ∀ z : F, z ∈ R → v z ≠ q) (hxR : x ∈ R)
    (V : Submodule k F) [Module.Finite k V] (hd : Module.finrank k V ≤ 6)
    (hm : ∀ i, cubicMonomials x y i ∈ V) (hy2 : y^2 ∈ V)
    (hr : Module.finrank (k⟮x⟯) F = 2) :
    ∃ (X Y : F) (A B : k),
      Y^2 = X^3 + algebraMap k F A * X + algebraMap k F B ∧
      4*A^3 + 27*B^2 ≠ 0 ∧ k⟮X, Y⟯ = ⊤ := by
  classical
  obtain ⟨a,b,c,d,e,f,he⟩ := cubic_relation_of_finrank v hc
    (ne_of_gt (zero_lt_one.trans hq)) (pow_right_injective₀ (zero_lt_one.trans hq) (ne_of_gt hq))
    hx hy V hd hm hy2
  have hf := cubic_coefficient_ne_zero v hc hq hx hy he
  let C := algebraMap k F
  let p := 4*d + e^2
  let r := 2*b + c*e
  let s := 4*a + c^2
  let X := C (36*f) * x + C (3*p)
  let Y := C (108*f) * (2*y - C c - C e*x)
  let A := 648*f*r - 27*p^2
  let B := 11664*f^2*s - 1944*f*r*p + 54*p^3
  have hvals := normalized_values v hc hq hx hy c d e f hf
  have hvX : v X = q^2 := hvals.1
  have hvY : v Y = q^3 := hvals.2
  have hX : X ∈ R := R.add_mem (R.mul_mem (R.algebraMap_mem _) hxR) (R.algebraMap_mem _)
  have eqn : Y^2 = X^3 + C A * X + C B := by
    dsimp only [Y, X, A, B, p, r, s, C]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (46656 * (algebraMap k F f)^2) * he
  have hdisc := short_discriminant_ne_zero v hc hq R hsat hno hX hvX hvY eqn
  have htop : k⟮x, y⟯ = ⊤ := adjoin_pair_eq_top_of_rank_two hr
    (not_mem_adjoin_of_pole_parity v hc hq hx hy)
  let M := k⟮X, Y⟯
  have hXm : X ∈ M := IntermediateField.subset_adjoin k _ (by simp)
  have hYm : Y ∈ M := IntermediateField.subset_adjoin k _ (by simp)
  have hf' : C (36*f) ≠ 0 := (map_ne_zero C).mpr (mul_ne_zero (by norm_num) hf)
  have hxm : x ∈ M := by
    have he' : x = (X - C (3*p)) / C (36*f) := by
      dsimp only [X]
      field_simp
      ring
    rw [he']
    exact M.div_mem (M.sub_mem hXm (M.algebraMap_mem _)) (M.algebraMap_mem _)
  have hym : y ∈ M := by
    have hf'' : C (108*f) ≠ 0 := (map_ne_zero C).mpr (mul_ne_zero (by norm_num) hf)
    have he' : y = (Y / C (108*f) + C c + C e*x) / 2 := by
      have hcancel : Y / C (108*f) = 2*y - C c - C e*x := by
        apply (div_eq_iff hf'').2
        dsimp only [Y]
        ring
      rw [hcancel]
      have h2 : (2 : F) ≠ 0 := by
        simpa only [map_ofNat] using (map_ne_zero C).mpr (by norm_num : (2 : k) ≠ 0)
      apply (eq_div_iff h2).2
      ring
    rw [he']
    exact M.div_mem (M.add_mem (M.add_mem (M.div_mem hYm (M.algebraMap_mem _))
      (M.algebraMap_mem _)) (M.mul_mem (M.algebraMap_mem _) hxm))
      (by simpa only [map_ofNat] using M.algebraMap_mem (2 : k))
  have hM : k⟮x, y⟯ ≤ M := IntermediateField.adjoin_le_iff.mpr (by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hxm
    · have : z = y := Set.mem_singleton_iff.mp hz
      exact this ▸ hym)
  exact ⟨X, Y, A, B, eqn, hdisc, top_unique (htop ▸ hM)⟩

end DML.CubicField
