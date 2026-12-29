import LogObstruction
import UnitDimension
import PicardDecomposition

/-! Closure of the deletion step (`lem:delete`) for Theorem 1.2:
1. Three multiplicatively independent nonzero rational functions (modulo `Kˣ`)
   that are regular and invertible off finitely many contracted curves yield `False`.
2. Consequently, extracting such triples from an infinite `contractedToDense` set
   forces `(contractedToDense t.r.c.f).Finite` (contradicting `t.infinite_contractions`).
3. From a smooth projective compactification `ρ : S ⟶ Sp t.K` with open immersion
   `j : t.r.c.X ⟶ S` and a uniform bound `R` on the Picard rank of `S` (giving
   3 `ℚ`-linearly independent relations among any `R + 3` effective divisors
   supported on pairwise disjoint contracted curves), we deduce the multiplicative
   independence of the 3 rational functions via DVR valuations and close `lem:delete`. -/
noncomputable section

namespace DML

open AlgebraicGeometry CategoryTheory TopologicalSpace Set Function Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry DML.Picard DML.Ramification

section SpecOfSubalgebra

/-- Any `ℤ`-subalgebra of `X.Fn` consisting of functions regular at every point of `X`
induces a morphism `X ⟶ Sp B` pulling back coordinate functions to the inclusion `B ↪ X.Fn`. -/
theorem exists_spFn_of_subalgebra {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (B : Subalgebra ℤ X.Fn) (hB : ∀ x : X, ∀ f : B, f.val ∈ X.fnLocal x) :
    ∃ v : X ⟶ Sp B, ∀ f : B, v.spFn f = f.val := by
  have hreg1 (f : B) : ∀ x : X, (1 : X.Line).Regular x f.val :=
    fun x => regular_one.mpr (hB x f)
  let raw (f : B) : X.Raw := (regular_everywhere_iff.mp (hreg1 f)).choose
  have hraw_reg (f : B) : (1 : X.Line).Reg (raw f) :=
    (regular_everywhere_iff.mp (hreg1 f)).choose_spec.1
  have hraw_gen (f : B) : X.atGen (raw f) = f.val :=
    (regular_everywhere_iff.mp (hreg1 f)).choose_spec.2
  have hraw_regOn (f : B) : X.RegOn Set.univ (raw f) :=
    fun x _ => X.regAt_𝒪.mp ((one_regAt (R := X.𝒪)).mp (hraw_reg f x))
  let sec (f : B) : Γ(X, ⊤) := (hraw_regOn f).sectionOf
  have hgerm (f : B) (x : X) : X.germOs ⊤ x trivial (sec f) = raw f x :=
    (hraw_regOn f).germOs_sectionOf x (Set.mem_univ x)
  have hsec (f : B) : X.toSpecΓ.spCoord (sec f) = raw f :=
    funext fun x => (Scheme.Hom.spCoord_toSpecΓ (sec f) x).trans (hgerm f x)
  have hsp_one : X.toSpecΓ.spCoord (1 : Γ(X, ⊤)) = (1 : X.Raw) :=
    funext fun x => (Scheme.Hom.spCoord_toSpecΓ (1 : Γ(X, ⊤)) x).trans (by simp)
  have hsp_zero : X.toSpecΓ.spCoord (0 : Γ(X, ⊤)) = (0 : X.Raw) :=
    funext fun x => (Scheme.Hom.spCoord_toSpecΓ (0 : Γ(X, ⊤)) x).trans (by simp)
  have hsp_add (a b : Γ(X, ⊤)) : X.toSpecΓ.spCoord (a + b) = X.toSpecΓ.spCoord a + X.toSpecΓ.spCoord b :=
    funext fun x => by
      rw [Pi.add_apply, Scheme.Hom.spCoord_toSpecΓ, Scheme.Hom.spCoord_toSpecΓ,
        Scheme.Hom.spCoord_toSpecΓ, map_add]
  have hsp_mul (a b : Γ(X, ⊤)) : X.toSpecΓ.spCoord (a * b) = X.toSpecΓ.spCoord a * X.toSpecΓ.spCoord b :=
    funext fun x => by
      rw [Pi.mul_apply, Scheme.Hom.spCoord_toSpecΓ, Scheme.Hom.spCoord_toSpecΓ,
        Scheme.Hom.spCoord_toSpecΓ, map_mul]
  let φ : B →+* Γ(X, ⊤) :=
    { toFun := sec
      map_one' := X.germOs_ext fun y _ => by
        rw [hgerm, ← Scheme.Hom.spCoord_toSpecΓ (1 : Γ(X, ⊤)) y, hsp_one]
        exact congrFun (Reg.eq_of_atGen_eq (hraw_reg 1)
          (fun x => (one_regAt (R := X.𝒪)).mpr (X.regAt_𝒪.mpr (X.regAt_one x)))
          ((hraw_gen 1).trans (Subalgebra.coe_one B))) y
      map_zero' := X.germOs_ext fun y _ => by
        rw [hgerm, ← Scheme.Hom.spCoord_toSpecΓ (0 : Γ(X, ⊤)) y, hsp_zero]
        exact congrFun (Reg.eq_of_atGen_eq (hraw_reg 0)
          (fun x => (one_regAt (R := X.𝒪)).mpr (X.regAt_𝒪.mpr (X.regAt_zero x)))
          ((hraw_gen 0).trans (Subalgebra.coe_zero B))) y
      map_add' := fun f g => X.germOs_ext fun y _ => by
        rw [hgerm, ← Scheme.Hom.spCoord_toSpecΓ (sec f + sec g) y, hsp_add, Pi.add_apply, hsec, hsec]
        exact congrFun (Reg.eq_of_atGen_eq (hraw_reg (f + g)) ((hraw_reg f).add (hraw_reg g))
          (by rw [hraw_gen, Subalgebra.coe_add, map_add, hraw_gen, hraw_gen])) y
      map_mul' := fun f g => X.germOs_ext fun y _ => by
        rw [hgerm, ← Scheme.Hom.spCoord_toSpecΓ (sec f * sec g) y, hsp_mul, Pi.mul_apply, hsec, hsec]
        have hmul_reg : (1 : X.Line).Reg (raw f * raw g) := fun x =>
          (one_regAt (R := X.𝒪)).mp (by
            simpa only [one_mul] using ((hraw_reg f).mul (hraw_reg g)) x)
        exact congrFun (Reg.eq_of_atGen_eq (hraw_reg (f * g)) hmul_reg
          (by rw [hraw_gen, Subalgebra.coe_mul, map_mul, hraw_gen, hraw_gen])) y }
  refine ⟨X.toSpecΓ ≫ Sp.map φ, fun f => ?_⟩
  rw [Scheme.Hom.spFn_apply, Scheme.Hom.spCoord_comp_map]
  change X.atGen (X.toSpecΓ.spCoord (sec f)) = f.val
  rw [hsec]
  exact hraw_gen f

end SpecOfSubalgebra

section ThreeContractedFunctions

/-- Three nonzero rational functions on `t.r.c.X` that are regular and invertible off
finitely many contracted curves and multiplicatively independent modulo `t.Kˣ` yield `False`. -/
theorem ArithmeticCandidate.false_of_three_contracted_functions (t : ArithmeticCandidate)
    {S_fin : Set t.r.c.X} (hS_fin : S_fin.Finite)
    (hS_sub : S_fin ⊆ contractedToDense t.r.c.f)
    (u : Fin 3 → t.r.c.X.Fn) (hu : ∀ i, u i ≠ 0)
    (hunit : ∀ i x, x ∉ ⋃ z ∈ S_fin, closure {z} →
      u i ∈ t.r.c.X.fnLocal x ∧ (u i)⁻¹ ∈ t.r.c.X.fnLocal x)
    (hind : ∀ e d : Fin 3 →₀ ℕ, e ≠ d →
      ¬ ∃ r : t.K, r ≠ 0 ∧ ∏ i, (u i) ^ (e i) = t.r.c.π.spFn r * ∏ i, (u i) ^ (d i)) :
    False := by
  let D : Set t.r.c.X := ⋃ z ∈ S_fin, closure {z}
  have hD : IsClosed D := hS_fin.isClosed_biUnion fun _ _ => isClosed_closure
  let U : t.r.c.X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
  have hthin : ThinBoundary t.r.c.f (U : Set t.r.c.X)ᶜ := by
    change ThinBoundary t.r.c.f Dᶜᶜ
    rw [compl_compl]
    exact t.thin_contractions hS_fin hS_sub
  have hne : (U : Set t.r.c.X).Nonempty := by
    by_contra hn
    apply Sparse.not_all
    exact (t.r.c.sparse_boundary hthin).mono fun i _ hsub =>
      hn ((t.r.c.chain.layer i).minimal.irreducible.nonempty.mono hsub)
  have : Nonempty U.toScheme := Set.nonempty_coe_sort.mpr hne
  have := isIntegral_of_isOpenImmersion U.ι
  have := Opens.isDominant_ι (U.isOpen.dense hne)
  let uU : Fin 3 → U.toScheme.Fn := fun i => U.ι.mapFn (u i)
  let B : Subalgebra ℤ U.toScheme.Fn :=
    Algebra.adjoin ℤ (range uU ∪ range (fun i => (uU i)⁻¹))
  have hB (x : U.toScheme) (f : B) : f.val ∈ U.toScheme.fnLocal x := by
    refine Algebra.adjoin_induction (s := range uU ∪ range (fun i => (uU i)⁻¹))
      (p := fun y _ => y ∈ U.toScheme.fnLocal x) ?_ ?_ ?_ ?_ f.property
    · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact U.ι.mapFn_mem (hunit i x.val x.property).1
      · dsimp only
        rw [← map_inv₀]
        exact U.ι.mapFn_mem (hunit i x.val x.property).2
    · intro n
      exact intCast_mem (U.toScheme.fnLocal x) n
    · intro a b _ _ ha hb; exact (U.toScheme.fnLocal x).add_mem ha hb
    · intro a b _ _ ha hb; exact (U.toScheme.fnLocal x).mul_mem ha hb
  obtain ⟨v, hv⟩ := exists_spFn_of_subalgebra B hB
  have huU_ne (i : Fin 3) : uU i ≠ 0 :=
    (map_ne_zero_iff U.ι.mapFn U.ι.mapFn.injective).mpr (hu i)
  let b : Fin 3 → Bˣ := fun i =>
    { val := ⟨uU i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩
      inv := ⟨(uU i)⁻¹, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ (huU_ne i))
      inv_val := Subtype.ext (inv_mul_cancel₀ (huU_ne i)) }
  obtain ⟨e, d, hed, r, hr, heq⟩ := t.three_units hthin v b
  apply hind e d hed
  refine ⟨r, hr, U.ι.mapFn.injective ?_⟩
  have hb (m : Fin 3 →₀ ℕ) :
      v.spFn (↑(∏ i, b i ^ m i) : B) = U.ι.mapFn (∏ i, (u i) ^ (m i)) := by
    rw [Units.coe_prod, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Units.val_pow_eq_pow_val, map_pow, map_pow, hv]
  rw [hb, hb, U.ι.spFn_comp, ← map_mul] at heq
  exact heq

/-- Rational-function reduction for `lem:delete`: if assuming `(contractedToDense t.r.c.f).Infinite`
produces three multiplicatively independent rational functions regular and invertible off
finitely many contracted curves, then `contractedToDense t.r.c.f` must be finite. -/
theorem ArithmeticCandidate.finite_contractedToDense_of_three_functions (t : ArithmeticCandidate)
    (h : (contractedToDense t.r.c.f).Infinite →
      ∃ (S_fin : Set t.r.c.X) (u : Fin 3 → t.r.c.X.Fn),
        S_fin.Finite ∧ S_fin ⊆ contractedToDense t.r.c.f ∧
        (∀ i, u i ≠ 0) ∧
        (∀ i x, x ∉ ⋃ z ∈ S_fin, closure {z} →
          u i ∈ t.r.c.X.fnLocal x ∧ (u i)⁻¹ ∈ t.r.c.X.fnLocal x) ∧
        (∀ e d : Fin 3 →₀ ℕ, e ≠ d →
          ¬ ∃ r : t.K, r ≠ 0 ∧ ∏ i, (u i) ^ (e i) = t.r.c.π.spFn r * ∏ i, (u i) ^ (d i))) :
    (contractedToDense t.r.c.f).Finite :=
  Set.not_infinite.mp fun hinf => by
    obtain ⟨S_fin, u, hS_fin, hS_sub, hu, hunit, hind⟩ := h hinf
    exact t.false_of_three_contracted_functions hS_fin hS_sub u hu hunit hind

/-- Birational contradiction form immediately closing Theorem 1.2 from the rational-function
deletion hypothesis. -/
theorem ArithmeticCandidate.false_of_birat_three_functions (t : ArithmeticCandidate)
    (hb : Birat t.r.c.f)
    (h : (contractedToDense t.r.c.f).Infinite →
      ∃ (S_fin : Set t.r.c.X) (u : Fin 3 → t.r.c.X.Fn),
        S_fin.Finite ∧ S_fin ⊆ contractedToDense t.r.c.f ∧
        (∀ i, u i ≠ 0) ∧
        (∀ i x, x ∉ ⋃ z ∈ S_fin, closure {z} →
          u i ∈ t.r.c.X.fnLocal x ∧ (u i)⁻¹ ∈ t.r.c.X.fnLocal x) ∧
        (∀ e d : Fin 3 →₀ ℕ, e ≠ d →
          ¬ ∃ r : t.K, r ≠ 0 ∧ ∏ i, (u i) ^ (e i) = t.r.c.π.spFn r * ∏ i, (u i) ^ (d i))) :
    False :=
  t.infinite_contractions hb (t.finite_contractedToDense_of_three_functions h)

end ThreeContractedFunctions

section PrimeValuation

variable {K : Type} [Field K] {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (ρ : S ⟶ Sp K) [IsProjective ρ] [Smooth ρ] (dimS : topologicalKrullDim S = 2)

include ρ dimS in
/-- Valuation at a height-1 point of a smooth projective surface `S / K`. -/
def ordPrime (y : S) (hy : Order.height y = 1) (a : S.Fn) : ℤ :=
  open Classical in
  if ha : a = 0 then 0 else
    have := dvr_prime (rank_two ρ dimS) y hy
    (local_strip (prime_parameter ρ dimS hy) ha).choose

omit [IsProjective ρ] in
theorem localUnit_div_pow_ordPrime {y : S} (hy : Order.height y = 1) {a : S.Fn} (ha : a ≠ 0) :
    LocalUnit y (a / (S.toFn y (primeEquation y y)) ^ ordPrime ρ dimS y hy a) := by
  classical
  have := dvr_prime (rank_two ρ dimS) y hy
  have h := (local_strip (prime_parameter ρ dimS hy) ha).choose_spec
  simp only [ordPrime, ha, ↓reduceDIte]
  exact h

omit [IsProjective ρ] in
theorem ordPrime_eq_of_localUnit {y : S} (hy : Order.height y = 1) {a : S.Fn} {n : ℤ}
    (h : LocalUnit y (a / (S.toFn y (primeEquation y y)) ^ n)) :
    ordPrime ρ dimS y hy a = n := by
  have ha : a ≠ 0 := by
    obtain ⟨u, hu⟩ := h
    intro h0
    rw [h0, zero_div] at hu
    have h0' : S.toFn y u.val = S.toFn y 0 := by rw [hu, map_zero]
    exact u.ne_zero (S.toFn_injective y h0')
  set m := ordPrime ρ dimS y hy a
  have hm : LocalUnit y (a / (S.toFn y (primeEquation y y)) ^ m) :=
    localUnit_div_pow_ordPrime ρ dimS hy ha
  let t := S.toFn y (primeEquation y y)
  have ht_ne : t ≠ 0 :=
    (map_ne_zero_iff _ (S.toFn_injective y)).mpr (prime_parameter ρ dimS hy).ne_zero
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := h
  have hirr : Irreducible (primeEquation y y) := prime_parameter ρ dimS hy
  have hunit_pow (k : ℕ) (hk : IsUnit ((primeEquation y y) ^ k)) : k = 0 := by
    cases k with
    | zero => rfl
    | succ k' =>
      rw [pow_succ] at hk
      exact absurd (isUnit_of_mul_isUnit_right hk) hirr.not_isUnit
  rcases lt_trichotomy m n with hlt | heq | hgt
  · let k : ℤ := n - m
    have hk : 0 < k := sub_pos.mpr hlt
    have hpos : k ≠ 0 := ne_of_gt hk
    have h1 : a / t ^ m = (a / t ^ n) * t ^ k := by
      have hmn : n = m + k := by omega
      rw [div_mul_eq_mul_div]
      calc a / t ^ m = (a * t ^ k) / (t ^ m * t ^ k) :=
            (mul_div_mul_right a (t ^ m) (zpow_ne_zero k ht_ne)).symm
        _ = a * t ^ k / t ^ n := by rw [← zpow_add₀ ht_ne, ← hmn]
    have h2 : u.val = v.val * (primeEquation y y) ^ k.toNat := by
      apply S.toFn_injective y
      have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hk)
      rw [map_mul, hu, h1, hv, map_pow, ← zpow_natCast, hk_eq]
    have hu_eq : (primeEquation y y) ^ k.toNat = v⁻¹.val * u.val := by
      calc (primeEquation y y) ^ k.toNat
          = v⁻¹.val * (v.val * (primeEquation y y) ^ k.toNat) := by
            rw [← mul_assoc, v.inv_mul, one_mul]
        _ = v⁻¹.val * u.val := by rw [h2]
    exact absurd (hunit_pow k.toNat (hu_eq ▸ v⁻¹.isUnit.mul u.isUnit)) (by omega)
  · exact heq
  · let k : ℤ := m - n
    have hk : 0 < k := sub_pos.mpr hgt
    have hpos : k ≠ 0 := ne_of_gt hk
    have h1 : a / t ^ n = (a / t ^ m) * t ^ k := by
      have hnm : m = n + k := by omega
      rw [div_mul_eq_mul_div]
      calc a / t ^ n = (a * t ^ k) / (t ^ n * t ^ k) :=
            (mul_div_mul_right a (t ^ n) (zpow_ne_zero k ht_ne)).symm
        _ = a * t ^ k / t ^ m := by rw [← zpow_add₀ ht_ne, ← hnm]
    have h2 : v.val = u.val * (primeEquation y y) ^ k.toNat := by
      apply S.toFn_injective y
      have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hk)
      rw [map_mul, hv, h1, hu, map_pow, ← zpow_natCast, hk_eq]
    have hv_eq : (primeEquation y y) ^ k.toNat = u⁻¹.val * v.val := by
      calc (primeEquation y y) ^ k.toNat
          = u⁻¹.val * (u.val * (primeEquation y y) ^ k.toNat) := by
            rw [← mul_assoc, u.inv_mul, one_mul]
        _ = u⁻¹.val * v.val := by rw [h2]
    exact absurd (hunit_pow k.toNat (hv_eq ▸ u⁻¹.isUnit.mul v.isUnit)) (by omega)

omit [IsProjective ρ] in
theorem ordPrime_one {y : S} (hy : Order.height y = 1) : ordPrime ρ dimS y hy 1 = 0 := by
  apply ordPrime_eq_of_localUnit ρ dimS hy
  rw [zpow_zero, div_one]
  exact LocalUnit.one y

omit [IsProjective ρ] in
theorem ordPrime_spFn {y : S} (hy : Order.height y = 1) {r : K} (hr : r ≠ 0) :
    ordPrime ρ dimS y hy (ρ.spFn r) = 0 := by
  apply ordPrime_eq_of_localUnit ρ dimS hy
  rw [zpow_zero, div_one]
  have hmul : ρ.spOs y r * ρ.spOs y r⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hr, map_one]
  exact ⟨(IsUnit.of_mul_eq_one (ρ.spOs y r⁻¹) hmul).unit, ρ.toFn_spOs y r⟩

omit [IsProjective ρ] in
theorem ordPrime_mul {y : S} (hy : Order.height y = 1) {a b : S.Fn} (ha : a ≠ 0) (hb : b ≠ 0) :
    ordPrime ρ dimS y hy (a * b) = ordPrime ρ dimS y hy a + ordPrime ρ dimS y hy b := by
  let t := S.toFn y (primeEquation y y)
  have ht_ne : t ≠ 0 :=
    (map_ne_zero_iff _ (S.toFn_injective y)).mpr (prime_parameter ρ dimS hy).ne_zero
  apply ordPrime_eq_of_localUnit ρ dimS hy
  rw [zpow_add₀ ht_ne, ← div_mul_div_comm]
  exact (localUnit_div_pow_ordPrime ρ dimS hy ha).mul (localUnit_div_pow_ordPrime ρ dimS hy hb)

omit [IsProjective ρ] in
theorem ordPrime_zpow {y : S} (hy : Order.height y = 1) {a : S.Fn} (ha : a ≠ 0) (n : ℤ) :
    ordPrime ρ dimS y hy (a ^ n) = n * ordPrime ρ dimS y hy a := by
  let t := S.toFn y (primeEquation y y)
  have ht_ne : t ≠ 0 :=
    (map_ne_zero_iff _ (S.toFn_injective y)).mpr (prime_parameter ρ dimS hy).ne_zero
  apply ordPrime_eq_of_localUnit ρ dimS hy
  rw [mul_comm, zpow_mul, ← div_zpow]
  exact (localUnit_div_pow_ordPrime ρ dimS hy ha).zpow n

omit [IsProjective ρ] in
theorem ordPrime_finset_zpow_prod {ι : Type*} (s : Finset ι) {u : ι → S.Fn}
    (hu : ∀ i ∈ s, u i ≠ 0) {y : S} (hy : Order.height y = 1) (a : ι → ℤ) :
    ordPrime ρ dimS y hy (∏ i ∈ s, (u i) ^ (a i)) =
      ∑ i ∈ s, a i * ordPrime ρ dimS y hy (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordPrime_one]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      ordPrime_mul ρ dimS hy (zpow_ne_zero _ (hu x (Finset.mem_insert_self x s)))
        (Finset.prod_ne_zero_iff.mpr fun i hi =>
          zpow_ne_zero _ (hu i (Finset.mem_insert_of_mem hi))),
      ordPrime_zpow ρ dimS hy (hu x (Finset.mem_insert_self x s)),
      ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))]

omit [IsProjective ρ] in
theorem ordPrime_eq_zero_iff_localUnit {y : S} (hy : Order.height y = 1) {a : S.Fn} (ha : a ≠ 0) :
    ordPrime ρ dimS y hy a = 0 ↔ LocalUnit y a := by
  constructor
  · intro h
    have h' := localUnit_div_pow_ordPrime ρ dimS hy ha
    rwa [h, zpow_zero, div_one] at h'
  · intro h
    apply ordPrime_eq_of_localUnit ρ dimS hy
    rwa [zpow_zero, div_one]

omit [IsProjective ρ] in
theorem ordPrime_nonneg_of_regular {L : S.Line} {s : S.Fn} {y : S} (hs : s ≠ 0)
    (hreg : L.Regular y s) (hy : Order.height y = 1) :
    0 ≤ ordPrime ρ dimS y hy (L.coeff y * s) := by
  have := dvr_prime (rank_two ρ dimS) y hy
  have hne : L.coeff y * s ≠ 0 := mul_ne_zero (L.coeff_ne_zero y) hs
  obtain ⟨a, ha⟩ := hreg
  have ha_ne : a ≠ 0 := fun h => hne (by rw [← ha, h, map_zero])
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha_ne
    (prime_parameter ρ dimS hy)
  obtain ⟨u, rfl⟩ := hm.symm
  have hord : ordPrime ρ dimS y hy (L.coeff y * s) = (m : ℤ) := by
    apply ordPrime_eq_of_localUnit ρ dimS hy
    have hne' : S.toFn y (primeEquation y y) ≠ 0 :=
      (map_ne_zero_iff _ (S.toFn_injective y)).mpr (prime_parameter ρ dimS hy).ne_zero
    have hmul : S.toFn y (primeEquation y y) ^ m * S.toFn y ↑u /
        S.toFn y (primeEquation y y) ^ (m : ℤ) = S.toFn y ↑u := by
      rw [zpow_natCast, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero m hne')]
    rw [← ha, map_mul, map_pow, hmul]
    exact ⟨u, rfl⟩
  rw [hord]
  exact Int.natCast_nonneg m

include ρ dimS in
/-- Multiplicity of an effective Cartier divisor `(L, s)` at `y : S`. -/
def divisorMult (L : S.Line) (s : S.Fn) (y : S) : ℤ :=
  open Classical in
  if hy : Order.height y = 1 then ordPrime ρ dimS y hy (L.coeff y * s) else 0

omit [IsProjective ρ] in
theorem divisorMult_of_height_one {L : S.Line} {s : S.Fn} {y : S} (hy : Order.height y = 1) :
    divisorMult ρ dimS L s y = ordPrime ρ dimS y hy (L.coeff y * s) := by
  simp [divisorMult, hy]

omit [IsProjective ρ] in
theorem divisorMult_primeLine {z : S} (hz : Order.height z = 1) :
    0 < divisorMult ρ dimS (primeLine z) (S.atGen (primeEquation z)) z ∧
    ∀ y : S, Order.height y = 1 → y ≠ z →
      divisorMult ρ dimS (primeLine z) (S.atGen (primeEquation z)) y = 0 := by
  have sm := rank_two ρ dimS
  have hreg : (primeLine z).Reg (primeEquation z) :=
    (cuts_cartier (prime_cartier sm z hz)).reg
  constructor
  · rw [divisorMult_of_height_one ρ dimS hz, ← (hreg z).toFn]
    have hunit : LocalUnit z
        ((S.toFn z (primeEquation z z)) / (S.toFn z (primeEquation z z)) ^ (1 : ℤ)) := by
      rw [zpow_one]
      have hne' : S.toFn z (primeEquation z z) ≠ 0 :=
        (map_ne_zero_iff _ (S.toFn_injective z)).mpr (prime_parameter ρ dimS hz).ne_zero
      rw [div_self hne']
      exact LocalUnit.one z
    rw [ordPrime_eq_of_localUnit ρ dimS hz hunit]
    decide
  · intro y hy hyz
    rw [divisorMult_of_height_one ρ dimS hy, ← (hreg y).toFn]
    have hu : IsUnit (primeEquation z y) :=
      (prime_equation_unit sm hz y).mpr (fun h => hyz (prime_eq_of_mem hz hy h))
    have hloc : LocalUnit y (S.toFn y (primeEquation z y)) := LocalUnit.of_unit hu
    have hne_loc : S.toFn y (primeEquation z y) ≠ 0 :=
      (map_ne_zero_iff _ (S.toFn_injective y)).mpr hu.ne_zero
    rw [ordPrime_eq_zero_iff_localUnit ρ dimS hy hne_loc]
    exact hloc

omit [IsProjective ρ] in
/-- Bridge from a `Pic(S)` trivialization of `∏ i, (L i) ^ (a i)` to the Weil divisor
identity for `u = (∏ i, (s i) ^ (a i)) / w`. -/
theorem ordPrime_div_of_localUnit_coeff_mul {N : ℕ} {L : Fin N → S.Line} {s : Fin N → S.Fn}
    (hs : ∀ i, s i ≠ 0) (a : Fin N → ℤ) {w : S.Fn} (hw : w ≠ 0)
    (hloc : ∀ y : S, Order.height y = 1 →
      LocalUnit y ((∏ i, (L i) ^ (a i)).coeff y * w))
    {y : S} (hy : Order.height y = 1) :
    ordPrime ρ dimS y hy ((∏ i : Fin N, (s i) ^ (a i)) / w) =
      ∑ i : Fin N, a i * divisorMult ρ dimS (L i) (s i) y := by
  have hs_prod_ne : (∏ i : Fin N, (s i) ^ (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hs i)
  have hcoeff_prod : (∏ i : Fin N, (L i) ^ (a i)).coeff y =
      ∏ i : Fin N, ((L i).coeff y) ^ (a i) := by
    have := map_prod (coeffHom (X := S) y) (fun i => (L i) ^ (a i)) Finset.univ
    simpa only [coeffHom, MonoidHom.coe_mk, OneHom.coe_mk, coeff_zpow] using this
  have hprod_ne : (∏ i : Fin N, ((L i).coeff y) ^ (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ ((L i).coeff_ne_zero y)
  have hw_ord : ordPrime ρ dimS y hy w =
      - ∑ i : Fin N, a i * ordPrime ρ dimS y hy ((L i).coeff y) := by
    have h0 : ordPrime ρ dimS y hy ((∏ i : Fin N, ((L i).coeff y) ^ (a i)) * w) = 0 :=
      (ordPrime_eq_zero_iff_localUnit ρ dimS hy (mul_ne_zero hprod_ne hw)).mpr
        (by rw [← hcoeff_prod]; exact hloc y hy)
    rw [ordPrime_mul ρ dimS hy hprod_ne hw,
      ordPrime_finset_zpow_prod ρ dimS Finset.univ (fun i _ => (L i).coeff_ne_zero y)] at h0
    linarith
  rw [div_eq_mul_inv,
    ordPrime_mul ρ dimS hy hs_prod_ne (inv_ne_zero hw),
    ordPrime_finset_zpow_prod ρ dimS Finset.univ (fun i _ => hs i)]
  have hwinv : w⁻¹ = w ^ (-1 : ℤ) := (zpow_neg_one w).symm
  rw [hwinv, ordPrime_zpow ρ dimS hy hw (-1), hw_ord, neg_mul, one_mul, neg_neg,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [divisorMult_of_height_one ρ dimS hy,
    ordPrime_mul ρ dimS hy ((L i).coeff_ne_zero y) (hs i)]
  ring

omit [IsProjective ρ] in
/-- Three rational functions whose divisors are `ℚ`-linearly independent integer combinations
of effective Cartier divisors with nonzero pairwise disjoint multiplicities at `z : Fin N → S`
are multiplicatively independent modulo `Kˣ`. -/
theorem multiplicative_independent_of_divisor_relation
    {N : ℕ} {L : Fin N → S.Line} {s : Fin N → S.Fn}
    {z : Fin N → S} (hz : ∀ i, Order.height (z i) = 1)
    (hdiag : ∀ i, divisorMult ρ dimS (L i) (s i) (z i) ≠ 0)
    (hoff : ∀ i j, i ≠ j → divisorMult ρ dimS (L i) (s i) (z j) = 0)
    {u : Fin 3 → S.Fn} (hu : ∀ k, u k ≠ 0) {a : Fin 3 → Fin N → ℤ}
    (hindep : LinearIndependent ℚ (fun k i => (a k i : ℚ)))
    (hdiv : ∀ k y, (hy : Order.height y = 1) →
      ordPrime ρ dimS y hy (u k) = ∑ i : Fin N, a k i * divisorMult ρ dimS (L i) (s i) y)
    (e d : Fin 3 →₀ ℕ) (hed : e ≠ d) :
    ¬ ∃ r : K, r ≠ 0 ∧ ∏ k : Fin 3, (u k) ^ (e k) = ρ.spFn r * ∏ k : Fin 3, (u k) ^ (d k) := by
  rintro ⟨r, hr, heq⟩
  have hdiff : ∃ k₀ : Fin 3, (e k₀ : ℚ) - (d k₀ : ℚ) ≠ 0 := by
    by_contra h
    push Not at h
    apply hed
    ext k
    exact_mod_cast sub_eq_zero.mp (h k)
  obtain ⟨k₀, hk₀⟩ := hdiff
  have hne_vec : ∃ i₀ : Fin N, ∑ k : Fin 3, ((e k : ℤ) - (d k : ℤ)) * a k i₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hlin : ∑ k : Fin 3, ((e k : ℚ) - (d k : ℚ)) • (fun i => (a k i : ℚ)) = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact_mod_cast h i
    exact hk₀ ((Fintype.linearIndependent_iff.mp hindep)
      (fun k => (e k : ℚ) - (d k : ℚ)) hlin k₀)
  obtain ⟨i₀, hi₀⟩ := hne_vec
  have hlhs_ne : (∏ k : Fin 3, (u k) ^ (e k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hu k)
  have hrhs_ne : (∏ k : Fin 3, (u k) ^ (d k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hu k)
  have hord_lhs : ordPrime ρ dimS (z i₀) (hz i₀) (∏ k : Fin 3, (u k) ^ (e k)) =
      ∑ k : Fin 3, (e k : ℤ) * ordPrime ρ dimS (z i₀) (hz i₀) (u k) := by
    have hcast : (∏ k : Fin 3, (u k) ^ (e k)) = ∏ k : Fin 3, (u k) ^ ((e k : ℕ) : ℤ) := by
      simp
    rw [hcast, ordPrime_finset_zpow_prod ρ dimS Finset.univ (fun k _ => hu k)]
  have hord_rhs : ordPrime ρ dimS (z i₀) (hz i₀) (∏ k : Fin 3, (u k) ^ (d k)) =
      ∑ k : Fin 3, (d k : ℤ) * ordPrime ρ dimS (z i₀) (hz i₀) (u k) := by
    have hcast : (∏ k : Fin 3, (u k) ^ (d k)) = ∏ k : Fin 3, (u k) ^ ((d k : ℕ) : ℤ) := by
      simp
    rw [hcast, ordPrime_finset_zpow_prod ρ dimS Finset.univ (fun k _ => hu k)]
  have h0 : ordPrime ρ dimS (z i₀) (hz i₀) (∏ k : Fin 3, (u k) ^ (e k)) =
      ordPrime ρ dimS (z i₀) (hz i₀) (∏ k : Fin 3, (u k) ^ (d k)) := by
    rw [heq, ordPrime_mul ρ dimS (hz i₀) ((map_ne_zero_iff _ ρ.spFn.injective).mpr hr) hrhs_ne,
      ordPrime_spFn ρ dimS (hz i₀) hr, zero_add]
  rw [hord_lhs, hord_rhs, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h0
  have hsum : (∑ k : Fin 3,
      ((e k : ℤ) * ordPrime ρ dimS (z i₀) (hz i₀) (u k) -
       (d k : ℤ) * ordPrime ρ dimS (z i₀) (hz i₀) (u k))) = 0 := h0
  have hexpand : (∑ k : Fin 3, ((e k : ℤ) - (d k : ℤ)) *
      ∑ i : Fin N, a k i * divisorMult ρ dimS (L i) (s i) (z i₀)) = 0 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hdiv k (z i₀) (hz i₀), sub_mul]
  have hswap : (∑ k : Fin 3, ((e k : ℤ) - (d k : ℤ)) *
      ∑ i : Fin N, a k i * divisorMult ρ dimS (L i) (s i) (z i₀)) =
      ∑ i : Fin N, (∑ k : Fin 3, ((e k : ℤ) - (d k : ℤ)) * a k i) *
        divisorMult ρ dimS (L i) (s i) (z i₀) := by
    calc (∑ k : Fin 3, ((e k : ℤ) - (d k : ℤ)) *
            ∑ i : Fin N, a k i * divisorMult ρ dimS (L i) (s i) (z i₀))
        = ∑ k : Fin 3, ∑ i : Fin N,
            ((e k : ℤ) - (d k : ℤ)) * (a k i * divisorMult ρ dimS (L i) (s i) (z i₀)) := by
          apply Finset.sum_congr rfl; intro k _; exact Finset.mul_sum ..
      _ = ∑ i : Fin N, ∑ k : Fin 3,
            ((e k : ℤ) - (d k : ℤ)) * a k i * divisorMult ρ dimS (L i) (s i) (z i₀) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro k _; ring
      _ = _ := by
          apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
  rw [hswap] at hexpand
  have hsingle : (∑ i : Fin N, (∑ k : Fin 3, ((e k : ℤ) - (d k : ℤ)) * a k i) *
      divisorMult ρ dimS (L i) (s i) (z i₀)) =
      (∑ k : Fin 3, ((e k : ℤ) - (d k : ℤ)) * a k i₀) *
        divisorMult ρ dimS (L i₀) (s i₀) (z i₀) := by
    rw [Finset.sum_eq_single i₀]
    · intro i _ hi
      rw [hoff i i₀ hi, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  rw [hsingle] at hexpand
  exact mul_ne_zero hi₀ (hdiag i₀) hexpand

end PrimeValuation

section PicardRankClosure

private theorem height_contractedToDense_eq_one (t : ArithmeticCandidate)
    {w : t.r.c.X} (hw : w ∈ contractedToDense t.r.c.f) : Order.height w = 1 := by
  have := IsQuasiProjective.locallyOfFiniteType t.r.c.π
  have := LocallyOfFiniteType.jacobsonSpace t.r.c.π
  have hgen : w ≠ genericPoint t.r.c.X := by
    intro heq
    obtain ⟨n, hcl, _⟩ := hw.2
    have hfix : (⇑t.r.c.f)^[n] w = w := by
      rw [heq]
      exact iterate_fixed (fixes_generic t.r.c.f) n
    exact hw.1 (hfix ▸ hcl)
  have hgen2 : Order.height (genericPoint t.r.c.X) = 2 :=
    WithBot.coe_injective
      ((Scheme.dim_eq_height (fun _ => genericPoint_specializes _)).symm.trans t.r.c.dim)
  have heq_cl : closure (closure {w} ∩ closedPoints t.r.c.X) = closure {w} :=
    (JacobsonSpace.closure_inter_closedPoints_eq_closure
      (S := closure {w}) isClosed_closure.isLocallyClosed).trans isClosed_closure.closure_eq
  have hw_cl : w ∈ closure (closure {w} ∩ closedPoints t.r.c.X) :=
    heq_cl.ge (subset_closure (s := {w}) rfl)
  obtain ⟨p, _, hp_mem, hp_cl⟩ := mem_closure_iff.mp hw_cl univ isOpen_univ (mem_univ w)
  have hcp : IsClosed {p} := mem_closedPoints_iff.mp hp_cl
  have hle_pw : p ≤ w := specializes_iff_mem_closure.mpr hp_mem
  have hne_pw : p ≠ w := fun e => hw.1 (e ▸ hcp)
  have hlt_pw : p < w := lt_iff_le_not_ge.mpr ⟨hle_pw, fun hrev =>
    hne_pw ((show p ⤳ w from hrev).antisymm (show w ⤳ p from hle_pw)).eq⟩
  have hp0 : Order.height p = 0 := Order.height_eq_zero.mpr fun x hx => by
    have hxmem : x ∈ closure {p} := specializes_iff_mem_closure.mp hx
    rw [hcp.closure_eq] at hxmem
    exact le_of_eq (mem_singleton_iff.mp hxmem).symm
  have h1 : (1 : ℕ∞) ≤ Order.height w := by
    have := Order.height_add_one_le hlt_pw
    rwa [hp0, zero_add] at this
  have hle_top : w ≤ genericPoint t.r.c.X := genericPoint_specializes w
  have hlt_top : w < genericPoint t.r.c.X := lt_iff_le_not_ge.mpr ⟨hle_top, fun hrev =>
    hgen ((show w ⤳ genericPoint t.r.c.X from hrev).antisymm
      (show genericPoint t.r.c.X ⤳ w from hle_top)).eq⟩
  have hle2 : Order.height w + 1 ≤ 2 := by
    have := Order.height_add_one_le hlt_top
    rwa [hgen2] at this
  have hle1 : Order.height w ≤ 1 := by
    by_contra! h
    have h2 : (2 : ℕ∞) ≤ Order.height w := (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h
    exact (by decide : ¬ (2 : ℕ∞) + 1 ≤ 2) ((add_le_add h2 le_rfl).trans hle2)
  exact le_antisymm hle1 h1

private theorem dvr_height_eq_one {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    {K : Type} [Field K] (ρ : S ⟶ Sp K) [Smooth ρ]
    (dimS : topologicalKrullDim S = 2)
    {y : S} (hdvr : IsDiscreteValuationRing (S.Os y)) : Order.height y = 1 := by
  by_contra hne
  have hgen2 : Order.height (genericPoint S) = 2 :=
    WithBot.coe_injective
      ((Scheme.dim_eq_height (fun _ => genericPoint_specializes _)).symm.trans dimS)
  have hle_top : y ≤ genericPoint S := genericPoint_specializes y
  have hle2 : Order.height y ≤ 2 := (Order.height_mono hle_top).trans_eq hgen2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 : Order.height y = 0 := by
      cases h : Order.height y with
      | top => rw [h] at hlt; exact absurd hlt (by decide)
      | coe n =>
        have hn : n < 1 := by
          have : (n : ℕ∞) < 1 := h ▸ hlt
          exact_mod_cast this
        have : n = 0 := by omega
        exact_mod_cast this
    have hreg := rank_two ρ dimS
    have hsum := ρ.rdim_eq y
    rw [hreg.rdim, h0, zero_add, Scheme.coheight_of_regular y] at hsum
    have he2 : IsLocalRing.embeddingDim (S.Os y) = 2 := by exact_mod_cast hsum.symm
    have h1 : ringKrullDim (S.Os y) = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one (S.Os y)
    rw [IsRegularLocalRing.dim_eq, he2] at h1
    exact absurd h1 (by decide)
  · have h2 : Order.height y = 2 := by
      by_contra hne2
      have hle1 : Order.height y ≤ 1 := by
        by_contra! h
        have hge2 : (2 : ℕ∞) ≤ Order.height y :=
          (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h
        exact hne2 (le_antisymm hle2 hge2)
      exact hne (le_antisymm hle1 (le_of_lt hgt))
    have hygen : y = genericPoint S := by
      by_contra hne_gen
      have hlt_gen : y < genericPoint S := lt_iff_le_not_ge.mpr ⟨hle_top, fun hrev =>
        hne_gen ((show y ⤳ genericPoint S from hrev).antisymm
          (show genericPoint S ⤳ y from hle_top)).eq⟩
      have := Order.height_add_one_le hlt_gen
      rw [h2, hgen2] at this
      exact absurd this (by decide)
    have hfield : IsField (S.Os y) := by
      rw [hygen]
      let _ : Field (S.Os (genericPoint S)) := S.fieldGeneric
      exact Field.toIsField (S.Os (genericPoint S))
    exact IsDiscreteValuationRing.not_isField (S.Os y) hfield

/-- Picard-rank closure for `lem:delete`: on a smooth projective compactification
`ρ : S ⟶ Sp t.K` of `t.r.c.X` via an open immersion `j : t.r.c.X ⟶ S`, if
`(contractedToDense t.r.c.f).Infinite` yields a Picard-rank bound `R` providing
3 `ℚ`-linearly independent `Pic(S)`-relations among the effective Cartier divisors
`D (w i)` of any `R + 3` distinct contracted curves (with positive multiplicity at
each `j (w i)` and support inside `j(t.r.c.X)` contained in finitely many contracted
curves), then `(contractedToDense t.r.c.f).Finite`. -/
theorem ArithmeticCandidate.finite_contractedToDense_of_picard_rank
    (t : ArithmeticCandidate)
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (ρ : S ⟶ Sp t.K) [IsProjective ρ] [Smooth ρ]
    (dimS : topologicalKrullDim S = 2)
    (j : t.r.c.X ⟶ S) [IsOpenImmersion j] (hj : j ≫ ρ = t.r.c.π)
    (R : ℕ)
    (D : t.r.c.X → S.Line) (sec : t.r.c.X → S.Fn)
    (hsec : ∀ w, sec w ≠ 0)
    (hpos : ∀ w ∈ contractedToDense t.r.c.f,
      0 < divisorMult ρ dimS (D w) (sec w) (j w))
    (hsupp : ∀ T : Set t.r.c.X, T.Finite → T ⊆ contractedToDense t.r.c.f →
      ∃ S_fin : Set t.r.c.X, S_fin.Finite ∧ S_fin ⊆ contractedToDense t.r.c.f ∧ T ⊆ S_fin ∧
        ∀ w ∈ T, ∀ y : S, Order.height y = 1 →
          divisorMult ρ dimS (D w) (sec w) y ≠ 0 →
          ∀ x : t.r.c.X, j x = y → x ∈ ⋃ z ∈ S_fin, closure {z})
    (hoff : ∀ w₁ ∈ contractedToDense t.r.c.f, ∀ w₂ ∈ contractedToDense t.r.c.f,
      w₁ ≠ w₂ → divisorMult ρ dimS (D w₁) (sec w₁) (j w₂) = 0)
    (hpic : ∀ (w : Fin (R + 3) → t.r.c.X),
      (∀ i, w i ∈ contractedToDense t.r.c.f) → Function.Injective w →
      ∃ (v : Fin 3 → S.Fn) (a : Fin 3 → Fin (R + 3) → ℤ),
        (∀ k, v k ≠ 0) ∧
        LinearIndependent ℚ (fun k i => (a k i : ℚ)) ∧
        ∀ k y, (hy : Order.height y = 1) →
          LocalUnit y ((∏ i, (D (w i)) ^ (a k i)).coeff y * v k)) :
    (contractedToDense t.r.c.f).Finite := by
  have hnt : Nonempty t.r.c.X := ⟨t.r.c.x⟩
  have hdom_j : IsDominant j := by
    rw [isDominant_iff]
    exact j.isOpenMap.isOpen_range.dense ⟨j t.r.c.x, t.r.c.x, rfl⟩
  apply t.finite_contractedToDense_of_three_functions
  intro hinf
  let w : Fin (R + 3) → t.r.c.X := fun i => (hinf.natEmbedding _ i.val).val
  have hw_mem (i : Fin (R + 3)) : w i ∈ contractedToDense t.r.c.f :=
    (hinf.natEmbedding _ i.val).property
  have hw_inj : Function.Injective w :=
    Subtype.val_injective.comp ((hinf.natEmbedding _).injective.comp Fin.val_injective)
  obtain ⟨v, a, hv_ne, hindep, hloc⟩ := hpic w hw_mem hw_inj
  let uS : Fin 3 → S.Fn := fun k => (∏ i : Fin (R + 3), (sec (w i)) ^ (a k i)) / v k
  have huS_ne (k : Fin 3) : uS k ≠ 0 :=
    div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hsec (w i))) (hv_ne k)
  have hdiv (k : Fin 3) (y : S) (hy : Order.height y = 1) :
      ordPrime ρ dimS y hy (uS k) =
        ∑ i : Fin (R + 3), a k i * divisorMult ρ dimS (D (w i)) (sec (w i)) y :=
    ordPrime_div_of_localUnit_coeff_mul ρ dimS (fun i => hsec (w i)) (a k) (hv_ne k)
      (hloc k) hy
  let T : Set t.r.c.X := range w
  have hT_fin : T.Finite := finite_range w
  have hT_sub : T ⊆ contractedToDense t.r.c.f := range_subset_iff.mpr hw_mem
  obtain ⟨S_fin, hS_fin, hS_sub, hTS, hsupp_T⟩ := hsupp T hT_fin hT_sub
  have hz_height (i : Fin (R + 3)) : Order.height (j (w i)) = 1 :=
    (ρ.height_eq_of_isOpenImmersion j (w i)).trans (height_contractedToDense_eq_one t (hw_mem i))
  have hdiag (i : Fin (R + 3)) : divisorMult ρ dimS (D (w i)) (sec (w i)) (j (w i)) ≠ 0 :=
    ne_of_gt (hpos (w i) (hw_mem i))
  have hoff' (i₁ i₂ : Fin (R + 3)) (hne : i₁ ≠ i₂) :
      divisorMult ρ dimS (D (w i₁)) (sec (w i₁)) (j (w i₂)) = 0 :=
    hoff (w i₁) (hw_mem i₁) (w i₂) (hw_mem i₂) (fun heq => hne (hw_inj heq))
  have hindS := multiplicative_independent_of_divisor_relation ρ dimS hz_height hdiag hoff'
    huS_ne hindep hdiv
  let u : Fin 3 → t.r.c.X.Fn := fun k => j.mapFn (uS k)
  have hu_ne (k : Fin 3) : u k ≠ 0 :=
    (map_ne_zero_iff j.mapFn j.mapFn.injective).mpr (huS_ne k)
  have hind (e d : Fin 3 →₀ ℕ) (hed : e ≠ d) :
      ¬ ∃ r : t.K, r ≠ 0 ∧ ∏ k : Fin 3, (u k) ^ (e k) = t.r.c.π.spFn r * ∏ k : Fin 3, (u k) ^ (d k) := by
    rintro ⟨r, hr, heq⟩
    apply hindS e d hed
    refine ⟨r, hr, j.mapFn.injective ?_⟩
    have h1 : j.mapFn (∏ k : Fin 3, (uS k) ^ (e k)) = ∏ k : Fin 3, (u k) ^ (e k) := by
      simp only [u, map_prod, map_pow]
    have h2 : j.mapFn (∏ k : Fin 3, (uS k) ^ (d k)) = ∏ k : Fin 3, (u k) ^ (d k) := by
      simp only [u, map_prod, map_pow]
    rw [map_mul, ← j.spFn_comp, hj, h1, h2]
    exact heq
  have hunit (k : Fin 3) (x : t.r.c.X) (hx : x ∉ ⋃ z ∈ S_fin, closure {z}) :
      u k ∈ t.r.c.X.fnLocal x ∧ (u k)⁻¹ ∈ t.r.c.X.fnLocal x := by
    have hdvr_unit : ∀ y : S, y ⤳ j x → IsDiscreteValuationRing (S.Os y) → LocalUnit y (uS k) := by
      intro y hyx hdvr
      have hy : Order.height y = 1 := dvr_height_eq_one ρ dimS hdvr
      have hy_mem : y ∈ range j := by
        have hne : (range j ∩ {y}).Nonempty :=
          mem_closure_iff.mp (specializes_iff_mem_closure.mp hyx)
            (range j) j.isOpenMap.isOpen_range (mem_range_self x)
        obtain ⟨y', hy'_r, hy'_eq⟩ := hne
        rw [← mem_singleton_iff.mp hy'_eq]
        exact hy'_r
      obtain ⟨x', rfl⟩ := hy_mem
      have hxx' : x ∈ closure {x'} := by
        rw [mem_closure_iff]
        intro U hU hxU
        have hmem : j x ∈ closure {j x'} := specializes_iff_mem_closure.mp hyx
        obtain ⟨y', hy'U, hy'x'⟩ :=
          mem_closure_iff.mp hmem (j '' U) (j.isOpenMap U hU) ⟨x, hxU, rfl⟩
        obtain ⟨z, hzU, rfl⟩ := hy'U
        exact ⟨z, hzU, j.isEmbedding.injective hy'x'⟩
      rw [← ordPrime_eq_zero_iff_localUnit ρ dimS hy (huS_ne k), hdiv k (j x') hy]
      apply Finset.sum_eq_zero
      intro i _
      suffices h0 : divisorMult ρ dimS (D (w i)) (sec (w i)) (j x') = 0 by
        rw [h0, mul_zero]
      by_contra hnz
      have hmem : x' ∈ ⋃ z ∈ S_fin, closure {z} :=
        hsupp_T (w i) ⟨i, rfl⟩ (j x') hy hnz x' rfl
      obtain ⟨z, hz, hx'z⟩ := mem_iUnion₂.mp hmem
      exact hx (mem_iUnion₂.mpr ⟨z, hz,
        (closure_minimal (singleton_subset_iff.mpr hx'z) isClosed_closure) hxx'⟩)
    have hloc_x : LocalUnit (j x) (uS k) := by
      have := IsProjective.isQuasiProjective ρ
      have := IsQuasiProjective.locallyOfFiniteType ρ
      have := LocallyOfFiniteType.isLocallyNoetherian ρ
      have : IsNoetherianRing (S.Os (j x)) :=
        (inferInstance : IsNoetherianRing (S.presheaf.stalk (j x)))
      have := normal_of_smooth ρ (j x)
      have h1 : LocalUnit (j x) ((1 : S.Line).coeff (j x) * uS k) :=
        (localUnit_iff (L := 1) (huS_ne k)).mpr
          ⟨Regular.of_dvr fun y hyx hdvr => by
              rw [regular_one]; obtain ⟨u0, hu0⟩ := hdvr_unit y hyx hdvr; exact ⟨u0.val, hu0⟩,
           Regular.of_dvr fun y hyx hdvr => by
              rw [inv_one, regular_one]; obtain ⟨v1, hv1⟩ := (hdvr_unit y hyx hdvr).inv
              exact ⟨v1.val, hv1⟩⟩
      rw [coeff_one, one_mul] at h1
      exact h1
    have ⟨u0, hu0⟩ := hloc_x
    have ⟨v0, hv0⟩ := LocalUnit.inv hloc_x
    have hu0_inv : j.mapFn ((uS k)⁻¹) = t.r.c.X.toFn x (j.mapOs x v0.val) := by
      rw [← hv0, j.mapFn_toFn]
    refine ⟨?_, ?_⟩
    · rw [show u k = j.mapFn (uS k) from rfl, ← hu0, j.mapFn_toFn]
      exact t.r.c.X.toFn_mem x _
    · rw [show (u k)⁻¹ = j.mapFn ((uS k)⁻¹) from (map_inv₀ j.mapFn (uS k)).symm, hu0_inv]
      exact t.r.c.X.toFn_mem x _
  exact ⟨S_fin, u, hS_fin, hS_sub, hu_ne, hunit, hind⟩

/-- Birational contradiction form immediately closing Theorem 1.2 from a uniform Picard-rank
bound on a smooth projective compactification. -/
theorem ArithmeticCandidate.false_of_birat_picard_rank
    (t : ArithmeticCandidate) (hb : Birat t.r.c.f)
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (ρ : S ⟶ Sp t.K) [IsProjective ρ] [Smooth ρ]
    (dimS : topologicalKrullDim S = 2)
    (j : t.r.c.X ⟶ S) [IsOpenImmersion j] (hj : j ≫ ρ = t.r.c.π)
    (R : ℕ)
    (D : t.r.c.X → S.Line) (sec : t.r.c.X → S.Fn)
    (hsec : ∀ w, sec w ≠ 0)
    (hpos : ∀ w ∈ contractedToDense t.r.c.f,
      0 < divisorMult ρ dimS (D w) (sec w) (j w))
    (hsupp : ∀ T : Set t.r.c.X, T.Finite → T ⊆ contractedToDense t.r.c.f →
      ∃ S_fin : Set t.r.c.X, S_fin.Finite ∧ S_fin ⊆ contractedToDense t.r.c.f ∧ T ⊆ S_fin ∧
        ∀ w ∈ T, ∀ y : S, Order.height y = 1 →
          divisorMult ρ dimS (D w) (sec w) y ≠ 0 →
          ∀ x : t.r.c.X, j x = y → x ∈ ⋃ z ∈ S_fin, closure {z})
    (hoff : ∀ w₁ ∈ contractedToDense t.r.c.f, ∀ w₂ ∈ contractedToDense t.r.c.f,
      w₁ ≠ w₂ → divisorMult ρ dimS (D w₁) (sec w₁) (j w₂) = 0)
    (hpic : ∀ (w : Fin (R + 3) → t.r.c.X),
      (∀ i, w i ∈ contractedToDense t.r.c.f) → Function.Injective w →
      ∃ (v : Fin 3 → S.Fn) (a : Fin 3 → Fin (R + 3) → ℤ),
        (∀ k, v k ≠ 0) ∧
        LinearIndependent ℚ (fun k i => (a k i : ℚ)) ∧
        ∀ k y, (hy : Order.height y = 1) →
          LocalUnit y ((∏ i, (D (w i)) ^ (a k i)).coeff y * v k)) :
    False :=
  t.infinite_contractions hb
    (t.finite_contractedToDense_of_picard_rank ρ dimS j hj R D sec hsec hpos hsupp hoff hpic)

end PicardRankClosure

end DML
