import Mathlib
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic

/-!
# Passing from finite groups to an algebraic action (§16.3, `lem:action` & `th:rat(3)`)

Formalizes §16.3 (`main.tex`, lines 3522–3614):
- Part 1: Ultraproduct field `UltraField 𝒰` of `ℂ`, proving `Field`, `CharZero`,
  `IsAlgClosed`, cardinality `#K ≤ #ℂ`, field embedding `K →+* ℂ` via transcendence bases,
  and Łoś transfer for finite systems of polynomial equations and inequations.
- Part 2: Plane rational maps `PlaneRatMap k` over any characteristic-zero field `k`,
  partial derivatives `pderivFunc`, `jacobian`, the Jacobian criterion for dominance
  `dominant_iff_jacobian_ne_zero`, birational inverse existence `dominant_iff_birat`,
  bounded-degree representations `HasRatDegLe`, and ultraproduct transfer of dominance
  `ultra_dominant_transfer`.
- Part 3: Ultraproduct of finite bounded-degree subgroups `A_n ⊂ Bir(ℙ²_ℂ)` under the
  plane Jordan bound: construction of the infinite faithful bounded-degree group `A`
  with abelian subgroup `B` of index `≤ J`, homomorphism `χ : A →* A`, and semiconjugacy
  `h_∞ ∘ γ = χ(γ) ∘ h_∞`.
- Part 4: Two-dimensional connected commutative linear algebraic groups `LinAlgGroup2 k`
  (`𝔾_a²`, `𝔾_a × 𝔾_m`, `𝔾_m²`), translations, surjective endomorphisms (with no cross
  terms), and nonvanishing Jacobian (étaleness on `T`).
- Part 5: Core algebraic dichotomy: finite-index Zariski-dense subgroup invariance and
  curve projection rationality (`k(u) ≃ RatFunc k`), plus the full open-orbit rigidity
  theorem for `𝔾_a²`, `𝔾_m²`, and `𝔾_a × 𝔾_m` (`h_∞ = τ_c ∘ ψ`).
- Part 6: Main theorem `lem_action` with full descent from the ultraproduct field to some
  `h_n` over `ℂ` and conjugation back to `h` over `ℂ`.
- Part 7: Synthesis `th_rat_part3` (Proof of Theorem `th:rat(3)`), combining §16.1–§16.3
  with `prop:fibration`, open-orbit invariance, and `[BGT]`.
-/

noncomputable section

namespace DML.PlaneModelsCover.FiniteGroupAction

open Filter

/-! ### Part 1: Ultraproduct field of `ℂ` and Łoś transfer -/

/-- Equivalence relation on sequences `ℕ → ℂ` modulo an ultrafilter `𝒰`. -/
def ultraSetoid (𝒰 : Ultrafilter ℕ) : Setoid (ℕ → ℂ) where
  r a b := {n : ℕ | a n = b n} ∈ 𝒰
  iseqv :=
    { refl := fun _ => 𝒰.mem_of_superset 𝒰.univ_mem (fun n _ => rfl)
      symm := fun {a b} h => by
        have heq : {n : ℕ | a n = b n} = {n : ℕ | b n = a n} := by
          ext n; exact eq_comm
        rwa [← heq]
      trans := fun {a b c} hab hbc => by
        have hsub : {n : ℕ | a n = b n} ∩ {n : ℕ | b n = c n} ⊆ {n : ℕ | a n = c n} := by
          intro n ⟨h1, h2⟩; exact h1.trans h2
        exact 𝒰.mem_of_superset (𝒰.inter_mem hab hbc) hsub }

/-- The ultraproduct field `K = (∏_n ℂ) / 𝒰`. -/
abbrev UltraField (𝒰 : Ultrafilter ℕ) : Type := Quotient (ultraSetoid 𝒰)

namespace UltraField

variable {𝒰 : Ultrafilter ℕ}

/-- Canonical projection from sequences `ℕ → ℂ` to the ultraproduct `UltraField 𝒰`. -/
def mk (𝒰 : Ultrafilter ℕ) (a : ℕ → ℂ) : UltraField 𝒰 := Quotient.mk (ultraSetoid 𝒰) a

/-- Diagonal embedding `ℂ → UltraField 𝒰`. -/
def ofConst (𝒰 : Ultrafilter ℕ) (c : ℂ) : UltraField 𝒰 := mk 𝒰 (fun _ => c)

lemma mk_eq_mk {a b : ℕ → ℂ} : mk 𝒰 a = mk 𝒰 b ↔ {n : ℕ | a n = b n} ∈ 𝒰 :=
  Quotient.eq (r := ultraSetoid 𝒰)

private lemma mk_eq_of_forall {a b : ℕ → ℂ} (h : ∀ n, a n = b n) : mk 𝒰 a = mk 𝒰 b :=
  Quotient.sound (s := ultraSetoid 𝒰) (𝒰.mem_of_superset 𝒰.univ_mem (fun n _ => h n))

lemma ofConst_injective : Function.Injective (ofConst 𝒰) := by
  intro c₁ c₂ h
  rw [ofConst, ofConst, mk_eq_mk] at h
  by_contra hne
  have hempty : {n : ℕ | c₁ = c₂} = ∅ := by
    ext n; simp [hne]
  rw [hempty] at h
  exact 𝒰.empty_notMem h

/-- Zero and one sequences. -/
def oneSeq : ℕ → ℂ := fun _ => 1
def addSeq (a b : ℕ → ℂ) : ℕ → ℂ := fun n => a n + b n
def mulSeq (a b : ℕ → ℂ) : ℕ → ℂ := fun n => a n * b n
def negSeq (a : ℕ → ℂ) : ℕ → ℂ := fun n => -(a n)
def invSeq (a : ℕ → ℂ) : ℕ → ℂ := fun n => (a n)⁻¹

private lemma addSeq_resp {a a' b b' : ℕ → ℂ}
    (ha : {n | a n = a' n} ∈ 𝒰) (hb : {n | b n = b' n} ∈ 𝒰) :
    {n | addSeq a b n = addSeq a' b' n} ∈ 𝒰 := by
  have hsub : {n | a n = a' n} ∩ {n | b n = b' n} ⊆ {n | addSeq a b n = addSeq a' b' n} := by
    intro n ⟨h1, h2⟩
    change a n + b n = a' n + b' n
    rw [h1, h2]
  exact 𝒰.mem_of_superset (𝒰.inter_mem ha hb) hsub

private lemma mulSeq_resp {a a' b b' : ℕ → ℂ}
    (ha : {n | a n = a' n} ∈ 𝒰) (hb : {n | b n = b' n} ∈ 𝒰) :
    {n | mulSeq a b n = mulSeq a' b' n} ∈ 𝒰 := by
  have hsub : {n | a n = a' n} ∩ {n | b n = b' n} ⊆ {n | mulSeq a b n = mulSeq a' b' n} := by
    intro n ⟨h1, h2⟩
    change a n * b n = a' n * b' n
    rw [h1, h2]
  exact 𝒰.mem_of_superset (𝒰.inter_mem ha hb) hsub

private lemma negSeq_resp {a a' : ℕ → ℂ} (ha : {n | a n = a' n} ∈ 𝒰) :
    {n | negSeq a n = negSeq a' n} ∈ 𝒰 := by
  have hsub : {n | a n = a' n} ⊆ {n | negSeq a n = negSeq a' n} := by
    intro n h1
    change -(a n) = -(a' n)
    rw [h1]
  exact 𝒰.mem_of_superset ha hsub

private lemma invSeq_resp {a a' : ℕ → ℂ} (ha : {n | a n = a' n} ∈ 𝒰) :
    {n | invSeq a n = invSeq a' n} ∈ 𝒰 := by
  have hsub : {n | a n = a' n} ⊆ {n | invSeq a n = invSeq a' n} := by
    intro n h1
    change (a n)⁻¹ = (a' n)⁻¹
    rw [h1]
  exact 𝒰.mem_of_superset ha hsub

instance : Zero (UltraField 𝒰) := ⟨ofConst 𝒰 0⟩
instance : One (UltraField 𝒰) := ⟨ofConst 𝒰 1⟩
instance : Add (UltraField 𝒰) :=
  ⟨Quotient.lift₂ (fun a b => mk 𝒰 (addSeq a b)) (fun _ _ _ _ ha hb => Quotient.sound (addSeq_resp ha hb))⟩
instance : Mul (UltraField 𝒰) :=
  ⟨Quotient.lift₂ (fun a b => mk 𝒰 (mulSeq a b)) (fun _ _ _ _ ha hb => Quotient.sound (mulSeq_resp ha hb))⟩
instance : Neg (UltraField 𝒰) :=
  ⟨Quotient.lift (fun a => mk 𝒰 (negSeq a)) (fun _ _ ha => Quotient.sound (negSeq_resp ha))⟩
instance : Inv (UltraField 𝒰) :=
  ⟨Quotient.lift (fun a => mk 𝒰 (invSeq a)) (fun _ _ ha => Quotient.sound (invSeq_resp ha))⟩

lemma zero_def : (0 : UltraField 𝒰) = mk 𝒰 (fun _ => 0) := rfl
lemma one_def : (1 : UltraField 𝒰) = mk 𝒰 (fun _ => 1) := rfl
lemma mk_add (a b : ℕ → ℂ) : mk 𝒰 a + mk 𝒰 b = mk 𝒰 (addSeq a b) := rfl
lemma mk_mul (a b : ℕ → ℂ) : mk 𝒰 a * mk 𝒰 b = mk 𝒰 (mulSeq a b) := rfl
lemma mk_neg (a : ℕ → ℂ) : -mk 𝒰 a = mk 𝒰 (negSeq a) := rfl
lemma mk_inv (a : ℕ → ℂ) : (mk 𝒰 a)⁻¹ = mk 𝒰 (invSeq a) := rfl

instance commRing : CommRing (UltraField 𝒰) where
  add_assoc x y z := by
    refine Quotient.inductionOn₃ x y z (fun a b c => mk_eq_of_forall (fun n => add_assoc _ _ _))
  zero_add x := by
    refine Quotient.inductionOn x (fun a => mk_eq_of_forall (fun n => zero_add _))
  add_zero x := by
    refine Quotient.inductionOn x (fun a => mk_eq_of_forall (fun n => add_zero _))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by
    refine Quotient.inductionOn x (fun a => mk_eq_of_forall (fun n => neg_add_cancel _))
  add_comm x y := by
    refine Quotient.inductionOn₂ x y (fun a b => mk_eq_of_forall (fun n => add_comm _ _))
  mul_assoc x y z := by
    refine Quotient.inductionOn₃ x y z (fun a b c => mk_eq_of_forall (fun n => mul_assoc _ _ _))
  one_mul x := by
    refine Quotient.inductionOn x (fun a => mk_eq_of_forall (fun n => one_mul _))
  mul_one x := by
    refine Quotient.inductionOn x (fun a => mk_eq_of_forall (fun n => mul_one _))
  left_distrib x y z := by
    refine Quotient.inductionOn₃ x y z (fun a b c => mk_eq_of_forall (fun n => mul_add _ _ _))
  right_distrib x y z := by
    refine Quotient.inductionOn₃ x y z (fun a b c => mk_eq_of_forall (fun n => add_mul _ _ _))
  zero_mul x := by
    refine Quotient.inductionOn x (fun a => mk_eq_of_forall (fun n => zero_mul _))
  mul_zero x := by
    refine Quotient.inductionOn x (fun a => mk_eq_of_forall (fun n => mul_zero _))
  mul_comm x y := by
    refine Quotient.inductionOn₂ x y (fun a b => mk_eq_of_forall (fun n => mul_comm _ _))

lemma mk_sub (a b : ℕ → ℂ) : mk 𝒰 a - mk 𝒰 b = mk 𝒰 (fun n => a n - b n) := by
  rw [sub_eq_add_neg, mk_neg, mk_add]
  exact mk_eq_of_forall (fun n => (sub_eq_add_neg _ _).symm)

lemma mk_pow (a : ℕ → ℂ) (k : ℕ) : (mk 𝒰 a) ^ k = mk 𝒰 (fun n => (a n) ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih, mk_mul]
    exact mk_eq_of_forall (fun n => (pow_succ _ _).symm)

lemma mk_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) :
    (∑ i ∈ s, mk 𝒰 (f i)) = mk 𝒰 (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, mk_add]
    exact mk_eq_of_forall (fun n => by simp [addSeq, Finset.sum_insert ha])

lemma mk_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) :
    (∏ i ∈ s, mk 𝒰 (f i)) = mk 𝒰 (fun n => ∏ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, mk_mul]
    exact mk_eq_of_forall (fun n => by simp [mulSeq, Finset.prod_insert ha])

lemma mk_ne_zero_iff {a : ℕ → ℂ} : mk 𝒰 a ≠ 0 ↔ {n : ℕ | a n ≠ 0} ∈ 𝒰 := by
  rw [ne_eq, zero_def, mk_eq_mk]
  have hcompl : {n : ℕ | a n = 0}ᶜ = {n : ℕ | a n ≠ 0} := by
    ext n; simp
  rw [← hcompl, Ultrafilter.compl_mem_iff_notMem]

lemma mk_eq_zero_iff {a : ℕ → ℂ} : mk 𝒰 a = 0 ↔ {n : ℕ | a n = 0} ∈ 𝒰 := by
  have h0 : (0 : UltraField 𝒰) = mk 𝒰 (fun _ => 0) := rfl
  rw [h0, mk_eq_mk]

instance field : Field (UltraField 𝒰) where
  exists_pair_ne := by
    refine ⟨0, 1, ?_⟩
    rw [ne_eq, zero_def, one_def, mk_eq_mk]
    have hempty : {n : ℕ | (0 : ℂ) = 1} = ∅ := by
      ext n; simp
    rw [hempty]
    exact 𝒰.empty_notMem
  inv_zero := mk_eq_of_forall (fun _ => by simp [invSeq])
  mul_inv_cancel x hx := by
    refine Quotient.inductionOn x (fun a ha => ?_) hx
    have hne : {n : ℕ | a n ≠ 0} ∈ 𝒰 := mk_ne_zero_iff.mp ha
    apply Quotient.sound
    have hsub : {n : ℕ | a n ≠ 0} ⊆ {n : ℕ | mulSeq a (invSeq a) n = oneSeq n} := by
      intro n hn
      change a n * (a n)⁻¹ = 1
      exact mul_inv_cancel₀ hn
    exact 𝒰.mem_of_superset hne hsub
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Canonical ring homomorphism `ℂ →+* UltraField 𝒰`. -/
def diagRingHom (𝒰 : Ultrafilter ℕ) : ℂ →+* UltraField 𝒰 where
  toFun := ofConst 𝒰
  map_one' := rfl
  map_mul' c₁ c₂ := by
    unfold ofConst; rw [mk_mul]; exact mk_eq_of_forall (fun _ => rfl)
  map_zero' := rfl
  map_add' c₁ c₂ := by
    unfold ofConst; rw [mk_add]; exact mk_eq_of_forall (fun _ => rfl)

lemma diagRingHom_injective : Function.Injective (diagRingHom 𝒰) :=
  ofConst_injective

instance charZero : CharZero (UltraField 𝒰) := by
  constructor
  intro m n h
  have hcast : ∀ k : ℕ, (k : UltraField 𝒰) = diagRingHom 𝒰 (k : ℂ) := by
    intro k
    induction k with
    | zero => simp [diagRingHom, ofConst, zero_def]
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ, ih, map_add, map_one]
  have h1 : diagRingHom 𝒰 (m : ℂ) = diagRingHom 𝒰 (n : ℂ) := by
    rw [← hcast m, ← hcast n]; exact h
  exact Nat.cast_injective (diagRingHom_injective h1)

/-- Łoś's theorem for algebraic closedness: `UltraField 𝒰` is algebraically closed. -/
instance isAlgClosed : IsAlgClosed (UltraField 𝒰) := by
  apply IsAlgClosed.of_exists_root
  intro p hmonic hirr
  have hdeg_pos : 0 < p.natDegree := by
    by_contra h0
    have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg0
    rw [hp1] at hirr
    exact not_irreducible_one hirr
  set d := p.natDegree
  let c : ℕ → ℕ → ℂ := fun i n =>
    if h : i ≤ d then (Quotient.out (p.coeff i)) n else 0
  have hc_mk : ∀ i ≤ d, mk 𝒰 (c i) = p.coeff i := fun i hi => by
    have h1 : c i = Quotient.out (p.coeff i) := by
      ext n; simp [c, hi]
    rw [h1, mk]
    exact Quotient.out_eq (p.coeff i)
  have hlead_ne : mk 𝒰 (c d) ≠ 0 := by
    rw [hc_mk d le_rfl]
    have hcoeff : p.coeff d = p.leadingCoeff := rfl
    rw [hcoeff, hmonic]
    exact one_ne_zero
  have hlead_set : {n : ℕ | c d n ≠ 0} ∈ 𝒰 := mk_ne_zero_iff.mp hlead_ne
  let p_n : ℕ → Polynomial ℂ := fun n =>
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (c i n) * Polynomial.X ^ i
  have hroot' : ∀ n, ∃ r : ℂ, c d n ≠ 0 → (p_n n).eval r = 0 := by
    intro n
    by_cases hdn : c d n = 0
    · exact ⟨0, fun h => absurd hdn h⟩
    · have h2 : (p_n n).coeff d = c d n := by
        simp only [p_n, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single d]
        · simp
        · intro i _ hne; simp only [hne.symm, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
      have hle : (p_n n).natDegree ≤ d := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i hi
        have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc (Polynomial.C (c i n) * Polynomial.X ^ i).natDegree
            ≤ (Polynomial.C (c i n)).natDegree + (Polynomial.X ^ i : Polynomial ℂ).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + i := by simp
          _ ≤ d := by omega
      have hge : d ≤ (p_n n).natDegree := by
        apply Polynomial.le_natDegree_of_ne_zero; rw [h2]; exact hdn
      have hne0 : (p_n n).degree ≠ 0 := by
        intro hdeg0
        have hnd : (p_n n).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg0)
        omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p_n n) hne0
      exact ⟨r, fun _ => hr⟩
  choose r hr using hroot'
  refine ⟨mk 𝒰 r, ?_⟩
  have heval : p.eval (mk 𝒰 r) =
      mk 𝒰 (fun n => ∑ i ∈ Finset.range (d + 1), c i n * (r n) ^ i) := by
    rw [Polynomial.eval_eq_sum_range' (p := p) (x := mk 𝒰 r) (n := d + 1) (Nat.lt_succ_self d)]
    calc ∑ i ∈ Finset.range (d + 1), p.coeff i * (mk 𝒰 r) ^ i
        = ∑ i ∈ Finset.range (d + 1), mk 𝒰 (c i) * mk 𝒰 (fun n => (r n) ^ i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [← hc_mk i hi', mk_pow]
      _ = ∑ i ∈ Finset.range (d + 1), mk 𝒰 (fun n => c i n * (r n) ^ i) := by
          apply Finset.sum_congr rfl; intro i _; exact mk_eq_of_forall (fun _ => rfl)
      _ = mk 𝒰 (fun n => ∑ i ∈ Finset.range (d + 1), c i n * (r n) ^ i) := mk_sum _ _
  rw [heval, zero_def, mk_eq_mk]
  have hsub : {n : ℕ | c d n ≠ 0} ⊆
      {n : ℕ | (∑ i ∈ Finset.range (d + 1), c i n * (r n) ^ i) = 0} := by
    intro n hdn
    have h1 := hr n hdn
    simpa [p_n, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using h1
  exact 𝒰.mem_of_superset hlead_set hsub

/-- Cardinality bound: `#(UltraField 𝒰) ≤ #ℂ`. -/
theorem cardinal_mk_le_complex : Cardinal.mk (UltraField 𝒰) ≤ Cardinal.mk ℂ := by
  have hsurj : Function.Surjective (mk 𝒰) := Quotient.mk_surjective
  have h1 : Cardinal.mk (UltraField 𝒰) ≤ Cardinal.mk (ℕ → ℂ) :=
    Cardinal.mk_le_of_surjective hsurj
  have h2 : Cardinal.mk (ℕ → ℂ) = Cardinal.mk ℂ := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_nat,
      Cardinal.mk_complex, Cardinal.lift_aleph0, Cardinal.continuum_power_aleph0]
  exact h1.trans_eq h2

private theorem lift_subalgebra_to_complex
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra ℚ K]
    (R : Subalgebra ℚ K) [Algebra.IsAlgebraic R K]
    (f : R →+* ℂ) (hf : Function.Injective f) : Nonempty (K →+* ℂ) := by
  let : Algebra R ℂ := f.toAlgebra
  have : Module.IsTorsionFree R ℂ := by
    refine ⟨fun {r} hr x y h => ?_⟩
    change f r * x = f r * y at h
    have h1 : f r * (x - y) = 0 := by rw [mul_sub, h, sub_self]
    have hr0 : f r ≠ 0 := fun h0 => one_ne_zero (hr.1 (a₁ := 1) (a₂ := 0) (by change r * 1 = r * 0; rw [mul_one, mul_zero]; exact hf (by exact h0.trans (map_zero f).symm)))
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hr0)
  exact ⟨(IsAlgClosed.lift (R := R) (S := K) (M := ℂ)).toRingHom⟩

private theorem exists_algHom_of_transcendenceBasis_embed
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra ℚ K]
    {sK : Set K} (hsK : IsTranscendenceBasis ℚ (Subtype.val : sK → K))
    {sC : Set ℂ} (hsC : IsTranscendenceBasis ℚ (Subtype.val : sC → ℂ))
    (emb : sK ↪ sC) :
    Nonempty (K →+* ℂ) := by
  let SK : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range (Subtype.val : sK → K))
  let SC : Subalgebra ℚ ℂ := Algebra.adjoin ℚ (Set.range (Subtype.val : sC → ℂ))
  let eK : MvPolynomial sK ℚ →ₐ[ℚ] SK :=
    MvPolynomial.aeval (fun x : sK => (⟨x.1, Algebra.subset_adjoin (Set.mem_range_self x)⟩ : SK))
  let eC : MvPolynomial sK ℚ →ₐ[ℚ] SC :=
    MvPolynomial.aeval (fun x : sK => (⟨(emb x).1, Algebra.subset_adjoin (Set.mem_range_self (emb x))⟩ : SC))
  have hcomp : (Subalgebra.val SK).comp eK = MvPolynomial.aeval (Subtype.val : sK → K) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [eK]
  have hker : RingHom.ker eK.toRingHom ≤ RingHom.ker eC.toRingHom := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    have hp0 : p = 0 := by
      have hind := hsK.1
      rw [algebraicIndependent_iff_injective_aeval] at hind
      have hp' : eK p = 0 := hp
      have hval : MvPolynomial.aeval (Subtype.val : sK → K) p = 0 := by
        rw [← hcomp]; change (eK p : K) = 0; rw [hp']; rfl
      exact hind (hval.trans (map_zero _).symm)
    rw [hp0, map_zero]
  have heK_surj : Function.Surjective eK := by
    intro y
    have hle : SK ≤ (eK.range).map (Subalgebra.val SK) := by
      apply Algebra.adjoin_le
      rintro _ ⟨x, rfl⟩
      exact ⟨eK (MvPolynomial.X x), ⟨MvPolynomial.X x, rfl⟩, by simp [eK]⟩
    obtain ⟨z, ⟨p, rfl⟩, hz⟩ := hle y.2
    exact ⟨p, Subtype.ext hz⟩
  let φ_ring : SK →+* SC := RingHom.liftOfSurjective eK.toRingHom heK_surj ⟨eC.toRingHom, hker⟩
  let φ0_ring : SK →+* ℂ := (Subalgebra.val SC).toRingHom.comp φ_ring
  have heK_inj : Function.Injective eK := by
    intro a b hab
    have hind := hsK.1
    rw [algebraicIndependent_iff_injective_aeval] at hind
    have hval : MvPolynomial.aeval (Subtype.val : sK → K) a =
        MvPolynomial.aeval (Subtype.val : sK → K) b := by
      rw [← hcomp]; exact congr_arg Subtype.val hab
    exact hind hval
  have heC_inj : Function.Injective eC := by
    have hindC := hsC.1
    rw [algebraicIndependent_iff_injective_aeval] at hindC
    have hcompC : (Subalgebra.val SC).comp eC =
        (MvPolynomial.aeval (Subtype.val : sC → ℂ)).comp (MvPolynomial.rename emb) := by
      apply MvPolynomial.algHom_ext
      intro x
      simp [eC]
    intro a b hab
    have hval : (MvPolynomial.aeval (Subtype.val : sC → ℂ)) (MvPolynomial.rename emb a) =
        (MvPolynomial.aeval (Subtype.val : sC → ℂ)) (MvPolynomial.rename emb b) := by
      exact (AlgHom.congr_fun hcompC a).symm.trans
        ((congr_arg Subtype.val hab).trans (AlgHom.congr_fun hcompC b))
    exact MvPolynomial.rename_injective emb emb.injective (hindC hval)
  have hφ0_inj : Function.Injective φ0_ring := by
    intro x y hxy
    obtain ⟨px, rfl⟩ := heK_surj x
    obtain ⟨py, rfl⟩ := heK_surj y
    have h1 : ∀ p, φ_ring (eK p) = eC p := fun p =>
      RingHom.liftOfRightInverse_comp_apply eK.toRingHom (Function.surjInv heK_surj)
        (Function.surjInv_eq heK_surj) ⟨eC.toRingHom, hker⟩ p
    have hxy' : φ_ring (eK px) = φ_ring (eK py) := Subtype.ext hxy
    have hEC : eC px = eC py := (h1 px).symm.trans (hxy'.trans (h1 py))
    rw [heC_inj hEC]
  have : Algebra.IsAlgebraic SK K := hsK.isAlgebraic
  exact lift_subalgebra_to_complex SK φ0_ring hφ0_inj

/-- `UltraField 𝒰` embeds as a field into `ℂ` (`main.tex`, lines 3552–3555,
without fixing the diagonal copy of `ℂ`). -/
theorem exists_ringHom_complex : Nonempty (UltraField 𝒰 →+* ℂ) := by
  obtain ⟨sC, hsC⟩ := exists_isTranscendenceBasis ℚ ℂ
  obtain ⟨sK, hsK⟩ := exists_isTranscendenceBasis ℚ (UltraField 𝒰)
  have hC_gt : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have hcard_C : Cardinal.mk sC = Cardinal.mk ℂ := by
    have h := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt
      (R := ℚ) (K := ℂ) (ι := sC) Subtype.val hsC (by simp) hC_gt
    simpa using h.symm
  have hK_le : Cardinal.mk sK ≤ Cardinal.mk (UltraField 𝒰) :=
    Cardinal.mk_le_of_injective Subtype.val_injective
  have hle_sC : Cardinal.mk sK ≤ Cardinal.mk sC := by
    rw [hcard_C]
    exact hK_le.trans (cardinal_mk_le_complex (𝒰 := 𝒰))
  obtain ⟨emb⟩ := (Cardinal.le_def sK sC).mp hle_sC
  exact exists_algHom_of_transcendenceBasis_embed hsK hsC emb

/-- Łoś's theorem for polynomial evaluation: evaluating a polynomial with constant `ℂ`-coefficients
at ultraproduct points equals the ultraproduct of the pointwise evaluations. -/
theorem los_poly_eval {σ : Type*} (P : MvPolynomial σ ℂ) (a : σ → ℕ → ℂ) :
    MvPolynomial.eval₂ (diagRingHom 𝒰) (fun i => mk 𝒰 (a i)) P =
      mk 𝒰 (fun n => MvPolynomial.eval (fun i => a i n) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
    rfl
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval_add, hp, hq, mk_add]
    exact mk_eq_of_forall (fun _ => rfl)
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, hp, mk_mul]
    exact mk_eq_of_forall (fun _ => rfl)

/-- Łoś's theorem for a polynomial equation: vanishing at ultraproduct points holds iff
vanishing holds on a set of indices in `𝒰`. -/
theorem los_poly_eq {σ : Type*} (P : MvPolynomial σ ℂ) (a : σ → ℕ → ℂ) :
    MvPolynomial.eval₂ (diagRingHom 𝒰) (fun i => mk 𝒰 (a i)) P = 0 ↔
      {n : ℕ | MvPolynomial.eval (fun i => a i n) P = 0} ∈ 𝒰 := by
  rw [los_poly_eval]
  have h0 : (0 : UltraField 𝒰) = mk 𝒰 (fun _ => 0) := rfl
  rw [h0, mk_eq_mk]

/-- Łoś's theorem for a polynomial inequation: nonvanishing at ultraproduct points holds iff
nonvanishing holds on a set of indices in `𝒰`. -/
theorem los_poly_ne {σ : Type*} (P : MvPolynomial σ ℂ) (a : σ → ℕ → ℂ) :
    MvPolynomial.eval₂ (diagRingHom 𝒰) (fun i => mk 𝒰 (a i)) P ≠ 0 ↔
      {n : ℕ | MvPolynomial.eval (fun i => a i n) P ≠ 0} ∈ 𝒰 := by
  rw [ne_eq, ← not_iff_not, not_not, los_poly_eq]
  have hcompl : {n : ℕ | MvPolynomial.eval (fun i => a i n) P = 0}ᶜ =
      {n : ℕ | MvPolynomial.eval (fun i => a i n) P ≠ 0} := by
    ext n; simp
  rw [← hcompl, Ultrafilter.compl_mem_iff_notMem, not_not]

lemma biInter_finset_mem_ultra {α : Type*} (s : Finset α) (f : α → Set ℕ)
    (h : ∀ i ∈ s, f i ∈ 𝒰) : (⋂ i ∈ s, f i) ∈ 𝒰 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (⋂ i ∈ (∅ : Finset α), f i) = Set.univ := by
      ext n; simp
    rw [heq]
    exact 𝒰.univ_mem
  | insert a s ha ih =>
    have heq : (⋂ i ∈ insert a s, f i) = f a ∩ ⋂ i ∈ s, f i := by
      ext n
      simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert]
      constructor
      · intro hn; exact ⟨hn a (Or.inl rfl), fun i hi => hn i (Or.inr hi)⟩
      · rintro ⟨ha', hs'⟩ i (rfl | hi)
        · exact ha'
        · exact hs' i hi
    rw [heq]
    have h1 : (⋂ i ∈ s, f i) ∈ 𝒰 :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact 𝒰.inter_mem (h a (Finset.mem_insert_self a s)) h1

/-- Finite-system Łoś descent (`main.tex`, lines 3586–3595):
if a finite system of polynomial equations and inequations with coefficients in `ℂ`
has a solution in `UltraField 𝒰`, then it already has a solution in `ℂ`. -/
theorem exists_index_of_ultra_poly_system {σ : Type*}
    (eqs ineqs : Finset (MvPolynomial σ ℂ))
    (a : σ → ℕ → ℂ)
    (heq : ∀ P ∈ eqs, MvPolynomial.eval₂ (diagRingHom 𝒰) (fun i => mk 𝒰 (a i)) P = 0)
    (hineq : ∀ Q ∈ ineqs, MvPolynomial.eval₂ (diagRingHom 𝒰) (fun i => mk 𝒰 (a i)) Q ≠ 0) :
    ∃ n : ℕ,
      (∀ P ∈ eqs, MvPolynomial.eval (fun i => a i n) P = 0) ∧
      (∀ Q ∈ ineqs, MvPolynomial.eval (fun i => a i n) Q ≠ 0) := by
  have h1 : (⋂ P ∈ eqs, {n : ℕ | MvPolynomial.eval (fun i => a i n) P = 0}) ∈ 𝒰 :=
    biInter_finset_mem_ultra eqs _ (fun P hP => (los_poly_eq P a).mp (heq P hP))
  have h2 : (⋂ Q ∈ ineqs, {n : ℕ | MvPolynomial.eval (fun i => a i n) Q ≠ 0}) ∈ 𝒰 :=
    biInter_finset_mem_ultra ineqs _ (fun Q hQ => (los_poly_ne Q a).mp (hineq Q hQ))
  have hinter : (⋂ P ∈ eqs, {n : ℕ | MvPolynomial.eval (fun i => a i n) P = 0}) ∩
      (⋂ Q ∈ ineqs, {n : ℕ | MvPolynomial.eval (fun i => a i n) Q ≠ 0}) ∈ 𝒰 :=
    𝒰.inter_mem h1 h2
  obtain ⟨n, hn1, hn2⟩ := 𝒰.nonempty_of_mem hinter
  have hn1' : ∀ P ∈ eqs, MvPolynomial.eval (fun i => a i n) P = 0 :=
    fun P hP => (Set.mem_iInter₂.mp hn1) P hP
  have hn2' : ∀ Q ∈ ineqs, MvPolynomial.eval (fun i => a i n) Q ≠ 0 :=
    fun Q hQ => (Set.mem_iInter₂.mp hn2) Q hQ
  exact ⟨n, hn1', hn2'⟩

/-- Finite-system Łoś descent with parameters: given parameter sequences `param : ι → ℕ → ℂ`
and witness sequences `w : κ → ℕ → ℂ`, if the combined ultraproduct evaluation satisfies all
equations in `eqs` and inequations in `ineqs`, then for some index `n : ℕ` the pointwise
tuple `(param · n, w · n)` satisfies the system in `ℂ`. -/
theorem exists_index_of_ultra_poly_system_param {ι κ : Type*}
    (eqs ineqs : Finset (MvPolynomial (ι ⊕ κ) ℂ))
    (param : ι → ℕ → ℂ) (w : κ → ℕ → ℂ)
    (heq : ∀ P ∈ eqs, MvPolynomial.eval₂ (diagRingHom 𝒰)
        (Sum.elim (fun i => mk 𝒰 (param i)) (fun j => mk 𝒰 (w j))) P = 0)
    (hineq : ∀ Q ∈ ineqs, MvPolynomial.eval₂ (diagRingHom 𝒰)
        (Sum.elim (fun i => mk 𝒰 (param i)) (fun j => mk 𝒰 (w j))) Q ≠ 0) :
    ∃ n : ℕ,
      (∀ P ∈ eqs, MvPolynomial.eval (Sum.elim (fun i => param i n) (fun j => w j n)) P = 0) ∧
      (∀ Q ∈ ineqs, MvPolynomial.eval (Sum.elim (fun i => param i n) (fun j => w j n)) Q ≠ 0) := by
  let a : ι ⊕ κ → ℕ → ℂ := Sum.elim param w
  have ha : Sum.elim (fun i => mk 𝒰 (param i)) (fun j => mk 𝒰 (w j)) = fun s => mk 𝒰 (a s) := by
    ext s; cases s <;> rfl
  rw [ha] at heq hineq
  obtain ⟨n, h1, h2⟩ := exists_index_of_ultra_poly_system eqs ineqs a heq hineq
  have hfun : (fun s => a s n) = Sum.elim (fun i => param i n) (fun j => w j n) := by
    ext s; cases s <;> rfl
  refine ⟨n, fun P hP => ?_, fun Q hQ => ?_⟩
  · rw [← hfun]; exact h1 P hP
  · rw [← hfun]; exact h2 Q hQ

end UltraField


/-! ### Part 2: Plane rational maps, Jacobian criterion for dominance, and bounded-degree transfer -/

noncomputable section PlaneRatMaps

/-- Affine coordinate ring `k[X₀, X₁]` of `ℙ²_k`. -/
abbrev PlanePoly := MvPolynomial (Fin 2)

private lemma poly_coeff_zero {k : Type*} [CommRing k] (m : Fin 2 →₀ ℕ) :
    (0 : PlanePoly k).coeff m = 0 := rfl

/-- Rational function field `k(x₀, x₁)` of `ℙ²_k`. -/
abbrev PlaneFunc (k : Type*) [Field k] := FractionRing (PlanePoly k)

/-- A rational map `ℙ²_k ⇢ ℙ²_k` represented by its two affine coordinate functions `(f₀, f₁)`. -/
abbrev PlaneRatMap (k : Type*) [Field k] := PlaneFunc k × PlaneFunc k

/-- View a pair `f = (f₀, f₁)` as a map `Fin 2 → PlaneFunc k`. -/
def ratTuple {k : Type*} [Field k] (f : PlaneRatMap k) : Fin 2 → PlaneFunc k
  | 0 => f.1
  | 1 => f.2

private lemma sum_fin2 (m : Fin 2 →₀ ℕ) : m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Fin.sum_univ_two]

private lemma sum_support_fin2 (m : Fin 2 →₀ ℕ) : ∑ i ∈ m.support, m i = m 0 + m 1 :=
  sum_fin2 m

private lemma fin2_cases (p : Fin 2 → Prop) (h0 : p 0) (h1 : p 1) : ∀ j : Fin 2, p j := by
  intro j; fin_cases j
  · exact h0
  · exact h1

/-- Canonical `k`-algebra homomorphism evaluating a 2-variable polynomial at a plane rational map. -/
def aevalRat {k : Type*} [Field k] (f : PlaneRatMap k) : PlanePoly k →ₐ[k] PlaneFunc k :=
  MvPolynomial.aeval (ratTuple f)

@[simp] lemma aevalRat_X0 {k : Type*} [Field k] (f : PlaneRatMap k) :
    aevalRat f (MvPolynomial.X 0) = f.1 := by
  simp [aevalRat, ratTuple]

@[simp] lemma aevalRat_X1 {k : Type*} [Field k] (f : PlaneRatMap k) :
    aevalRat f (MvPolynomial.X 1) = f.2 := by
  simp [aevalRat, ratTuple]

@[simp] lemma aevalRat_C {k : Type*} [Field k] (f : PlaneRatMap k) (c : k) :
    aevalRat f (MvPolynomial.C c) = algebraMap k (PlaneFunc k) c := by
  simp [aevalRat]

/-- Canonical coercion from `PlanePoly k` to `PlaneFunc k`. -/
def toFunc {k : Type*} [Field k] (p : PlanePoly k) : PlaneFunc k :=
  algebraMap (PlanePoly k) (PlaneFunc k) p

lemma toFunc_injective {k : Type*} [Field k] : Function.Injective (@toFunc k _) :=
  IsFractionRing.injective (PlanePoly k) (PlaneFunc k)

lemma toFunc_zero {k : Type*} [Field k] : toFunc (0 : PlanePoly k) = 0 :=
  map_zero (algebraMap (PlanePoly k) (PlaneFunc k))

lemma toFunc_one {k : Type*} [Field k] : toFunc (1 : PlanePoly k) = 1 :=
  map_one (algebraMap (PlanePoly k) (PlaneFunc k))

lemma toFunc_add {k : Type*} [Field k] (p q : PlanePoly k) :
    toFunc (p + q) = toFunc p + toFunc q :=
  map_add (algebraMap (PlanePoly k) (PlaneFunc k)) p q

lemma toFunc_mul {k : Type*} [Field k] (p q : PlanePoly k) :
    toFunc (p * q) = toFunc p * toFunc q :=
  map_mul (algebraMap (PlanePoly k) (PlaneFunc k)) p q

lemma toFunc_sub {k : Type*} [Field k] (p q : PlanePoly k) :
    toFunc (p - q) = toFunc p - toFunc q :=
  map_sub (algebraMap (PlanePoly k) (PlaneFunc k)) p q

lemma toFunc_pow {k : Type*} [Field k] (p : PlanePoly k) (n : ℕ) :
    toFunc (p ^ n) = (toFunc p) ^ n :=
  map_pow (algebraMap (PlanePoly k) (PlaneFunc k)) p n

lemma toFunc_C {k : Type*} [Field k] (c : k) :
    toFunc (MvPolynomial.C c) = algebraMap k (PlaneFunc k) c := by
  rw [toFunc, IsScalarTower.algebraMap_apply k (PlanePoly k) (PlaneFunc k) c,
    MvPolynomial.algebraMap_eq]

lemma toFunc_ne_zero_iff {k : Type*} [Field k] {p : PlanePoly k} :
    toFunc p ≠ 0 ↔ p ≠ 0 :=
  toFunc_injective.ne_iff' toFunc_zero

/-- Quotient `p / q` in `PlaneFunc k`. -/
def ofFrac {k : Type*} [Field k] (p q : PlanePoly k) : PlaneFunc k :=
  toFunc p / toFunc q

lemma ofFrac_div_one {k : Type*} [Field k] (p : PlanePoly k) :
    ofFrac p 1 = toFunc p := by
  simp [ofFrac, toFunc_one]

lemma ofFrac_eq_iff {k : Type*} [Field k] {p q p' q' : PlanePoly k} (hq : q ≠ 0) (hq' : q' ≠ 0) :
    ofFrac p q = ofFrac p' q' ↔ p * q' = p' * q := by
  have h1 : toFunc q ≠ 0 := toFunc_ne_zero_iff.mpr hq
  have h2 : toFunc q' ≠ 0 := toFunc_ne_zero_iff.mpr hq'
  rw [ofFrac, ofFrac, div_eq_div_iff h1 h2, ← toFunc_mul, ← toFunc_mul]
  exact (@toFunc_injective k _).eq_iff

lemma eq_ofFrac_of_toFunc_eq {k : Type*} [Field k] (u : PlaneFunc k) :
    ∃ p q : PlanePoly k, q ≠ 0 ∧ u = ofFrac p q := by
  obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (PlanePoly k)) u
  have hq : (q : PlanePoly k) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.2
  refine ⟨p, q.1, hq, ?_⟩
  have htq : toFunc q.1 ≠ 0 := toFunc_ne_zero_iff.mpr hq
  rw [ofFrac, eq_div_iff htq]
  exact h

/-- Partial derivative `∂/∂x_i` on `PlaneFunc k`. -/
def pderivFunc {k : Type*} [Field k] (i : Fin 2) (u : PlaneFunc k) : PlaneFunc k :=
  let h := eq_ofFrac_of_toFunc_eq u
  ofFrac (MvPolynomial.pderiv i h.choose * h.choose_spec.choose -
    h.choose * MvPolynomial.pderiv i h.choose_spec.choose)
    (h.choose_spec.choose ^ 2)

private lemma pderiv_quotient_rel {k : Type*} [Field k] (i : Fin 2)
    {p q p₀ q₀ : PlanePoly k} (hrel : p * q₀ = p₀ * q) :
    (MvPolynomial.pderiv i p * q - p * MvPolynomial.pderiv i q) * (q₀ ^ 2) =
    (MvPolynomial.pderiv i p₀ * q₀ - p₀ * MvPolynomial.pderiv i q₀) * (q ^ 2) := by
  have hd : MvPolynomial.pderiv i p * q₀ + p * MvPolynomial.pderiv i q₀ =
      MvPolynomial.pderiv i p₀ * q + p₀ * MvPolynomial.pderiv i q := by
    have := congr_arg (MvPolynomial.pderiv i) hrel
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at this
    exact this
  linear_combination (q * q₀) * hd - (MvPolynomial.pderiv i q * q₀ + MvPolynomial.pderiv i q₀ * q) * hrel

lemma pderivFunc_ofFrac {k : Type*} [Field k] (i : Fin 2) {p q : PlanePoly k} (hq : q ≠ 0) :
    pderivFunc i (ofFrac p q) =
      ofFrac (MvPolynomial.pderiv i p * q - p * MvPolynomial.pderiv i q) (q ^ 2) := by
  set h := eq_ofFrac_of_toFunc_eq (ofFrac p q)
  have hq₀ : h.choose_spec.choose ≠ 0 := h.choose_spec.choose_spec.1
  have hrel : p * h.choose_spec.choose = h.choose * q :=
    (ofFrac_eq_iff hq hq₀).mp h.choose_spec.choose_spec.2
  unfold pderivFunc
  exact ((ofFrac_eq_iff (pow_ne_zero 2 hq) (pow_ne_zero 2 hq₀)).mpr
    (pderiv_quotient_rel i hrel)).symm

lemma pderivFunc_toFunc {k : Type*} [Field k] (i : Fin 2) (p : PlanePoly k) :
    pderivFunc i (toFunc p) = toFunc (MvPolynomial.pderiv i p) := by
  have h1 : toFunc p = ofFrac p 1 := by rw [ofFrac, toFunc_one, div_one]
  rw [h1, pderivFunc_ofFrac i one_ne_zero]
  have h2 : (MvPolynomial.pderiv i p * 1 - p * MvPolynomial.pderiv i 1 : PlanePoly k) =
      MvPolynomial.pderiv i p := by
    rw [MvPolynomial.pderiv_one]; ring
  rw [h2, ofFrac, one_pow, toFunc_one, div_one]

lemma pderivFunc_const {k : Type*} [Field k] (i : Fin 2) (c : k) :
    pderivFunc i (toFunc (MvPolynomial.C c)) = 0 := by
  rw [pderivFunc_toFunc, MvPolynomial.pderiv_C, toFunc_zero]

lemma pderivFunc_zero {k : Type*} [Field k] (i : Fin 2) :
    pderivFunc i (0 : PlaneFunc k) = 0 := by
  have h0 : (0 : PlaneFunc k) = toFunc (MvPolynomial.C (0 : k)) := by
    have : MvPolynomial.C (0 : k) = (0 : PlanePoly k) := map_zero MvPolynomial.C
    rw [this, toFunc_zero]
  exact (congr_arg (pderivFunc i) h0).trans (pderivFunc_const i (0 : k))

lemma pderivFunc_one {k : Type*} [Field k] (i : Fin 2) :
    pderivFunc i (1 : PlaneFunc k) = 0 := by
  have h1 : (1 : PlaneFunc k) = toFunc (MvPolynomial.C (1 : k)) := by
    have : MvPolynomial.C (1 : k) = (1 : PlanePoly k) := map_one MvPolynomial.C
    rw [this, toFunc_one]
  exact (congr_arg (pderivFunc i) h1).trans (pderivFunc_const i (1 : k))

lemma pderivFunc_X {k : Type*} [Field k] (i j : Fin 2) :
    pderivFunc i (toFunc (MvPolynomial.X j : PlanePoly k)) = if i = j then 1 else 0 := by
  rw [pderivFunc_toFunc]
  by_cases h : i = j
  · subst h; rw [MvPolynomial.pderiv_X_self (R := k) (i := i), toFunc_one]; simp
  · rw [MvPolynomial.pderiv_X_of_ne (R := k) (i := i) (j := j) (Ne.symm h), toFunc_zero]; simp [h]

lemma pderivFunc_add {k : Type*} [Field k] (i : Fin 2) (u v : PlaneFunc k) :
    pderivFunc i (u + v) = pderivFunc i u + pderivFunc i v := by
  obtain ⟨p, q, hq, rfl⟩ := eq_ofFrac_of_toFunc_eq u
  obtain ⟨p', q', hq', rfl⟩ := eq_ofFrac_of_toFunc_eq v
  have hqq' : q * q' ≠ 0 := mul_ne_zero hq hq'
  have hadd : ofFrac p q + ofFrac p' q' = ofFrac (p * q' + p' * q) (q * q') := by
    have h1 : toFunc q ≠ 0 := toFunc_ne_zero_iff.mpr hq
    have h2 : toFunc q' ≠ 0 := toFunc_ne_zero_iff.mpr hq'
    rw [ofFrac, ofFrac, ofFrac, div_add_div _ _ h1 h2]
    simp only [toFunc_add, toFunc_mul]; ring
  rw [hadd, pderivFunc_ofFrac i hqq', pderivFunc_ofFrac i hq, pderivFunc_ofFrac i hq']
  have h1 : toFunc q ≠ 0 := toFunc_ne_zero_iff.mpr hq
  have h2 : toFunc q' ≠ 0 := toFunc_ne_zero_iff.mpr hq'
  have h1sq : toFunc q ^ 2 ≠ 0 := pow_ne_zero 2 h1
  have h2sq : toFunc q' ^ 2 ≠ 0 := pow_ne_zero 2 h2
  simp only [ofFrac, toFunc_pow, toFunc_mul, toFunc_add, toFunc_sub, map_add, MvPolynomial.pderiv_mul]
  field_simp [h1, h2, h1sq, h2sq]
  ring

lemma pderivFunc_mul {k : Type*} [Field k] (i : Fin 2) (u v : PlaneFunc k) :
    pderivFunc i (u * v) = pderivFunc i u * v + u * pderivFunc i v := by
  obtain ⟨p, q, hq, rfl⟩ := eq_ofFrac_of_toFunc_eq u
  obtain ⟨p', q', hq', rfl⟩ := eq_ofFrac_of_toFunc_eq v
  have hqq' : q * q' ≠ 0 := mul_ne_zero hq hq'
  have hmul : ofFrac p q * ofFrac p' q' = ofFrac (p * p') (q * q') := by
    rw [ofFrac, ofFrac, ofFrac, div_mul_div_comm, toFunc_mul, toFunc_mul]
  rw [hmul, pderivFunc_ofFrac i hqq', pderivFunc_ofFrac i hq, pderivFunc_ofFrac i hq']
  have h1 : toFunc q ≠ 0 := toFunc_ne_zero_iff.mpr hq
  have h2 : toFunc q' ≠ 0 := toFunc_ne_zero_iff.mpr hq'
  have h1sq : toFunc q ^ 2 ≠ 0 := pow_ne_zero 2 h1
  have h2sq : toFunc q' ^ 2 ≠ 0 := pow_ne_zero 2 h2
  simp only [ofFrac, toFunc_pow, toFunc_mul, toFunc_add, toFunc_sub, MvPolynomial.pderiv_mul]
  field_simp [h1, h2, h1sq, h2sq]
  ring

lemma pderivFunc_neg {k : Type*} [Field k] (i : Fin 2) (u : PlaneFunc k) :
    pderivFunc i (-u) = -pderivFunc i u := by
  have h := pderivFunc_add i u (-u)
  rw [add_neg_cancel, pderivFunc_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma pderivFunc_sub {k : Type*} [Field k] (i : Fin 2) (u v : PlaneFunc k) :
    pderivFunc i (u - v) = pderivFunc i u - pderivFunc i v := by
  rw [sub_eq_add_neg, pderivFunc_add, pderivFunc_neg, sub_eq_add_neg]

lemma pderivFunc_div {k : Type*} [Field k] (i : Fin 2) (A B : PlaneFunc k) (hB : B ≠ 0) :
    pderivFunc i (A / B) = (pderivFunc i A * B - A * pderivFunc i B) / B ^ 2 := by
  rw [div_eq_mul_inv, pderivFunc_mul]
  have hinv : pderivFunc i B⁻¹ = -(B⁻¹ ^ 2 * pderivFunc i B) := by
    have h1 := congr_arg (pderivFunc i) (mul_inv_cancel₀ hB)
    rw [pderivFunc_one, pderivFunc_mul] at h1
    have hBeq : B * pderivFunc i B⁻¹ = -(B⁻¹ * pderivFunc i B) := by rw [mul_comm (pderivFunc i B) B⁻¹] at h1; exact eq_neg_of_add_eq_zero_right h1
    apply mul_left_cancel₀ (pow_ne_zero 2 hB)
    calc B ^ 2 * pderivFunc i B⁻¹
        = B * (B * pderivFunc i B⁻¹) := by ring
      _ = B * (-(B⁻¹ * pderivFunc i B)) := by rw [hBeq]
      _ = -(B * B⁻¹) * pderivFunc i B := by ring
      _ = -pderivFunc i B := by rw [mul_inv_cancel₀ hB]; ring
      _ = -((B ^ 2 * B⁻¹ ^ 2) * pderivFunc i B) := by
            rw [← mul_pow B B⁻¹ 2, mul_inv_cancel₀ hB]; simp
      _ = B ^ 2 * -(B⁻¹ ^ 2 * pderivFunc i B) := by ring
  rw [hinv]
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
  rw [eq_div_iff hB2]
  calc (pderivFunc i A * B⁻¹ + A * -(B⁻¹ ^ 2 * pderivFunc i B)) * B ^ 2
      = pderivFunc i A * B⁻¹ * B ^ 2 - A * (B ^ 2 * B⁻¹ ^ 2) * pderivFunc i B := by ring
    _ = pderivFunc i A * (B⁻¹ * B) * B - A * ((B * B⁻¹) ^ 2) * pderivFunc i B := by
          rw [← mul_pow B B⁻¹ 2]; ring
    _ = pderivFunc i A * B - A * pderivFunc i B := by rw [inv_mul_cancel₀ hB, mul_inv_cancel₀ hB]; ring

lemma pderivFunc_pow {k : Type*} [Field k] (i : Fin 2) (u : PlaneFunc k) (n : ℕ) :
    pderivFunc i (u ^ n) = (n : PlaneFunc k) * u ^ (n - 1) * pderivFunc i u := by
  induction n with
  | zero => simp [pderivFunc_one]
  | succ n ih =>
    rw [pow_succ, pderivFunc_mul, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      ring

/-- `pderivFunc i` as a `k`-linear `Derivation` on `PlaneFunc k`. -/
def pderivDeriv {k : Type*} [Field k] (i : Fin 2) : Derivation k (PlaneFunc k) (PlaneFunc k) where
  toFun := pderivFunc i
  map_add' := pderivFunc_add i
  map_smul' r u := by
    rw [Algebra.smul_def, Algebra.smul_def, pderivFunc_mul]
    have hc : pderivFunc i (algebraMap k (PlaneFunc k) r) = 0 := by
      rw [← toFunc_C, pderivFunc_const]
    rw [hc, zero_mul, zero_add, RingHom.id_apply]
  map_one_eq_zero' := pderivFunc_one i
  leibniz' u v := by
    change pderivFunc i (u * v) = u • pderivFunc i v + v • pderivFunc i u
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply,
      pderivFunc_mul, add_comm, mul_comm v (pderivFunc i u)]

/-- The Jacobian determinant `∂₀ f₀ · ∂₁ f₁ - ∂₁ f₀ · ∂₀ f₁` of a plane rational map `f`. -/
def jacobian {k : Type*} [Field k] (f : PlaneRatMap k) : PlaneFunc k :=
  pderivFunc 0 f.1 * pderivFunc 1 f.2 - pderivFunc 1 f.1 * pderivFunc 0 f.2



/-- The identity plane rational map `(x₀, x₁)`. -/
def ratId {k : Type*} [Field k] : PlaneRatMap k :=
  (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.X 1))

/-- Chain rule for evaluating a 2-variable polynomial at a plane rational map `f`. -/
lemma pderivFunc_aevalRat {k : Type*} [Field k] (i : Fin 2) (P : PlanePoly k) (f : PlaneRatMap k) :
    pderivFunc i (aevalRat f P) =
      aevalRat f (MvPolynomial.pderiv 0 P) * pderivFunc i f.1 +
      aevalRat f (MvPolynomial.pderiv 1 P) * pderivFunc i f.2 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aevalRat_C, ← toFunc_C, pderivFunc_const, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C,
      map_zero, zero_mul, zero_mul, add_zero]
  | add p q hp hq =>
    simp only [map_add, pderivFunc_add, hp, hq]
    ring
  | mul_X p j hp =>
    refine fin2_cases (fun j : Fin 2 =>
      pderivFunc i (aevalRat f (p * MvPolynomial.X j)) =
        aevalRat f (MvPolynomial.pderiv 0 (p * MvPolynomial.X j)) * pderivFunc i f.1 +
        aevalRat f (MvPolynomial.pderiv 1 (p * MvPolynomial.X j)) * pderivFunc i f.2) ?_ ?_ j
    · have hp00 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (0 : Fin 2) : PlanePoly k) = 1 :=
        MvPolynomial.pderiv_X_self 0
      have hp01 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2) : PlanePoly k) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      simp only [map_mul, aevalRat_X0, pderivFunc_mul, hp, MvPolynomial.pderiv_mul,
        hp00, hp01, map_add, map_one, map_zero]
      ring
    · have hp11 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2) : PlanePoly k) = 1 :=
        MvPolynomial.pderiv_X_self 1
      have hp10 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (1 : Fin 2) : PlanePoly k) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      simp only [map_mul, aevalRat_X1, pderivFunc_mul, hp, MvPolynomial.pderiv_mul,
        hp11, hp10, map_add, map_one, map_zero]
      ring

/-- Helper: single-step partial derivative of a monomial in 2 variables. -/
private lemma pderiv_monomial_fin2 {k : Type*} [CommRing k] (i : Fin 2) (m : Fin 2 →₀ ℕ) (r : k) :
    MvPolynomial.pderiv i (MvPolynomial.monomial m r) =
      MvPolynomial.monomial (m - Finsupp.single i 1) (r * (m i : k)) := by
  fin_cases i
  · simp [MvPolynomial.pderiv_monomial]
  · simp [MvPolynomial.pderiv_monomial]

/-- Higher-order partial derivatives on `PlanePoly k`: `(∂₀)^[a] ((∂₁)^[b] P)`. -/
def iterPDeriv {k : Type*} [CommSemiring k] (a b : ℕ) (P : PlanePoly k) : PlanePoly k :=
  (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] P)

lemma iterPDeriv_zero_zero {k : Type*} [CommSemiring k] (P : PlanePoly k) :
    iterPDeriv 0 0 P = P := rfl

lemma iterPDeriv_succ_left {k : Type*} [CommSemiring k] (a b : ℕ) (P : PlanePoly k) :
    iterPDeriv (a + 1) b P = MvPolynomial.pderiv 0 (iterPDeriv a b P) := by
  unfold iterPDeriv
  exact Function.iterate_succ_apply' (MvPolynomial.pderiv (0 : Fin 2)) a _

private lemma pderiv_comm_fin2 {k : Type*} [CommSemiring k] (P : PlanePoly k) :
    MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv (1 : Fin 2) P) =
      MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.pderiv (0 : Fin 2) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    refine fin2_cases (fun j : Fin 2 =>
      MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv (1 : Fin 2) (p * MvPolynomial.X j)) =
      MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.pderiv (0 : Fin 2) (p * MvPolynomial.X j))) ?_ ?_ i
    · have h00 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (0 : Fin 2) : PlanePoly k) = 1 :=
        MvPolynomial.pderiv_X_self 0
      have h01 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2) : PlanePoly k) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_one, h00, h01, hp, map_add, map_zero]; ring
    · have h11 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2) : PlanePoly k) = 1 :=
        MvPolynomial.pderiv_X_self 1
      have h10 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (1 : Fin 2) : PlanePoly k) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_one, h11, h10, hp, map_add, map_zero]; ring

lemma iterPDeriv_succ_right {k : Type*} [CommSemiring k] (a b : ℕ) (P : PlanePoly k) :
    iterPDeriv a (b + 1) P = MvPolynomial.pderiv 1 (iterPDeriv a b P) := by
  unfold iterPDeriv
  have h : (MvPolynomial.pderiv (1 : Fin 2))^[b + 1] P =
      MvPolynomial.pderiv 1 ((MvPolynomial.pderiv (1 : Fin 2))^[b] P) :=
    Function.iterate_succ_apply' (MvPolynomial.pderiv (1 : Fin 2)) b P
  change (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b + 1] P) =
    MvPolynomial.pderiv 1 ((MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] P))
  rw [h]
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_comm_fin2]
    exact congr_arg (MvPolynomial.pderiv 1) (Function.iterate_succ_apply' (MvPolynomial.pderiv (0 : Fin 2)) a _).symm

lemma iterPDeriv_monomial {k : Type*} [CommRing k] (a b : ℕ) (m : Fin 2 →₀ ℕ) (c : k) :
    iterPDeriv a b (MvPolynomial.monomial m c) =
      if a ≤ m 0 ∧ b ≤ m 1 then
        MvPolynomial.monomial (m - Finsupp.single (0 : Fin 2) a - Finsupp.single (1 : Fin 2) b)
          (c * ((Nat.descFactorial (m 0) a * Nat.descFactorial (m 1) b : ℕ) : k))
      else 0 := by
  have hiter : ∀ (i : Fin 2) (n : ℕ) (m' : Fin 2 →₀ ℕ) (r : k),
      (MvPolynomial.pderiv i)^[n] (MvPolynomial.monomial m' r) =
        if n ≤ m' i then
          MvPolynomial.monomial (m' - Finsupp.single i n) (r * ((Nat.descFactorial (m' i) n : ℕ) : k))
        else 0 := by
    intro i n
    induction n with
    | zero => intro m' r; simp
    | succ n ih =>
      intro m' r
      rw [Function.iterate_succ_apply', ih m' r]
      have hstep : n + 1 ≤ m' i ↔ n ≤ m' i ∧ 1 ≤ m' i - n := by omega
      by_cases hle : n ≤ m' i
      · simp only [hle, ↓reduceIte]; rw [pderiv_monomial_fin2]
        have hmi : (m' - Finsupp.single i n) i = m' i - n := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        have hm2 : m' - Finsupp.single i n - Finsupp.single i 1 = m' - Finsupp.single i (n + 1) := by
          apply Finsupp.ext; intro j
          by_cases hj : j = i
          · subst hj; rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_same, tsub_tsub]
          · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne hj, Finsupp.single_eq_of_ne hj, Finsupp.single_eq_of_ne hj,
              tsub_zero, tsub_zero]
        by_cases h1 : 1 ≤ m' i - n
        · have hle' : n + 1 ≤ m' i := hstep.mpr ⟨hle, h1⟩
          simp [hle', hm2, hmi]
          congr 1
          ring
        · have hnot : ¬ (n + 1 ≤ m' i) := fun h => h1 ((hstep.mp h).2)
          have hm0 : m' i - n = 0 := by omega
          simp [hnot, hm0]
      · have hnot : ¬ (n + 1 ≤ m' i) := by omega
        simp [hle, hnot]
  unfold iterPDeriv
  rw [hiter (1 : Fin 2) b m c]
  by_cases hb : b ≤ m 1
  · simp only [hb, ↓reduceIte]; rw [hiter (0 : Fin 2) a _ _]
    have h0eq : (m - Finsupp.single (1 : Fin 2) b) (0 : Fin 2) = m 0 := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero]
    have hsub_eq : m - Finsupp.single (1 : Fin 2) b - Finsupp.single (0 : Fin 2) a =
        m - Finsupp.single (0 : Fin 2) a - Finsupp.single (1 : Fin 2) b := by
      apply Finsupp.ext; intro j
      refine fin2_cases (fun j : Fin 2 =>
        (m - Finsupp.single (1 : Fin 2) b - Finsupp.single (0 : Fin 2) a) j =
        (m - Finsupp.single (0 : Fin 2) a - Finsupp.single (1 : Fin 2) b) j) ?_ ?_ j
      · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero]
        omega
      · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero]
        omega
    rw [h0eq, hsub_eq]
    by_cases ha : a ≤ m 0
    · simp only [ha, true_and, ↓reduceIte]
      congr 1; simp only [Nat.cast_mul]; ring
    · simp only [ha, false_and, ↓reduceIte]
  · simp only [hb, ↓reduceIte]
    have hzero : ∀ n, (MvPolynomial.pderiv (0 : Fin 2))^[n] (0 : PlanePoly k) = 0 := by
      intro n; induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [hzero a]; simp

lemma iterPDeriv_add {k : Type*} [CommSemiring k] (a b : ℕ) (P Q : PlanePoly k) :
    iterPDeriv a b (P + Q) = iterPDeriv a b P + iterPDeriv a b Q := by
  unfold iterPDeriv
  have h0 : ∀ n (X Y : PlanePoly k), (MvPolynomial.pderiv (0 : Fin 2))^[n] (X + Y) =
      (MvPolynomial.pderiv (0 : Fin 2))^[n] X + (MvPolynomial.pderiv (0 : Fin 2))^[n] Y := by
    intro n; induction n with
    | zero => intro X Y; rfl
    | succ n ih => intro X Y; simp only [Function.iterate_succ_apply', ih, map_add]
  have h1 : ∀ n (X Y : PlanePoly k), (MvPolynomial.pderiv (1 : Fin 2))^[n] (X + Y) =
      (MvPolynomial.pderiv (1 : Fin 2))^[n] X + (MvPolynomial.pderiv (1 : Fin 2))^[n] Y := by
    intro n; induction n with
    | zero => intro X Y; rfl
    | succ n ih => intro X Y; simp only [Function.iterate_succ_apply', ih, map_add]
  rw [h1, h0]

lemma iterPDeriv_sum {k : Type*} [CommSemiring k] {ι : Type*} (s : Finset ι) (f : ι → PlanePoly k)
    (a b : ℕ) : iterPDeriv a b (∑ i ∈ s, f i) = ∑ i ∈ s, iterPDeriv a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold iterPDeriv
    have h0 : ∀ n, (MvPolynomial.pderiv (0 : Fin 2))^[n] (0 : PlanePoly k) = 0 := fun n => by
      induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
    have h1 : ∀ n, (MvPolynomial.pderiv (1 : Fin 2))^[n] (0 : PlanePoly k) = 0 := fun n => by
      induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
    simp [h0, h1]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, iterPDeriv_add, ih, Finset.sum_insert hi]

lemma iterPDeriv_eq_zero_of_totalDegree_lt {k : Type*} [CommRing k] {P : PlanePoly k} {a b : ℕ}
    (h : P.totalDegree < a + b) : iterPDeriv a b P = 0 := by
  rw [P.as_sum, iterPDeriv_sum]
  apply Finset.sum_eq_zero
  intro m hm
  rw [iterPDeriv_monomial]
  split_ifs with hab
  · have hdeg : m.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
    have hsum : m.sum (fun _ e => e) = m 0 + m 1 := sum_fin2 m
    exfalso; omega
  · rfl

lemma iterPDeriv_self_ne_zero {k : Type*} [CommRing k] [IsDomain k] [CharZero k] {P : PlanePoly k}
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : iterPDeriv (m 0) (m 1) P ≠ 0 := by
  have hcoeff : (iterPDeriv (m 0) (m 1) P).coeff 0 ≠ 0 := by
    rw [P.as_sum, iterPDeriv_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · rw [iterPDeriv_monomial]; simp only [le_rfl, and_self, ↓reduceIte, MvPolynomial.coeff_monomial]
      have h0 : m - Finsupp.single (0 : Fin 2) (m 0) - Finsupp.single (1 : Fin 2) (m 1) = 0 := by
        apply Finsupp.ext; intro j
        refine fin2_cases (fun j : Fin 2 =>
          (m - Finsupp.single (0 : Fin 2) (m 0) - Finsupp.single (1 : Fin 2) (m 1)) j = (0 : Fin 2 →₀ ℕ) j) ?_ ?_ j
        · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero, tsub_self]; rfl
        · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, tsub_self]; rfl
      simp only [h0.symm, ↓reduceIte]
      have hdf0 : Nat.descFactorial (m 0) (m 0) = Nat.factorial (m 0) := Nat.descFactorial_self (m 0)
      have hdf1 : Nat.descFactorial (m 1) (m 1) = Nat.factorial (m 1) := Nat.descFactorial_self (m 1)
      rw [hdf0, hdf1]
      have hfac : ((Nat.factorial (m 0) * Nat.factorial (m 1) : ℕ) : k) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hfac
    · intro m' _ hne
      rw [iterPDeriv_monomial]
      split_ifs with hle
      · rw [MvPolynomial.coeff_monomial]
        split_ifs with h0
        · exfalso
          apply hne
          apply Finsupp.ext
          have hj0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h0
          have hj1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h0
          rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero, Finsupp.zero_apply] at hj0
          rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, Finsupp.zero_apply] at hj1
          intro j
          refine fin2_cases (fun j : Fin 2 => m' j = m j) ?_ ?_ j
          · have hle' : m 0 ≤ m' 0 := hle.1
            omega
          · have hle' : m 1 ≤ m' 1 := hle.2
            omega
        · rfl
      · simp
    · intro h; exact absurd hm h
  intro h0
  rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact hcoeff rfl

/-- Core higher-derivative proportionality identity:
if `∂₀ p * q = p * ∂₀ q` and `∂₁ p * q = p * ∂₁ q` with `q ≠ 0`, then
`iterPDeriv a b p * q = p * iterPDeriv a b q` for all `a, b : ℕ`. -/
lemma iterPDeriv_cross_mul {k : Type*} [CommRing k] [IsDomain k] {p q : PlanePoly k} (hq : q ≠ 0)
    (h0 : MvPolynomial.pderiv 0 p * q = p * MvPolynomial.pderiv 0 q)
    (h1 : MvPolynomial.pderiv 1 p * q = p * MvPolynomial.pderiv 1 q) :
    ∀ a b : ℕ, iterPDeriv a b p * q = p * iterPDeriv a b q := by
  intro a
  induction a with
  | zero =>
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [iterPDeriv_succ_right, iterPDeriv_succ_right]
      have hd := congr_arg (MvPolynomial.pderiv 1) ih
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at hd
      have hmid : iterPDeriv 0 b p * MvPolynomial.pderiv 1 q =
          MvPolynomial.pderiv 1 p * iterPDeriv 0 b q := by
        apply mul_right_cancel₀ hq
        calc iterPDeriv 0 b p * MvPolynomial.pderiv 1 q * q
            = iterPDeriv 0 b p * (MvPolynomial.pderiv 1 q * q) := by ring
          _ = iterPDeriv 0 b p * (q * MvPolynomial.pderiv 1 q) := by ring
          _ = (iterPDeriv 0 b p * q) * MvPolynomial.pderiv 1 q := by ring
          _ = (p * iterPDeriv 0 b q) * MvPolynomial.pderiv 1 q := by rw [ih]
          _ = (p * MvPolynomial.pderiv 1 q) * iterPDeriv 0 b q := by ring
          _ = (MvPolynomial.pderiv 1 p * q) * iterPDeriv 0 b q := by rw [← h1]
          _ = MvPolynomial.pderiv 1 p * iterPDeriv 0 b q * q := by ring
      rw [add_comm (MvPolynomial.pderiv 1 p * iterPDeriv 0 b q)] at hd
      rw [hmid] at hd
      exact add_right_cancel hd
  | succ a iha =>
    intro b
    rw [iterPDeriv_succ_left, iterPDeriv_succ_left]
    have hd := congr_arg (MvPolynomial.pderiv 0) (iha b)
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at hd
    have hmid : iterPDeriv a b p * MvPolynomial.pderiv 0 q =
        MvPolynomial.pderiv 0 p * iterPDeriv a b q := by
      apply mul_right_cancel₀ hq
      calc iterPDeriv a b p * MvPolynomial.pderiv 0 q * q
          = iterPDeriv a b p * (MvPolynomial.pderiv 0 q * q) := by ring
        _ = iterPDeriv a b p * (q * MvPolynomial.pderiv 0 q) := by ring
        _ = (iterPDeriv a b p * q) * MvPolynomial.pderiv 0 q := by ring
        _ = (p * iterPDeriv a b q) * MvPolynomial.pderiv 0 q := by rw [iha b]
        _ = (p * MvPolynomial.pderiv 0 q) * iterPDeriv a b q := by ring
        _ = (MvPolynomial.pderiv 0 p * q) * iterPDeriv a b q := by rw [← h0]
        _ = MvPolynomial.pderiv 0 p * iterPDeriv a b q * q := by ring
    rw [add_comm (MvPolynomial.pderiv 0 p * iterPDeriv a b q)] at hd
    rw [hmid] at hd
    exact add_right_cancel hd



/-- Euler's homogeneous function theorem on `PlanePoly k`:
for homogeneous `H` of degree `d`, `X₀ * ∂₀ H + X₁ * ∂₁ H = d • H`. -/
lemma euler_homogeneousComponent {k : Type*} [CommRing k] (d : ℕ) (P : PlanePoly k) :
    MvPolynomial.X 0 * MvPolynomial.pderiv 0 (MvPolynomial.homogeneousComponent d P) +
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 (MvPolynomial.homogeneousComponent d P) =
      (d : PlanePoly k) * MvPolynomial.homogeneousComponent d P := by
  set H := MvPolynomial.homogeneousComponent d P
  have hH : H.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d P
  have hsum : MvPolynomial.X 0 * MvPolynomial.pderiv 0 H + MvPolynomial.X 1 * MvPolynomial.pderiv 1 H =
      ∑ m ∈ H.support, (MvPolynomial.X 0 * MvPolynomial.pderiv 0 (MvPolynomial.monomial m (H.coeff m)) +
        MvPolynomial.X 1 * MvPolynomial.pderiv 1 (MvPolynomial.monomial m (H.coeff m))) := by
    conv_lhs => rw [H.as_sum]
    simp only [map_sum, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsum]
  conv_rhs => rw [H.as_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m 0 + m 1 = d := by
    have hw := hH (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at hw
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
    rw [← sum_fin2]; exact hw
  rw [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.X_mul_pderiv_monomial,
    ← add_nsmul, hdeg, nsmul_eq_mul]

private lemma pderiv_coeff_eq {k : Type*} [CommRing k] (i : Fin 2) (P : PlanePoly k) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.pderiv i P).coeff m = ((m i + 1 : ℕ) : k) * P.coeff (m + Finsupp.single i 1) := by
  rw [MvPolynomial.coeff_pderiv, mul_comm, Nat.cast_add, Nat.cast_one]

/-- Homogeneous component of `∂_i P` at degree `d` when `P.totalDegree ≤ d + 1`. -/
lemma homogeneousComponent_pderiv {k : Type*} [CommRing k] (i : Fin 2) (P : PlanePoly k) (d : ℕ) :
    MvPolynomial.homogeneousComponent d (MvPolynomial.pderiv i P) =
      MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent (d + 1) P) := by
  apply MvPolynomial.ext
  intro m
  simp only [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_apply, pderiv_coeff_eq,
    sum_support_fin2]
  have hsum_add : ((m + (Finsupp.single i 1 : Fin 2 →₀ ℕ)) 0) +
      ((m + (Finsupp.single i 1 : Fin 2 →₀ ℕ)) 1) = m 0 + m 1 + 1 := by
    refine fin2_cases (fun j : Fin 2 =>
      (m + (Finsupp.single j (1 : ℕ) : Fin 2 →₀ ℕ)) 0 + (m + (Finsupp.single j (1 : ℕ) : Fin 2 →₀ ℕ)) 1 =
      m 0 + m 1 + 1) ?_ ?_ i
    · simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]; omega
    · simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]; omega
  rw [hsum_add]
  split_ifs with h1 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · simp

lemma pderiv_totalDegree_le {k : Type*} [CommRing k] (i : Fin 2) (P : PlanePoly k) :
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hne : (MvPolynomial.pderiv i P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [pderiv_coeff_eq] at hne
  have hP_ne : P.coeff (m + Finsupp.single i 1) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hne; exact hne rfl
  have hmem : m + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hP_ne
  have hle : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [sum_fin2, sum_fin2]; fin_cases i <;> simp <;> omega
  omega

/-- Homogeneous component of a product of polynomials when top degrees add to `n`. -/
lemma homogeneousComponent_mul_of_top {k : Type*} [CommRing k] {f g : PlanePoly k} {n a b : ℕ}
    (hf : ∀ s, a < s.sum (fun _ e => e) → f.coeff s = 0)
    (hg : ∀ s, b < s.sum (fun _ e => e) → g.coeff s = 0)
    (hab : a + b = n) :
    MvPolynomial.homogeneousComponent n (f * g) =
      MvPolynomial.homogeneousComponent a f * MvPolynomial.homogeneousComponent b g := by
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul]
  conv_rhs => rw [MvPolynomial.coeff_mul]
  split_ifs with hm_eq
  · apply Finset.sum_congr rfl
    intro uv huv
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    have hdeg1 : uv.1.degree = uv.1.sum (fun _ e => e) := rfl
    have hdeg2 : uv.2.degree = uv.2.sum (fun _ e => e) := rfl
    have hdegm : m.degree = m.sum (fun _ e => e) := rfl
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have hsum_uv : uv.1.sum (fun _ e => e) + uv.2.sum (fun _ e => e) = a + b := by
      rw [hab, ← hm_eq, hdegm]
      change _ = m.sum (fun _ e => e)
      rw [← huv, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    by_cases h1 : uv.1.sum (fun _ e => e) = a
    · have h2 : uv.2.sum (fun _ e => e) = b := by omega
      rw [hdeg1, hdeg2, h1, h2]; simp
    · by_cases h1gt : a < uv.1.sum (fun _ e => e)
      · have h2ne : uv.2.degree ≠ b := by rw [hdeg2]; omega
        rw [hdeg1, hf uv.1 h1gt]; simp [h2ne]
      · have h2gt : b < uv.2.sum (fun _ e => e) := by omega
        rw [hdeg1, hg uv.2 h2gt]; simp [h1]
  · symm
    apply Finset.sum_eq_zero
    intro uv huv
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have hm_ne : uv.1.sum (fun _ e => e) + uv.2.sum (fun _ e => e) ≠ a + b := by
      rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), huv, hab, show m.sum (fun _ e => e) = Finsupp.degree m from rfl]
      exact hm_eq
    have hsum_uv : uv.1 0 + uv.1 1 + (uv.2 0 + uv.2 1) = uv.1.sum (fun _ e => e) + uv.2.sum (fun _ e => e) := by
      rw [sum_fin2, sum_fin2]
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · by_cases h1eq : uv.1 0 + uv.1 1 = a
      · have h2ne : uv.2.degree ≠ b := by
          rw [show uv.2.degree = uv.2 0 + uv.2 1 from sum_fin2 uv.2]
          rw [sum_fin2, sum_fin2] at hlt; omega
        simp [h2ne]
      · have h1ne : uv.1.degree ≠ a := by
          rw [show uv.1.degree = uv.1 0 + uv.1 1 from sum_fin2 uv.1]; exact h1eq
        simp [h1ne]
    · by_cases h1gt : a < uv.1 0 + uv.1 1
      · have h1gt' : a < uv.1.sum (fun _ e => e) := by rw [sum_fin2]; exact h1gt
        simp [hf uv.1 h1gt']
      · have h2gt : b < uv.2 0 + uv.2 1 := by omega
        have h2gt' : b < uv.2.sum (fun _ e => e) := by rw [sum_fin2]; exact h2gt
        simp [hg uv.2 h2gt']

/-- In characteristic zero, a polynomial of positive total degree has a nonzero partial derivative. -/
lemma exists_pderiv_ne_zero_of_pos_totalDegree {k : Type*} [CommRing k] [IsDomain k] [CharZero k]
    {P : PlanePoly k} (hP : 0 < P.totalDegree) :
    MvPolynomial.pderiv 0 P ≠ 0 ∨ MvPolynomial.pderiv 1 P ≠ 0 := by
  by_contra h
  push Not at h
  have htop_ne : MvPolynomial.homogeneousComponent P.totalDegree P ≠ 0 := by
    have hne : P.support.Nonempty :=
      MvPolynomial.support_nonempty.mpr (by intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hP; omega)
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup P.support hne (fun m => m.sum (fun _ e => e))
    intro h0
    have hc : (MvPolynomial.homogeneousComponent P.totalDegree P).coeff m = 0 := by
      rw [h0]; exact poly_coeff_zero m
    have hdeg' : m 0 + m 1 = P.totalDegree := by
      rw [← sum_fin2]; exact hdeg.symm
    rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_apply, sum_support_fin2] at hc
    simp only [hdeg', ↓reduceIte] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  have hd_ne : (P.totalDegree : PlanePoly k) ≠ 0 := by
    have hcast : (P.totalDegree : PlanePoly k) = MvPolynomial.C (P.totalDegree : k) :=
      (map_natCast (MvPolynomial.C : k →+* PlanePoly k) P.totalDegree).symm
    rw [hcast]
    intro h0
    have hc := MvPolynomial.C_injective (R := k) (σ := Fin 2) (h0.trans (map_zero MvPolynomial.C).symm)
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP) hc
  have heul := euler_homogeneousComponent P.totalDegree P
  have hp0 : MvPolynomial.pderiv 0 (MvPolynomial.homogeneousComponent P.totalDegree P) =
      MvPolynomial.homogeneousComponent (P.totalDegree - 1) (MvPolynomial.pderiv 0 P) := by
    have h := homogeneousComponent_pderiv 0 P (P.totalDegree - 1)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hP)] at h
    exact h.symm
  have hp1 : MvPolynomial.pderiv 1 (MvPolynomial.homogeneousComponent P.totalDegree P) =
      MvPolynomial.homogeneousComponent (P.totalDegree - 1) (MvPolynomial.pderiv 1 P) := by
    have h := homogeneousComponent_pderiv 1 P (P.totalDegree - 1)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hP)] at h
    exact h.symm
  rw [hp0, hp1, h.1, h.2] at heul
  simp only [map_zero, mul_zero, add_zero] at heul
  exact mul_ne_zero hd_ne htop_ne heul.symm

/-- Homogeneous proportionality: two homogeneous polynomials `P, Q` of degree `d` satisfying
`∂_i P * Q = P * ∂_i Q` (`i = 0, 1`) are `k`-proportional. -/
lemma homogeneous_proportional_of_pderiv_cross {k : Type*} [Field k] [CharZero k]
    {d : ℕ} {P Q : PlanePoly k} (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (hQ0 : Q ≠ 0)
    (h0 : MvPolynomial.pderiv 0 P * Q = P * MvPolynomial.pderiv 0 Q)
    (h1 : MvPolynomial.pderiv 1 P * Q = P * MvPolynomial.pderiv 1 Q) :
    ∃ c : k, P = MvPolynomial.C c * Q := by
  by_cases hP0 : P = 0
  · exact ⟨0, by simp [hP0]⟩
  · obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hQ0
    have hs_deg : s 0 + s 1 = d := by
      have hw := hQ (MvPolynomial.mem_support_iff.mp hs)
      rw [Finsupp.weight_apply] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      rw [← sum_fin2]; exact hw
    have hconst_of_hom : ∀ (R : PlanePoly k), R.IsHomogeneous d →
        ∃ r : k, iterPDeriv (s 0) (s 1) R = MvPolynomial.C r ∧
          (R.coeff s ≠ 0 → r ≠ 0) := by
      intro R hR
      refine ⟨(iterPDeriv (s 0) (s 1) R).coeff 0, ?_, ?_⟩
      · apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_C]
        split_ifs with hm0
        · subst hm0; rfl
        · by_contra hne
          have hsum : (iterPDeriv (s 0) (s 1) R).coeff m =
              ∑ m' ∈ R.support, (iterPDeriv (s 0) (s 1) (MvPolynomial.monomial m' (R.coeff m'))).coeff m := by
            conv_lhs => rw [R.as_sum, iterPDeriv_sum]
            exact map_sum (MvPolynomial.lcoeff (R := k) m) _ _
          rw [hsum] at hne
          obtain ⟨m', hm', hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [iterPDeriv_monomial] at hterm
          split_ifs at hterm with hle
          · rw [MvPolynomial.coeff_monomial] at hterm
            have hm_eq : m = m' - Finsupp.single (0 : Fin 2) (s 0) - Finsupp.single (1 : Fin 2) (s 1) := by
              by_contra h0'; exact hterm (by simp [Ne.symm h0'])
            have hm'_deg : m' 0 + m' 1 = d := by
              have hw := hR (MvPolynomial.mem_support_iff.mp hm')
              rw [Finsupp.weight_apply] at hw
              simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
              rw [← sum_fin2]; exact hw
            have hm0' : m' 0 = s 0 := by omega
            have hm1' : m' 1 = s 1 := by omega
            have hm_0 : m 0 = 0 := by
              have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hm_eq
              rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero, hm0', tsub_self] at this
              exact this
            have hm_1 : m 1 = 0 := by
              have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hm_eq
              rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, hm1', tsub_self] at this
              exact this
            apply hm0; apply Finsupp.ext; intro i
            refine fin2_cases (fun i : Fin 2 => (0 : Fin 2 →₀ ℕ) i = m i) ?_ ?_ i <;>
              simp only [Finsupp.zero_apply, hm_0, hm_1]
          · exact hterm rfl
      · intro hRs
        have hsum0 : (iterPDeriv (s 0) (s 1) R).coeff 0 =
            ∑ m' ∈ R.support, (iterPDeriv (s 0) (s 1) (MvPolynomial.monomial m' (R.coeff m'))).coeff 0 := by
          conv_lhs => rw [R.as_sum, iterPDeriv_sum]
          exact map_sum (MvPolynomial.lcoeff (R := k) 0) _ _
        rw [hsum0, Finset.sum_eq_single s]
        · rw [iterPDeriv_monomial]
          simp only [le_rfl, and_self, ↓reduceIte, MvPolynomial.coeff_monomial]
          have hs0 : s - Finsupp.single (0 : Fin 2) (s 0) - Finsupp.single (1 : Fin 2) (s 1) = 0 := by
            apply Finsupp.ext; intro j
            refine fin2_cases (fun j : Fin 2 => (s - Finsupp.single (0 : Fin 2) (s 0) - Finsupp.single (1 : Fin 2) (s 1)) j = (0 : Fin 2 →₀ ℕ) j) ?_ ?_ j
            · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero, tsub_self, Finsupp.zero_apply]
            · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, tsub_self, Finsupp.zero_apply]
          rw [hs0]; simp only [↓reduceIte]
          have hfac : ((Nat.descFactorial (s 0) (s 0) * Nat.descFactorial (s 1) (s 1) : ℕ) : k) ≠ 0 := by
            rw [Nat.descFactorial_self, Nat.descFactorial_self]
            exact Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          exact mul_ne_zero hRs hfac
        · intro m' hm' hne
          rw [iterPDeriv_monomial]
          split_ifs with hle
          · rw [MvPolynomial.coeff_monomial]
            have hne0 : m' - Finsupp.single (0 : Fin 2) (s 0) - Finsupp.single (1 : Fin 2) (s 1) ≠ 0 := by
              intro h0'
              apply hne; apply Finsupp.ext; intro j
              have hm'_deg : m' 0 + m' 1 = d := by
                have hw := hR (MvPolynomial.mem_support_iff.mp hm')
                rw [Finsupp.weight_apply] at hw
                simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
                rw [← sum_fin2]; exact hw
              have hj0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h0'
              have hj1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h0'
              rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero, Finsupp.zero_apply] at hj0
              rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, Finsupp.zero_apply] at hj1
              refine fin2_cases (fun j : Fin 2 => m' j = s j) ?_ ?_ j
              · have : s 0 ≤ m' 0 := hle.1; omega
              · have : s 1 ≤ m' 1 := hle.2; omega
            simp [hne0]
          · simp
        · intro hnot; exact absurd (MvPolynomial.mem_support_iff.mpr hRs) hnot
    obtain ⟨t, ht_eq, _⟩ := hconst_of_hom P hP
    obtain ⟨r, hr_eq, hr_ne_fn⟩ := hconst_of_hom Q hQ
    have hr_ne : r ≠ 0 := hr_ne_fn (MvPolynomial.mem_support_iff.mp hs)
    have hcross' := iterPDeriv_cross_mul hQ0 h0 h1 (s 0) (s 1)
    rw [ht_eq, hr_eq, mul_comm P (MvPolynomial.C r)] at hcross'
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, map_zero, zero_mul] at hcross'
      exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hr_ne) hP0 hcross'.symm
    refine ⟨t / r, ?_⟩
    have hCr_ne : (MvPolynomial.C r : PlanePoly k) ≠ 0 := MvPolynomial.C_ne_zero.mpr hr_ne
    have hmul : MvPolynomial.C (t / r) * Q * MvPolynomial.C r = P * MvPolynomial.C r := by
      rw [mul_assoc, mul_comm Q (MvPolynomial.C r), ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hr_ne, hcross', mul_comm (MvPolynomial.C r) P]
    exact (mul_right_cancel₀ hCr_ne hmul).symm

private lemma homogeneous_const_of_iterPDeriv {k : Type*} [Field k] [CharZero k]
    {d : ℕ} {Q : PlanePoly k} (hQ : Q.IsHomogeneous d) {s₀ : Fin 2 →₀ ℕ} (hs₀ : s₀ ∈ Q.support)
    (hs₀_deg : s₀ 0 + s₀ 1 = d) :
    ∃ r₀ : k, r₀ ≠ 0 ∧ iterPDeriv (s₀ 0) (s₀ 1) Q = MvPolynomial.C r₀ := by
  have hsum0 : (iterPDeriv (s₀ 0) (s₀ 1) Q).coeff 0 =
      ∑ m' ∈ Q.support, (iterPDeriv (s₀ 0) (s₀ 1) (MvPolynomial.monomial m' (Q.coeff m'))).coeff 0 := by
    conv_lhs => rw [Q.as_sum, iterPDeriv_sum]
    exact map_sum (MvPolynomial.lcoeff (R := k) 0) _ _
  refine ⟨(iterPDeriv (s₀ 0) (s₀ 1) Q).coeff 0, ?_, ?_⟩
  · rw [hsum0, Finset.sum_eq_single s₀]
    · rw [iterPDeriv_monomial]
      simp only [le_rfl, and_self, ↓reduceIte, MvPolynomial.coeff_monomial]
      have hs0 : s₀ - Finsupp.single (0 : Fin 2) (s₀ 0) - Finsupp.single (1 : Fin 2) (s₀ 1) = 0 := by
        apply Finsupp.ext; intro j
        refine fin2_cases (fun j : Fin 2 => (s₀ - Finsupp.single (0 : Fin 2) (s₀ 0) - Finsupp.single (1 : Fin 2) (s₀ 1)) j = (0 : Fin 2 →₀ ℕ) j) ?_ ?_ j
        · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero, tsub_self, Finsupp.zero_apply]
        · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, tsub_self, Finsupp.zero_apply]
      rw [hs0]; simp only [↓reduceIte]
      have hfac : ((Nat.descFactorial (s₀ 0) (s₀ 0) * Nat.descFactorial (s₀ 1) (s₀ 1) : ℕ) : k) ≠ 0 := by
        rw [Nat.descFactorial_self, Nat.descFactorial_self]
        exact Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hs₀) hfac
    · intro m' hm' hne
      rw [iterPDeriv_monomial]
      split_ifs with hle
      · rw [MvPolynomial.coeff_monomial]
        have hne0 : m' - Finsupp.single (0 : Fin 2) (s₀ 0) - Finsupp.single (1 : Fin 2) (s₀ 1) ≠ 0 := by
          intro h0'
          apply hne; apply Finsupp.ext; intro j
          have hm'_deg : m' 0 + m' 1 = d := by
            have hw := hQ (MvPolynomial.mem_support_iff.mp hm')
            rw [Finsupp.weight_apply] at hw
            simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
            rw [← sum_fin2]; exact hw
          have hj0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h0'
          have hj1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h0'
          rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero, Finsupp.zero_apply] at hj0
          rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, Finsupp.zero_apply] at hj1
          refine fin2_cases (fun j : Fin 2 => m' j = s₀ j) ?_ ?_ j
          · have : s₀ 0 ≤ m' 0 := hle.1; omega
          · have : s₀ 1 ≤ m' 1 := hle.2; omega
        simp [hne0]
      · simp
    · intro hnot; exact absurd hs₀ hnot
  · apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C]
    split_ifs with hm0
    · subst hm0; rfl
    · by_contra hne
      have hsum : (iterPDeriv (s₀ 0) (s₀ 1) Q).coeff m =
          ∑ m' ∈ Q.support, (iterPDeriv (s₀ 0) (s₀ 1) (MvPolynomial.monomial m' (Q.coeff m'))).coeff m := by
        conv_lhs => rw [Q.as_sum, iterPDeriv_sum]
        exact map_sum (MvPolynomial.lcoeff (R := k) m) _ _
      rw [hsum] at hne
      obtain ⟨m', hm', hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [iterPDeriv_monomial] at hterm
      split_ifs at hterm with hle
      · rw [MvPolynomial.coeff_monomial] at hterm
        have hm_eq : m = m' - Finsupp.single (0 : Fin 2) (s₀ 0) - Finsupp.single (1 : Fin 2) (s₀ 1) := by
          by_contra h0'; exact hterm (by simp [Ne.symm h0'])
        have hm'_deg : m' 0 + m' 1 = d := by
          have hw := hQ (MvPolynomial.mem_support_iff.mp hm')
          rw [Finsupp.weight_apply] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          rw [← sum_fin2]; exact hw
        have hm0' : m' 0 = s₀ 0 := by omega
        have hm1' : m' 1 = s₀ 1 := by omega
        have hm_0 : m 0 = 0 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hm_eq
          rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero, hm0', tsub_self] at this
          exact this
        have hm_1 : m 1 = 0 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hm_eq
          rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero, hm1', tsub_self] at this
          exact this
        apply hm0; apply Finsupp.ext; intro i
        refine fin2_cases (fun i : Fin 2 => (0 : Fin 2 →₀ ℕ) i = m i) ?_ ?_ i <;>
          simp only [Finsupp.zero_apply, hm_0, hm_1]
      · exact hterm rfl

private lemma poly_eq_C_of_totalDegree_eq_zero {k : Type*} [CommRing k] {P : PlanePoly k}
    (h0 : P.totalDegree = 0) : P = MvPolynomial.C (P.coeff 0) := by
  apply MvPolynomial.ext; intro m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · subst hm; rfl
  · by_contra hne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    have hm_sum : m.sum (fun _ e => e) = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hle)
    have hm01 : m 0 + m 1 = 0 := by rw [← sum_fin2]; exact hm_sum
    apply hm; apply Finsupp.ext; intro i
    refine fin2_cases (fun i : Fin 2 => (0 : Fin 2 →₀ ℕ) i = m i) ?_ ?_ i <;>
      simp only [Finsupp.zero_apply] <;> omega

private lemma pderiv_eq_zero_of_totalDegree_eq_zero {k : Type*} [CommRing k] {P : PlanePoly k}
    (h0 : P.totalDegree = 0) (i : Fin 2) : MvPolynomial.pderiv i P = 0 := by
  rw [poly_eq_C_of_totalDegree_eq_zero h0, MvPolynomial.pderiv_C]

private lemma homogeneousComponent_totalDegree_pderiv_iter {k : Type*} [Field k]
    (i : Fin 2) (n : ℕ) (R : PlanePoly k)
    (hR : MvPolynomial.homogeneousComponent R.totalDegree R = R) :
    MvPolynomial.homogeneousComponent
      ((MvPolynomial.pderiv i)^[n] R).totalDegree ((MvPolynomial.pderiv i)^[n] R) =
      (MvPolynomial.pderiv i)^[n] R := by
  induction n with
  | zero => exact hR
  | succ n ih =>
    set R' := (MvPolynomial.pderiv i)^[n] R
    have hR' : MvPolynomial.homogeneousComponent R'.totalDegree R' = R' := ih
    rw [Function.iterate_succ_apply']
    change MvPolynomial.homogeneousComponent (MvPolynomial.pderiv i R').totalDegree
      (MvPolynomial.pderiv i R') = MvPolynomial.pderiv i R'
    by_cases hdeg0 : R'.totalDegree = 0
    · have hzero : MvPolynomial.pderiv i R' = 0 := by
        rw [← hR', hdeg0]
        ext m
        rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_homogeneousComponent, poly_coeff_zero]
        have hne_deg : Finsupp.degree (m + Finsupp.single i 1) ≠ 0 := by
          intro h0
          set t : Fin 2 →₀ ℕ := m + Finsupp.single i 1
          have hsum : t 0 + t 1 = 0 := by rw [← sum_fin2]; exact h0
          fin_cases i <;> simp [t] at hsum
        simp only [hne_deg, ↓reduceIte, zero_mul]
      rw [hzero]
      apply MvPolynomial.ext; intro m
      rw [MvPolynomial.coeff_homogeneousComponent, poly_coeff_zero]
      by_cases hm : Finsupp.degree m = (0 : PlanePoly k).totalDegree
      · simp only [hm, ↓reduceIte]
      · simp only [hm, ↓reduceIte]
    · have hpos : 1 ≤ R'.totalDegree := Nat.one_le_iff_ne_zero.mpr hdeg0
      have hder_hom : MvPolynomial.homogeneousComponent (R'.totalDegree - 1)
          (MvPolynomial.pderiv i R') = MvPolynomial.pderiv i R' := by
        rw [homogeneousComponent_pderiv i R' (R'.totalDegree - 1), Nat.sub_add_cancel hpos, hR']
      by_cases hz0 : MvPolynomial.pderiv i R' = 0
      · rw [hz0]
        apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_homogeneousComponent, poly_coeff_zero]
        split_ifs <;> rfl
      · have hdeg_le : (MvPolynomial.pderiv i R').totalDegree ≤ R'.totalDegree - 1 := by
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_le fun m hm => ?_
          have hw := (MvPolynomial.homogeneousComponent_isHomogeneous (R'.totalDegree - 1)
            (MvPolynomial.pderiv i R')) (by rw [hder_hom]; exact MvPolynomial.mem_support_iff.mp hm)
          rw [Finsupp.weight_apply] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          exact le_of_eq hw
        have hdeg_ge : R'.totalDegree - 1 ≤ (MvPolynomial.pderiv i R').totalDegree := by
          have hsup_ne : (MvPolynomial.pderiv i R').support.Nonempty :=
            MvPolynomial.support_nonempty.mpr hz0
          obtain ⟨m₀, hm₀, hdeg₀⟩ := Finset.exists_mem_eq_sup (MvPolynomial.pderiv i R').support
            hsup_ne (fun s => s.sum (fun _ e => e))
          have hdeg_eq : Finsupp.degree m₀ = (MvPolynomial.pderiv i R').totalDegree := hdeg₀.symm
          have hw := (MvPolynomial.homogeneousComponent_isHomogeneous (R'.totalDegree - 1)
            (MvPolynomial.pderiv i R')) (by
              rw [hder_hom]
              exact MvPolynomial.mem_support_iff.mp hm₀)
          rw [Finsupp.weight_apply] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          have hm_sum : m₀.sum (fun _ e => e) = R'.totalDegree - 1 := hw
          have hd : Finsupp.degree m₀ = m₀.sum (fun _ e => e) := rfl
          omega
        have hdeg_eq : (MvPolynomial.pderiv i R').totalDegree = R'.totalDegree - 1 :=
          le_antisymm hdeg_le hdeg_ge
        rw [hdeg_eq, hder_hom]

private lemma homogeneousComponent_totalDegree_iterPDeriv {k : Type*} [Field k]
    (a b : ℕ) (P : PlanePoly k)
    (hP : MvPolynomial.homogeneousComponent P.totalDegree P = P) :
    MvPolynomial.homogeneousComponent
      (iterPDeriv a b P).totalDegree (iterPDeriv a b P) = iterPDeriv a b P := by
  dsimp only [iterPDeriv]
  exact homogeneousComponent_totalDegree_pderiv_iter 0 a ((MvPolynomial.pderiv 1)^[b] P)
    (homogeneousComponent_totalDegree_pderiv_iter 1 b P hP)

private lemma pderiv_cross_no_lt_deg {k : Type*} [Field k] [CharZero k]
    {a b : PlanePoly k} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha0 : MvPolynomial.pderiv 0 a * b = a * MvPolynomial.pderiv 0 b)
    (ha1 : MvPolynomial.pderiv 1 a * b = a * MvPolynomial.pderiv 1 b) :
    ¬ a.totalDegree < b.totalDegree := by
  intro hlt
  set r := a.totalDegree
  set s := b.totalDegree
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
    have haC := poly_eq_C_of_totalDegree_eq_zero hr0
    have hda0 : MvPolynomial.pderiv 0 a = 0 := pderiv_eq_zero_of_totalDegree_eq_zero hr0 0
    have hda1 : MvPolynomial.pderiv 1 a = 0 := pderiv_eq_zero_of_totalDegree_eq_zero hr0 1
    rw [hda0, zero_mul] at ha0
    rw [hda1, zero_mul] at ha1
    have hdb0 : MvPolynomial.pderiv 0 b = 0 := (mul_eq_zero.mp ha0.symm).resolve_left ha
    have hdb1 : MvPolynomial.pderiv 1 b = 0 := (mul_eq_zero.mp ha1.symm).resolve_left ha
    have hbs0 : b.totalDegree = 0 := by
      by_contra hpos
      rcases exists_pderiv_ne_zero_of_pos_totalDegree (Nat.pos_of_ne_zero hpos) with h | h
      · exact h hdb0
      · exact h hdb1
    omega
  have hs_pos : 0 < s := by omega
  set P := MvPolynomial.homogeneousComponent r a
  set Q := MvPolynomial.homogeneousComponent s b
  have hP_ne : P ≠ 0 := by
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup a.support (MvPolynomial.support_nonempty.mpr ha) (fun m => m.sum (fun _ e => e))
    intro h0
    have hc : P.coeff m = 0 := by rw [h0]; exact poly_coeff_zero m
    have hdeg' : m 0 + m 1 = r := by rw [← sum_fin2]; change _ = MvPolynomial.totalDegree a; exact hdeg.symm
    rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_apply] at hc
    rw [show (∑ i ∈ m.support, m i) = m 0 + m 1 from sum_fin2 m, hdeg'] at hc
    simp only [↓reduceIte] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup b.support (MvPolynomial.support_nonempty.mpr hb) (fun m => m.sum (fun _ e => e))
    intro h0
    have hc : Q.coeff m = 0 := by rw [h0]; exact poly_coeff_zero m
    have hdeg' : m 0 + m 1 = s := by rw [← sum_fin2]; change _ = MvPolynomial.totalDegree b; exact hdeg.symm
    rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_apply] at hc
    rw [show (∑ i ∈ m.support, m i) = m 0 + m 1 from sum_fin2 m, hdeg'] at hc
    simp only [↓reduceIte] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  have htop_QP : ∀ i : Fin 2, MvPolynomial.pderiv i Q * P = Q * MvPolynomial.pderiv i P := by
    intro i
    have hcross : MvPolynomial.pderiv i b * a = b * MvPolynomial.pderiv i a := by
      fin_cases i <;> dsimp
      · rw [mul_comm (MvPolynomial.pderiv 0 b), mul_comm b]; exact ha0.symm
      · rw [mul_comm (MvPolynomial.pderiv 1 b), mul_comm b]; exact ha1.symm
    have hcomp := congr_arg (MvPolynomial.homogeneousComponent (r - 1 + s)) hcross
    have hL : MvPolynomial.homogeneousComponent (r - 1 + s) (MvPolynomial.pderiv i b * a) =
        MvPolynomial.homogeneousComponent (s - 1) (MvPolynomial.pderiv i b) *
        MvPolynomial.homogeneousComponent r a :=
      homogeneousComponent_mul_of_top
        (f := MvPolynomial.pderiv i b) (g := a) (a := s - 1) (b := r) (n := r - 1 + s)
        (fun t ht => by
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          have hdp := pderiv_totalDegree_le i b
          omega)
        (fun t ht => by
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne); omega)
        (by omega)
    have hR : MvPolynomial.homogeneousComponent (r - 1 + s) (b * MvPolynomial.pderiv i a) =
        MvPolynomial.homogeneousComponent s b *
        MvPolynomial.homogeneousComponent (r - 1) (MvPolynomial.pderiv i a) :=
      homogeneousComponent_mul_of_top
        (f := b) (g := MvPolynomial.pderiv i a) (a := s) (b := r - 1) (n := r - 1 + s)
        (fun t ht => by
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne); omega)
        (fun t ht => by
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          have hdp := pderiv_totalDegree_le i a
          omega)
        (by omega)
    rw [hL, hR] at hcomp
    have h1' : MvPolynomial.homogeneousComponent (s - 1) (MvPolynomial.pderiv i b) = MvPolynomial.pderiv i Q := by
      rw [homogeneousComponent_pderiv i b (s - 1), Nat.sub_add_cancel hs_pos]
    have h2' : MvPolynomial.homogeneousComponent (r - 1) (MvPolynomial.pderiv i a) = MvPolynomial.pderiv i P := by
      rw [homogeneousComponent_pderiv i a (r - 1), Nat.sub_add_cancel hr_pos]
    rw [h1', h2'] at hcomp
    exact hcomp
  obtain ⟨s₀, hs₀⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
  have hs₀_deg : s₀ 0 + s₀ 1 = s := by
    have hw := (MvPolynomial.homogeneousComponent_isHomogeneous s b) (MvPolynomial.mem_support_iff.mp hs₀)
    rw [Finsupp.weight_apply] at hw
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
    rw [← sum_fin2]; exact hw
  obtain ⟨r₀, hr₀_ne, hr₀_eq⟩ := homogeneous_const_of_iterPDeriv
    (MvPolynomial.homogeneousComponent_isHomogeneous s b) hs₀ hs₀_deg
  set iP := iterPDeriv (s₀ 0) (s₀ 1) P
  have hcross' : MvPolynomial.C r₀ * P = Q * iP := by
    have h0 := iterPDeriv_cross_mul (p := Q) (q := P) hP_ne (htop_QP 0) (htop_QP 1) (s₀ 0) (s₀ 1)
    rw [show iterPDeriv (s₀ 0) (s₀ 1) Q = MvPolynomial.C r₀ from hr₀_eq] at h0
    exact h0
  have hCr₀_ne : (MvPolynomial.C r₀ : PlanePoly k) ≠ 0 := MvPolynomial.C_ne_zero.mpr hr₀_ne
  by_cases hP0' : iP = 0
  · rw [hP0', mul_zero] at hcross'
    exact mul_ne_zero hCr₀_ne hP_ne hcross'
  · have hP_eq : P = MvPolynomial.C r₀⁻¹ * (Q * iP) := by
      rw [← hcross', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr₀_ne, map_one, one_mul]
    have hmul_deg : (Q * iP).totalDegree ≤ Q.totalDegree + iP.totalDegree :=
      MvPolynomial.totalDegree_mul Q iP
    have hC_mul_deg : (MvPolynomial.C r₀⁻¹ * (Q * iP)).totalDegree = (Q * iP).totalDegree := by
      have hCr0 : (MvPolynomial.C r₀⁻¹ : PlanePoly k) ≠ 0 := MvPolynomial.C_ne_zero.mpr (inv_ne_zero hr₀_ne)
      have hmul0 : MvPolynomial.C r₀⁻¹ * (Q * iP) ≠ 0 := mul_ne_zero hCr0 (mul_ne_zero hQ_ne hP0')
      apply le_antisymm
      · have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C r₀⁻¹) (Q * iP)
        rw [MvPolynomial.totalDegree_C, zero_add] at h1; exact h1
      · rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have hne : (Q * iP).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        have hne' : (MvPolynomial.C r₀⁻¹ * (Q * iP)).coeff m ≠ 0 := by
          rw [MvPolynomial.coeff_C_mul]; exact mul_ne_zero (inv_ne_zero hr₀_ne) hne
        exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne')
    have hQ_le_mul : (Q * iP).totalDegree ≤ P.totalDegree := by
      have hP_eq' : P.totalDegree = (MvPolynomial.C r₀⁻¹ * (Q * iP)).totalDegree :=
        congr_arg MvPolynomial.totalDegree hP_eq
      rw [hP_eq', hC_mul_deg]
    have hQ_deg : Q.totalDegree = s := by
      apply le_antisymm
      · rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have hw := (MvPolynomial.homogeneousComponent_isHomogeneous s b) (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply] at hw
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
        exact le_of_eq hw
      · calc s = s₀ 0 + s₀ 1 := hs₀_deg.symm
          _ ≤ Q.totalDegree := by rw [← sum_fin2]; exact MvPolynomial.le_totalDegree hs₀
    have hP_le_r : P.totalDegree ≤ r := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      have hw := (MvPolynomial.homogeneousComponent_isHomogeneous r a) (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      exact le_of_eq hw
    have hmul_ge : Q.totalDegree + iP.totalDegree ≤ (Q * iP).totalDegree := by
      by_contra hlt'
      push Not at hlt'
      have htop0 : MvPolynomial.homogeneousComponent (Q.totalDegree + iP.totalDegree) (Q * iP) = 0 := by
        apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hm
        · change (Q * iP).coeff m = 0
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          have hm' : m.sum (fun _ e => e) = Q.totalDegree + iP.totalDegree := hm
          omega
        · rfl
      have hmul_top : MvPolynomial.homogeneousComponent (Q.totalDegree + iP.totalDegree) (Q * iP) =
          MvPolynomial.homogeneousComponent Q.totalDegree Q *
          MvPolynomial.homogeneousComponent iP.totalDegree iP :=
        homogeneousComponent_mul_of_top
          (f := Q) (g := iP) (a := Q.totalDegree) (b := iP.totalDegree) (n := Q.totalDegree + iP.totalDegree)
          (fun t ht => by
            by_contra hne
            have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            omega)
          (fun t ht => by
            by_contra hne
            have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            omega)
          rfl
      rw [htop0] at hmul_top
      have hQ_hom : Q.IsHomogeneous s := MvPolynomial.homogeneousComponent_isHomogeneous s b
      have hP_hom : P.IsHomogeneous r := MvPolynomial.homogeneousComponent_isHomogeneous r a
      have hQ_top_eq : MvPolynomial.homogeneousComponent Q.totalDegree Q = Q := by
        apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_homogeneousComponent]
        by_cases hm : Finsupp.degree m = Q.totalDegree
        · simp only [hm, ↓reduceIte]
        · simp only [hm, ↓reduceIte]
          symm
          by_contra hne
          have hw := hQ_hom hne
          rw [Finsupp.weight_apply] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          have hm' : Finsupp.degree m = s := hw
          exact hm (hm'.trans hQ_deg.symm)
      have hP_top_eq : MvPolynomial.homogeneousComponent P.totalDegree P = P := by
        by_cases hPr : P.totalDegree = r
        · rw [hPr]
          apply MvPolynomial.ext; intro m
          rw [MvPolynomial.coeff_homogeneousComponent]
          by_cases hm : Finsupp.degree m = r
          · simp only [hm, ↓reduceIte]
          · simp only [hm, ↓reduceIte]; symm; by_contra hne
            have hw := hP_hom hne
            rw [Finsupp.weight_apply] at hw
            simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
            exact hm hw
        · have hPlt : P.totalDegree < r := lt_of_le_of_ne hP_le_r hPr
          have h0 : MvPolynomial.homogeneousComponent P.totalDegree P = 0 := by
            apply MvPolynomial.ext; intro m
            rw [MvPolynomial.coeff_homogeneousComponent, poly_coeff_zero]
            split_ifs with hm
            · by_contra hne
              have hw := hP_hom hne
              rw [Finsupp.weight_apply] at hw
              simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
              have hm' : m.sum (fun _ e => e) = r := hw
              have hd : Finsupp.degree m = m.sum (fun _ e => e) := rfl
              omega
            · rfl
          have hP0 : P = 0 := by
            by_contra hPne
            obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hPne
            have hw := hP_hom (MvPolynomial.mem_support_iff.mp hm₀)
            rw [Finsupp.weight_apply] at hw
            simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
            have hm_deg : Finsupp.degree m₀ = r := hw
            have hle : r ≤ P.totalDegree := by
              have hd : Finsupp.degree m₀ = m₀.sum (fun _ e => e) := rfl
              rw [← hm_deg, hd]
              exact MvPolynomial.le_totalDegree hm₀
            omega
          rw [hP0]
          apply MvPolynomial.ext; intro m
          rw [MvPolynomial.coeff_homogeneousComponent, poly_coeff_zero]
          split_ifs <;> rfl
      have hiP_top_eq : MvPolynomial.homogeneousComponent iP.totalDegree iP = iP :=
        homogeneousComponent_totalDegree_iterPDeriv (s₀ 0) (s₀ 1) P hP_top_eq
      rw [hQ_top_eq, hiP_top_eq] at hmul_top
      exact mul_ne_zero hQ_ne hP0' hmul_top.symm
    have hs_le_r : s ≤ r :=
      le_trans (le_of_eq hQ_deg.symm) (le_trans (Nat.le_add_right _ _) (le_trans hmul_ge (le_trans hQ_le_mul hP_le_r)))
    exact Nat.not_lt.mpr hs_le_r hlt

private lemma pderiv_eq_zero_ofFrac_proportional {k : Type*} [Field k] [CharZero k] :
    ∀ (N : ℕ) (p q : PlanePoly k),
      p.totalDegree + q.totalDegree ≤ N → q ≠ 0 →
      pderivFunc 0 (ofFrac p q) = 0 → pderivFunc 1 (ofFrac p q) = 0 →
      ∃ c : k, p = MvPolynomial.C c * q := by
  intro N
  induction N with
  | zero =>
    intro p q hsum hq _ _
    have hp0 : p.totalDegree = 0 := by omega
    have hq0 : q.totalDegree = 0 := by omega
    set a0 := p.coeff 0
    set b0 := q.coeff 0
    have hpC : p = MvPolynomial.C a0 := poly_eq_C_of_totalDegree_eq_zero hp0
    have hqC : q = MvPolynomial.C b0 := poly_eq_C_of_totalDegree_eq_zero hq0
    have hqc_ne : b0 ≠ 0 := by
      intro hc0; apply hq; rw [hqC, hc0, map_zero]
    refine ⟨a0 / b0, ?_⟩
    rw [hpC, hqC, ← map_mul, div_mul_cancel₀ _ hqc_ne]
  | succ N ih =>
    intro p q hsum hq h0 h1
    have hp0 : MvPolynomial.pderiv 0 p * q = p * MvPolynomial.pderiv 0 q := by
      rw [pderivFunc_ofFrac 0 hq] at h0
      simp only [ofFrac, div_eq_zero_iff] at h0
      rcases h0 with hnum | hden
      · exact sub_eq_zero.mp (toFunc_injective (hnum.trans toFunc_zero.symm))
      · exact absurd hden (toFunc_ne_zero_iff.mpr (pow_ne_zero 2 hq))
    have hp1 : MvPolynomial.pderiv 1 p * q = p * MvPolynomial.pderiv 1 q := by
      rw [pderivFunc_ofFrac 1 hq] at h1
      simp only [ofFrac, div_eq_zero_iff] at h1
      rcases h1 with hnum | hden
      · exact sub_eq_zero.mp (toFunc_injective (hnum.trans toFunc_zero.symm))
      · exact absurd hden (toFunc_ne_zero_iff.mpr (pow_ne_zero 2 hq))
    have hinv_deriv : ∀ (a b : PlanePoly k), a ≠ 0 → b ≠ 0 →
        pderivFunc 0 (ofFrac a b) = 0 → pderivFunc 1 (ofFrac a b) = 0 →
        pderivFunc 0 (ofFrac b a) = 0 ∧ pderivFunc 1 (ofFrac b a) = 0 := by
      intro a b ha hb ha0 ha1
      have hmul : ofFrac a b * ofFrac b a = 1 := by
        simp only [ofFrac]; rw [div_mul_div_comm, mul_comm (toFunc b) (toFunc a), div_self]
        exact mul_ne_zero (toFunc_ne_zero_iff.mpr ha) (toFunc_ne_zero_iff.mpr hb)
      have hv : ofFrac a b ≠ 0 := by
        intro h0'; simp only [ofFrac, div_eq_zero_iff] at h0'
        rcases h0' with ha0' | hb0'
        · exact ha (toFunc_injective (ha0'.trans toFunc_zero.symm))
        · exact hb (toFunc_injective (hb0'.trans toFunc_zero.symm))
      constructor
      · have h := congr_arg (pderivFunc 0) hmul
        rw [pderivFunc_mul, ha0, pderivFunc_one, zero_mul, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hv
      · have h := congr_arg (pderivFunc 1) hmul
        rw [pderivFunc_mul, ha1, pderivFunc_one, zero_mul, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hv
    have hno_lt : ∀ (a b : PlanePoly k), a ≠ 0 → b ≠ 0 →
        MvPolynomial.pderiv 0 a * b = a * MvPolynomial.pderiv 0 b →
        MvPolynomial.pderiv 1 a * b = a * MvPolynomial.pderiv 1 b →
        ¬ a.totalDegree < b.totalDegree :=
      fun a b ha hb ha0 ha1 => pderiv_cross_no_lt_deg ha hb ha0 ha1
    by_cases hp_zero : p = 0
    · exact ⟨0, by simp [hp_zero]⟩
    · have heq : p.totalDegree = q.totalDegree := by
        rcases lt_trichotomy p.totalDegree q.totalDegree with hlt | heq | hgt
        · exact absurd hlt (hno_lt p q hp_zero hq hp0 hp1)
        · exact heq
        · exact absurd hgt (hno_lt q p hq hp_zero
            (by rw [mul_comm (MvPolynomial.pderiv 0 q), mul_comm q]; exact hp0.symm)
            (by rw [mul_comm (MvPolynomial.pderiv 1 q), mul_comm q]; exact hp1.symm))
      by_cases hd0 : q.totalDegree = 0
      · have hp_d0 : p.totalDegree = 0 := by omega
        set a0 := p.coeff 0
        set b0 := q.coeff 0
        have hq_hom : q = MvPolynomial.C b0 := by
          apply MvPolynomial.ext; intro m; rw [MvPolynomial.coeff_C]; split_ifs with hm
          · subst hm; rfl
          · by_contra hne
            have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            have h0'' : m.sum (fun _ e => e) = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hle)
            have hm01 : m 0 + m 1 = 0 := by rw [← sum_fin2]; exact h0''
            apply hm; apply Finsupp.ext; intro i
            refine fin2_cases (fun i : Fin 2 => (0 : Fin 2 →₀ ℕ) i = m i) ?_ ?_ i <;>
              simp only [Finsupp.zero_apply] <;> omega
        have hp_hom : p = MvPolynomial.C a0 := by
          apply MvPolynomial.ext; intro m; rw [MvPolynomial.coeff_C]; split_ifs with hm
          · subst hm; rfl
          · by_contra hne
            have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            have h0'' : m.sum (fun _ e => e) = 0 := Nat.eq_zero_of_le_zero (hp_d0 ▸ hle)
            have hm01 : m 0 + m 1 = 0 := by rw [← sum_fin2]; exact h0''
            apply hm; apply Finsupp.ext; intro i
            refine fin2_cases (fun i : Fin 2 => (0 : Fin 2 →₀ ℕ) i = m i) ?_ ?_ i <;>
              simp only [Finsupp.zero_apply] <;> omega
        have hq0_ne : b0 ≠ 0 := by intro hc0; apply hq; rw [hq_hom, hc0, map_zero]
        refine ⟨a0 / b0, ?_⟩
        symm
        calc MvPolynomial.C (a0 / b0) * q
            = MvPolynomial.C (a0 / b0) * MvPolynomial.C b0 := by rw [hq_hom]
          _ = MvPolynomial.C (a0 / b0 * b0) := (map_mul MvPolynomial.C _ _).symm
          _ = MvPolynomial.C a0 := by rw [div_mul_cancel₀ _ hq0_ne]
          _ = p := hp_hom.symm
      · set d := q.totalDegree
        set P := MvPolynomial.homogeneousComponent d p
        set Q := MvPolynomial.homogeneousComponent d q
        have hQ_ne : Q ≠ 0 := by
          obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup q.support (MvPolynomial.support_nonempty.mpr hq) (fun m => m.sum (fun _ e => e))
          intro h0'
          have hc : Q.coeff m = 0 := by rw [h0']; exact poly_coeff_zero m
          have hdeg' : m 0 + m 1 = d := by rw [← sum_fin2]; exact hdeg.symm
          rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_apply] at hc
          rw [show (∑ i ∈ m.support, m i) = m 0 + m 1 from sum_fin2 m, hdeg'] at hc
          simp only [↓reduceIte] at hc
          exact MvPolynomial.mem_support_iff.mp hm hc
        have hPQ : ∀ i : Fin 2, MvPolynomial.pderiv i P * Q = P * MvPolynomial.pderiv i Q := by
          intro i
          have hcross : MvPolynomial.pderiv i p * q = p * MvPolynomial.pderiv i q := by
            fin_cases i <;> assumption
          have hcomp := congr_arg (MvPolynomial.homogeneousComponent (d - 1 + d)) hcross
          have hL := homogeneousComponent_mul_of_top
            (f := MvPolynomial.pderiv i p) (g := q) (a := d - 1) (b := d) (n := d - 1 + d)
            (fun t ht => by
              by_contra hne
              have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
              have hdp := pderiv_totalDegree_le i p
              omega)
            (fun t ht => by
              by_contra hne
              have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne); omega)
            rfl
          have hR := homogeneousComponent_mul_of_top
            (f := p) (g := MvPolynomial.pderiv i q) (a := d) (b := d - 1) (n := d - 1 + d)
            (fun t ht => by
              by_contra hne
              have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne); omega)
            (fun t ht => by
              by_contra hne
              have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
              have hdp := pderiv_totalDegree_le i q
              omega)
            (by omega)
          rw [hL, hR] at hcomp
          have h1' : MvPolynomial.homogeneousComponent (d - 1) (MvPolynomial.pderiv i p) = MvPolynomial.pderiv i P := by
            rw [homogeneousComponent_pderiv i p (d - 1), Nat.sub_add_cancel (by omega)]
          have h2' : MvPolynomial.homogeneousComponent (d - 1) (MvPolynomial.pderiv i q) = MvPolynomial.pderiv i Q := by
            rw [homogeneousComponent_pderiv i q (d - 1), Nat.sub_add_cancel (by omega)]
          rw [h1', h2'] at hcomp
          exact hcomp
        obtain ⟨c, hc⟩ := homogeneous_proportional_of_pderiv_cross
          (MvPolynomial.homogeneousComponent_isHomogeneous d p)
          (MvPolynomial.homogeneousComponent_isHomogeneous d q) hQ_ne (hPQ 0) (hPQ 1)
        let p' := p - MvPolynomial.C c * q
        have hp'_le : p'.totalDegree ≤ d := by
          apply le_trans (MvPolynomial.totalDegree_sub _ _)
          apply max_le (by omega)
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_C]; omega)
        have hp'_lt : p'.totalDegree < d := by
          by_contra hge
          have heq' : p'.totalDegree = d := le_antisymm hp'_le (Nat.le_of_not_lt hge)
          have hhom0 : MvPolynomial.homogeneousComponent d p' = 0 := by
            simp only [p', map_sub, MvPolynomial.homogeneousComponent_C_mul]
            exact sub_eq_zero.mpr hc
          have hp'_ne : p' ≠ 0 := by intro h0'; rw [h0', MvPolynomial.totalDegree_zero] at heq'; omega
          obtain ⟨m₀, hm₀, hdeg₀⟩ := Finset.exists_mem_eq_sup p'.support (MvPolynomial.support_nonempty.mpr hp'_ne) (fun m => m.sum (fun _ e => e))
          have hc₀ : (MvPolynomial.homogeneousComponent d p').coeff m₀ = 0 := by rw [hhom0]; exact poly_coeff_zero m₀
          have hdeg₀' : m₀ 0 + m₀ 1 = d := by rw [← sum_fin2, ← heq', MvPolynomial.totalDegree]; exact hdeg₀.symm
          rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_apply] at hc₀
          rw [show (∑ i ∈ m₀.support, m₀ i) = m₀ 0 + m₀ 1 from sum_fin2 m₀] at hc₀
          simp only [hdeg₀', ↓reduceIte] at hc₀
          exact MvPolynomial.mem_support_iff.mp hm₀ hc₀
        by_cases hp'_zero : p' = 0
        · exact ⟨c, sub_eq_zero.mp hp'_zero⟩
        · have hsum' : q.totalDegree + p'.totalDegree ≤ N := by omega
          have hp'_eq : ofFrac p' q = ofFrac p q - toFunc (MvPolynomial.C c) := by
            rw [ofFrac, ofFrac, toFunc_sub, toFunc_mul, toFunc_C, sub_div,
              mul_div_cancel_right₀ _ (toFunc_ne_zero_iff.mpr hq)]
          have hp'_frac0 : pderivFunc 0 (ofFrac p' q) = 0 := by
            rw [hp'_eq, pderivFunc_sub, h0, pderivFunc_toFunc, MvPolynomial.pderiv_C, toFunc_zero, sub_self]
          have hp'_frac1 : pderivFunc 1 (ofFrac p' q) = 0 := by
            rw [hp'_eq, pderivFunc_sub, h1, pderivFunc_toFunc, MvPolynomial.pderiv_C, toFunc_zero, sub_self]
          obtain ⟨hd0', hd1'⟩ := hinv_deriv p' q hp'_zero hq hp'_frac0 hp'_frac1
          obtain ⟨a, ha⟩ := ih p' q (by omega) hq hp'_frac0 hp'_frac1
          have ha0 : a ≠ 0 := by intro h0'; rw [h0', map_zero, zero_mul] at ha; exact hp'_zero ha
          refine ⟨c + a, ?_⟩
          have hp_eq : p = p' + MvPolynomial.C c * q := by simp only [p']; ring
          rw [map_add, hp_eq, ha]; ring

theorem pderivFunc_eq_zero_implies_const {k : Type*} [Field k] [CharZero k] {u : PlaneFunc k}
    (h0 : pderivFunc 0 u = 0) (h1 : pderivFunc 1 u = 0) :
    ∃ c : k, u = toFunc (MvPolynomial.C c) := by
  obtain ⟨p, q, hq, rfl⟩ := eq_ofFrac_of_toFunc_eq u
  obtain ⟨c, hc⟩ := pderiv_eq_zero_ofFrac_proportional (p.totalDegree + q.totalDegree) p q (le_refl _) hq h0 h1
  refine ⟨c, ?_⟩
  rw [hc]
  have htq : toFunc q ≠ 0 := toFunc_ne_zero_iff.mpr hq
  rw [ofFrac, toFunc_mul, mul_div_cancel_right₀ _ htq]

/-- Any `k`-derivation of `PlaneFunc k` vanishing on a subfield `L` over which `PlaneFunc k`
is algebraic (in characteristic zero) vanishes identically on `PlaneFunc k`. -/
private lemma derivation_eq_zero_of_vanish_on_subfield {k : Type*} [Field k] [CharZero k]
    (L : IntermediateField k (PlaneFunc k)) [Algebra.IsAlgebraic L (PlaneFunc k)]
    (D : Derivation k (PlaneFunc k) (PlaneFunc k)) (hDL : ∀ u ∈ L, D u = 0) :
    ∀ u : PlaneFunc k, D u = 0 := by
  have hsep_m : ∀ α : PlaneFunc k, IsCoprime (minpoly L α) (minpoly L α).derivative :=
    fun α => Algebra.IsSeparable.isSeparable L α
  have hD_div : ∀ a b : PlaneFunc k, D a = 0 → D b = 0 → D (a / b) = 0 := by
    intro a b ha hb
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hinv : D b⁻¹ = 0 := by
        have h1 : D (b * b⁻¹) = 0 := by rw [mul_inv_cancel₀ hb0, D.map_one_eq_zero]
        rw [D.leibniz, hb] at h1
        simp only [smul_eq_mul, mul_zero, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hb0
      rw [div_eq_mul_inv, D.leibniz, ha, hinv]
      simp only [smul_eq_mul, mul_zero, add_zero]
  intro α
  have hD_aeval : ∀ P : Polynomial L, D (P.aeval α) = (P.derivative.aeval α) * D α := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, hp, hq, add_mul]
    | monomial n a =>
      have hDa : D (algebraMap L (PlaneFunc k) a) = 0 := hDL a a.2
      have hpow : ∀ m : ℕ, D (α ^ m) = (m : PlaneFunc k) * α ^ (m - 1) * D α := by
        intro m
        induction m with
        | zero => simp [D.map_one_eq_zero]
        | succ m ih =>
          rw [pow_succ, D.leibniz, ih]
          simp only [smul_eq_mul]
          cases m with
          | zero => simp
          | succ m' => simp only [Nat.add_sub_cancel, Nat.cast_succ]; ring
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        D.leibniz, hDa, smul_zero, add_zero, hpow n, map_mul, map_natCast]
      ring
  have hm_aeval : (minpoly L α).aeval α = 0 := minpoly.aeval L α
  have hDm := hD_aeval (minpoly L α)
  rw [hm_aeval, map_zero] at hDm
  have hDα : D α = 0 := by
    have hd_ne : (minpoly L α).derivative.aeval α ≠ 0 := by
      have hcop : IsCoprime (minpoly L α) (minpoly L α).derivative := hsep_m α
      obtain ⟨u, v, huv⟩ := hcop
      have hev := congr_arg (Polynomial.aeval α) huv
      rw [map_add, map_mul, map_mul, minpoly.aeval, mul_zero, zero_add, map_one] at hev
      intro h0
      rw [h0, mul_zero] at hev
      exact zero_ne_one hev
    exact (mul_eq_zero.mp hDm.symm).resolve_left hd_ne
  have hu : α ∈ IntermediateField.adjoin L ({α} : Set (PlaneFunc k)) :=
    IntermediateField.subset_adjoin L ({α} : Set (PlaneFunc k)) (Set.mem_singleton α)
  have hmem : ∀ x ∈ IntermediateField.adjoin L ({α} : Set (PlaneFunc k)),
      ∃ P Q : Polynomial L, Q.aeval α ≠ 0 ∧ x = P.aeval α / Q.aeval α := by
    intro x hx
    refine IntermediateField.adjoin_induction L (s := ({α} : Set (PlaneFunc k)))
      (p := fun y _ => ∃ P Q : Polynomial L, Q.aeval α ≠ 0 ∧ y = P.aeval α / Q.aeval α)
      ?_ ?_ ?_ ?_ ?_ hx
    · rintro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact ⟨Polynomial.X, 1, by simp, by simp⟩
    · intro r
      exact ⟨Polynomial.C r, 1, by simp, by simp⟩
    · rintro x y _ _ ⟨Px, Qx, hQx, rfl⟩ ⟨Py, Qy, hQy, rfl⟩
      refine ⟨Px * Qy + Py * Qx, Qx * Qy, by rw [map_mul]; exact mul_ne_zero hQx hQy, ?_⟩
      simp only [map_add, map_mul]
      rw [div_add_div _ _ hQx hQy]; ring
    · rintro x _ ⟨Px, Qx, hQx, rfl⟩
      by_cases hPx : Px.aeval α = 0
      · exact ⟨0, 1, by simp, by simp [hPx]⟩
      · exact ⟨Qx, Px, hPx, inv_div _ _⟩
    · rintro x y _ _ ⟨Px, Qx, hQx, rfl⟩ ⟨Py, Qy, hQy, rfl⟩
      refine ⟨Px * Py, Qx * Qy, by rw [map_mul]; exact mul_ne_zero hQx hQy, ?_⟩
      simp only [map_mul]
      rw [div_mul_div_comm]
  obtain ⟨P, Q, _, hPQ⟩ := hmem α hu
  have hDP : D (P.aeval α) = 0 := by rw [hD_aeval P, hDα, mul_zero]
  have hDQ : D (Q.aeval α) = 0 := by rw [hD_aeval Q, hDα, mul_zero]
  rw [hPQ]
  exact hD_div _ _ hDP hDQ

open AlgebraicIndependent in
open AlgebraicIndependent in
private lemma planeFunc_eq_div {k : Type*} [Field k] (v : PlaneFunc k) :
    ∃ P Q : PlanePoly k, Q ≠ 0 ∧ v = toFunc P / toFunc Q := by
  obtain ⟨⟨P, Q⟩, hPQ⟩ := IsLocalization.surj (nonZeroDivisors (PlanePoly k)) v
  exact ⟨P, Q, mem_nonZeroDivisors_iff_ne_zero.mp Q.2, by
    rw [eq_div_iff (toFunc_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp Q.2))]; exact hPQ⟩

lemma planeFunc_isAlgebraic_of_algIndep {k : Type*} [Field k]
    (f : PlaneRatMap k) (hind : AlgebraicIndependent k (ratTuple f)) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (ratTuple f))) (PlaneFunc k) := by
  let fX : Fin 2 → PlaneFunc k := fun i => toFunc (MvPolynomial.X i : PlanePoly k)
  have hinj_X : Function.Injective fX := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have heq : ofFrac (MvPolynomial.X (0 : Fin 2) : PlanePoly k) 1 =
          ofFrac (MvPolynomial.X (1 : Fin 2) : PlanePoly k) 1 := by
        rw [ofFrac_div_one, ofFrac_div_one]; exact hij
      have hpoly := (ofFrac_eq_iff one_ne_zero one_ne_zero).mp heq
      have hc := congr_arg (fun P : PlanePoly k => P.coeff (Finsupp.single (0 : Fin 2) 1)) hpoly
      simp [MvPolynomial.coeff_X] at hc
      exact absurd (congr_arg (fun g : Fin 2 →₀ ℕ => g 0) hc) (by simp)
    · exfalso
      have heq : ofFrac (MvPolynomial.X (1 : Fin 2) : PlanePoly k) 1 =
          ofFrac (MvPolynomial.X (0 : Fin 2) : PlanePoly k) 1 := by
        rw [ofFrac_div_one, ofFrac_div_one]; exact hij
      have hpoly := (ofFrac_eq_iff one_ne_zero one_ne_zero).mp heq
      have hc := congr_arg (fun P : PlanePoly k => P.coeff (Finsupp.single (0 : Fin 2) 1)) hpoly
      simp [MvPolynomial.coeff_X] at hc
      exact absurd (congr_arg (fun g : Fin 2 →₀ ℕ => g 0) hc) (by simp)
    · rfl
  have hind_X : AlgebraicIndependent k fX := by
    rw [algebraicIndependent_iff_injective_aeval]
    intro P₁ P₂ hP
    have hto : ∀ P : PlanePoly k, (MvPolynomial.aeval fX) P = toFunc P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp [toFunc_C]
      | add p q hp hq => simp [toFunc_add, hp, hq]
      | mul_X p i hp => simp [toFunc_mul, hp, fX, MvPolynomial.aeval_X]
    rw [hto, hto] at hP
    exact toFunc_injective hP
  have hind_range : AlgebraicIndepOn k id (Set.range fX) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff_injective_aeval]
    intro P₁ P₂ hP
    let e : Fin 2 ≃ Set.range fX := Equiv.ofInjective fX hinj_X
    have hrename : ∀ Q : MvPolynomial (Set.range fX) k,
        MvPolynomial.aeval fX (MvPolynomial.rename e.symm Q) = MvPolynomial.aeval (id ∘ Subtype.val) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p y hp =>
        simp only [map_mul, hp]
        congr 1
        simp only [MvPolynomial.aeval_X, MvPolynomial.rename_X, Function.comp_apply, id_eq]
        show fX (e.symm y) = (y : PlaneFunc k)
        exact congr_arg Subtype.val (e.apply_symm_apply y)
    have hP' : MvPolynomial.aeval (id ∘ Subtype.val) P₁ = MvPolynomial.aeval (id ∘ Subtype.val) P₂ := hP
    have haeq : MvPolynomial.aeval fX (MvPolynomial.rename e.symm (P₁ - P₂)) =
        MvPolynomial.aeval fX (0 : PlanePoly k) := by
      rw [map_sub, map_sub, hrename, hrename, hP', sub_self, map_zero]
    have hzero : MvPolynomial.rename e.symm (P₁ - P₂) = 0 :=
      (algebraicIndependent_iff_injective_aeval.mp hind_X) haeq
    exact sub_eq_zero.mp (MvPolynomial.rename_injective e.symm e.symm.injective (hzero.trans (map_zero _).symm))
  -- `Set.range fX` is a base of `matroid k (PlaneFunc k)` via `isTranscendenceBasis_iff_isAlgebraic`!
  have hind_X_sub : AlgebraicIndependent k ((↑) : Set.range fX → PlaneFunc k) :=
    (algebraicIndependent_subtype_range hinj_X).mpr hind_X
  have halg_T : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fX)) (PlaneFunc k) := by
    constructor
    intro v
    let T := IntermediateField.adjoin k (Set.range fX)
    have hto_mem : ∀ R : PlanePoly k, toFunc R ∈ T := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a => rw [toFunc_C]; exact IntermediateField.algebraMap_mem T a
      | add p q hp hq => rw [toFunc_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [toFunc_mul]
        exact mul_mem hp (IntermediateField.subset_adjoin k (Set.range fX) ⟨i, rfl⟩)
    have hvT : v ∈ T := by
      obtain ⟨P, Q, _, hv⟩ := planeFunc_eq_div v
      rw [hv]; exact div_mem (hto_mem P) (hto_mem Q)
    exact ⟨Polynomial.X - Polynomial.C (⟨v, hvT⟩ : T), Polynomial.X_sub_C_ne_zero _, by
      simp [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]⟩
  have halg_X : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fX)) (PlaneFunc k) := by
    have hto_adjoin : ∀ R : PlanePoly k, toFunc R ∈ Algebra.adjoin k (Set.range fX) := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a => rw [toFunc_C]; exact Subalgebra.algebraMap_mem _ a
      | add p q hp hq => rw [toFunc_add]; exact add_mem hp hq
      | mul_X p i hp => rw [toFunc_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
    constructor
    intro v
    obtain ⟨P, Q, hQ, hv⟩ := planeFunc_eq_div v
    have hQ0 : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
    let pQ : Algebra.adjoin k (Set.range fX) := ⟨toFunc Q, hto_adjoin Q⟩
    let pP : Algebra.adjoin k (Set.range fX) := ⟨toFunc P, hto_adjoin P⟩
    refine ⟨Polynomial.C pQ * Polynomial.X - Polynomial.C pP, ?_, ?_⟩
    · intro h0
      have hc := congr_arg (fun q : Polynomial (Algebra.adjoin k (Set.range fX)) => q.coeff 1) h0
      simp [pQ] at hc
      exact hQ0 (congr_arg Subtype.val hc)
    · simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      change toFunc Q * v - toFunc P = 0
      rw [hv, mul_div_cancel₀ _ hQ0, sub_self]
  have htb_X : IsTranscendenceBasis k ((↑) : Set.range fX → PlaneFunc k) :=
    hind_X_sub.isTranscendenceBasis_iff_isAlgebraic.mpr (by rwa [Subtype.range_coe_subtype])
  have hbase_X : (AlgebraicIndependent.matroid k (PlaneFunc k)).IsBase (Set.range fX) :=
    (AlgebraicIndependent.matroid_isBase_iff (R := k) (A := PlaneFunc k) (s := Set.range fX)).mpr htb_X
  -- Now `Set.range (ratTuple f)` is algebraically independent of cardinality 2, hence also a base!
  have hind_f_range : AlgebraicIndepOn k id (Set.range (ratTuple f)) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff_injective_aeval]
    intro P₁ P₂ hP
    let ef : Fin 2 ≃ Set.range (ratTuple f) := Equiv.ofInjective (ratTuple f) hind.injective
    have hrename : ∀ Q : MvPolynomial (Set.range (ratTuple f)) k,
        MvPolynomial.aeval (ratTuple f) (MvPolynomial.rename ef.symm Q) = MvPolynomial.aeval (id ∘ Subtype.val) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p y hp =>
        simp only [map_mul, hp]
        congr 1
        simp only [MvPolynomial.aeval_X, MvPolynomial.rename_X, Function.comp_apply, id_eq]
        show ratTuple f (ef.symm y) = (y : PlaneFunc k)
        exact congr_arg Subtype.val (ef.apply_symm_apply y)
    have hP' : MvPolynomial.aeval (id ∘ Subtype.val) P₁ = MvPolynomial.aeval (id ∘ Subtype.val) P₂ := hP
    have haeq : MvPolynomial.aeval (ratTuple f) (MvPolynomial.rename ef.symm (P₁ - P₂)) =
        MvPolynomial.aeval (ratTuple f) (0 : PlanePoly k) := by
      rw [map_sub, map_sub, hrename, hrename, hP', sub_self, map_zero]
    have hzero : MvPolynomial.rename ef.symm (P₁ - P₂) = 0 :=
      (algebraicIndependent_iff_injective_aeval.mp hind) haeq
    exact sub_eq_zero.mp (MvPolynomial.rename_injective ef.symm ef.symm.injective (hzero.trans (map_zero _).symm))
  obtain ⟨t, ht_sub, ht_tb⟩ := exists_isTranscendenceBasis_superset hind_f_range
  have hbase_t : (AlgebraicIndependent.matroid k (PlaneFunc k)).IsBase t :=
    (AlgebraicIndependent.matroid_isBase_iff (R := k) (A := PlaneFunc k) (s := t)).mpr ht_tb
  have ht_eq_f : t = Set.range (ratTuple f) := by
    classical
    apply Set.Subset.antisymm _ ht_sub
    have hfin_f : (Set.range (ratTuple f)).Finite := Set.finite_range _
    have hfin_X : (Set.range fX).Finite := Set.finite_range _
    have hmk_t : Cardinal.mk t = Cardinal.mk (Set.range fX) :=
      hbase_t.cardinalMk_eq_cRank.trans hbase_X.cardinalMk_eq_cRank.symm
    have hfin_t : t.Finite := by
      rw [← Set.finite_coe_iff]
      have hlt : Cardinal.mk t < Cardinal.aleph0 := by
        rw [hmk_t]
        have : Finite (Set.range fX) := hfin_X.to_subtype
        exact Cardinal.lt_aleph0_of_finite (Set.range fX)
      exact Cardinal.lt_aleph0_iff_finite.mp hlt
    have : Fintype t := hfin_t.fintype
    have : Fintype (Set.range fX) := hfin_X.fintype
    have hcard_ft : Fintype.card t = Fintype.card (Set.range fX) := by
      apply Nat.cast_injective (R := Cardinal.{u_1})
      exact (Cardinal.mk_fintype t).symm.trans (hmk_t.trans (Cardinal.mk_fintype (Set.range fX)))
    have hcard_eq : hfin_f.toFinset.card = hfin_t.toFinset.card := by
      have h1 : hfin_t.toFinset.card = Fintype.card t := by
        rw [← Set.toFinset_card]; congr 1; ext x; simp
      have h2 : hfin_X.toFinset.card = 2 := by
        have : hfin_X.toFinset = (Finset.univ : Finset (Fin 2)).image fX := by
          ext x; simp
        rw [this, Finset.card_image_of_injective _ hinj_X, Finset.card_fin]
      have h3 : hfin_f.toFinset.card = 2 := by
        have : hfin_f.toFinset = (Finset.univ : Finset (Fin 2)).image (ratTuple f) := by
          ext x; simp
        rw [this, Finset.card_image_of_injective _ hind.injective, Finset.card_fin]
      have h4 : hfin_X.toFinset.card = Fintype.card (Set.range fX) := by
        rw [← Set.toFinset_card]; congr 1; ext x; simp
      omega
    intro x hx
    have hx_fin : x ∈ hfin_t.toFinset := hfin_t.mem_toFinset.mpr hx
    have hsub_fin : hfin_f.toFinset ⊆ hfin_t.toFinset := by
      intro y hy; exact hfin_t.mem_toFinset.mpr (ht_sub (hfin_f.mem_toFinset.mp hy))
    have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard_eq.symm)
    exact hfin_f.mem_toFinset.mp (heq_fin ▸ hx_fin)
  rw [ht_eq_f] at ht_tb
  have halg := ht_tb.isAlgebraic_field
  have hrange : Set.range ((↑) : Set.range (ratTuple f) → PlaneFunc k) = Set.range (ratTuple f) :=
    Subtype.range_coe_subtype
  change Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range ((↑) : Set.range (ratTuple f) → PlaneFunc k))) (PlaneFunc k) at halg
  rwa [hrange] at halg

lemma derivation_eq_zero_of_vanish_on_adjoin {k : Type*} [Field k] [CharZero k]
    {f : PlaneRatMap k}
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (ratTuple f))) (PlaneFunc k))
    (D : Derivation k (PlaneFunc k) (PlaneFunc k))
    (hD1 : D f.1 = 0) (hD2 : D f.2 = 0) : D = 0 := by
  set L := IntermediateField.adjoin k (Set.range (ratTuple f))
  have hDmem : ∀ x : PlaneFunc k, x ∈ L → D x = 0 := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      fin_cases i
      · exact hD1
      · exact hD2
    | algebraMap r => rw [Derivation.map_algebraMap]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
    | inv x _ hx =>
      have h0 := D.leibniz x x⁻¹
      by_cases hzero : x = 0
      · rw [hzero, inv_zero, D.map_zero]
      · rw [mul_inv_cancel₀ hzero, D.map_one_eq_zero, hx, smul_zero, add_zero] at h0
        simp only [smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left hzero
  have hDL : ∀ a : L, D (algebraMap L (PlaneFunc k) a) = 0 := fun a => hDmem a.1 a.2
  have : Algebra.IsAlgebraic L (PlaneFunc k) := halg
  ext u; exact derivation_eq_zero_of_vanish_on_subfield L D (fun u hu => hDmem u hu) u

lemma aevalRat_ne_zero_of_jacobian_ne_zero {k : Type*} [Field k] [CharZero k]
    {f : PlaneRatMap k} (hJ : jacobian f ≠ 0) {P : PlanePoly k} (hP : P ≠ 0) :
    aevalRat f P ≠ 0 := by
  classical
  have hind : AlgebraicIndependent k (ratTuple f) := by
    rw [algebraicIndependent_iff_injective_aeval]
    intro P₁ P₂ hPeq
    by_contra hne
    have hdiff_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_zero : aevalRat f (P₁ - P₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hPeq
    have hex : ∃ n : ℕ, ∃ Q : PlanePoly k, Q ≠ 0 ∧ aevalRat f Q = 0 ∧ Q.totalDegree = n :=
      ⟨(P₁ - P₂).totalDegree, P₁ - P₂, hdiff_ne, hdiff_zero, rfl⟩
    let n := Nat.find hex
    obtain ⟨Q, hQ_ne, hQ_zero, _⟩ := Nat.find_spec hex
    have hQ_pos : 0 < Q.totalDegree := by
      by_contra h0
      set c0 := Q.coeff 0
      have hQ_const : Q = MvPolynomial.C c0 := poly_eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
      rw [hQ_const, aevalRat_C, ← toFunc_C] at hQ_zero
      have hc0 : c0 = 0 := MvPolynomial.C_eq_zero.mp (toFunc_injective (hQ_zero.trans toFunc_zero.symm))
      exact hQ_ne (by rw [hQ_const, hc0, map_zero])
    have hmin : ∀ R : PlanePoly k, R ≠ 0 → R.totalDegree < n → aevalRat f R ≠ 0 := by
      intro R hR hlt hzero; exact Nat.find_min hex hlt ⟨R, hR, hzero, rfl⟩
    rcases exists_pderiv_ne_zero_of_pos_totalDegree hQ_pos with h0 | h1
    · have ha_ne : aevalRat f (MvPolynomial.pderiv 0 Q) ≠ 0 := hmin _ h0 (by have := pderiv_totalDegree_le 0 Q; omega)
      have hch0 := congr_arg (pderivFunc 0) hQ_zero
      have hch1 := congr_arg (pderivFunc 1) hQ_zero
      rw [pderivFunc_zero] at hch0 hch1
      rw [pderivFunc_aevalRat (0 : Fin 2) Q f] at hch0
      rw [pderivFunc_aevalRat (1 : Fin 2) Q f] at hch1
      have hJa : jacobian f * aevalRat f (MvPolynomial.pderiv 0 Q) = 0 := by
        calc jacobian f * aevalRat f (MvPolynomial.pderiv 0 Q)
            = pderivFunc 1 f.2 * (aevalRat f (MvPolynomial.pderiv 0 Q) * pderivFunc 0 f.1 +
                aevalRat f (MvPolynomial.pderiv 1 Q) * pderivFunc 0 f.2) -
              pderivFunc 0 f.2 * (aevalRat f (MvPolynomial.pderiv 0 Q) * pderivFunc 1 f.1 +
                aevalRat f (MvPolynomial.pderiv 1 Q) * pderivFunc 1 f.2) := by unfold jacobian; ring
          _ = 0 := by rw [hch0, hch1]; ring
      exact hJ ((mul_eq_zero.mp hJa).resolve_right ha_ne)
    · have hb_ne : aevalRat f (MvPolynomial.pderiv 1 Q) ≠ 0 := hmin _ h1 (by have := pderiv_totalDegree_le 1 Q; omega)
      have hch0 := congr_arg (pderivFunc 0) hQ_zero
      have hch1 := congr_arg (pderivFunc 1) hQ_zero
      rw [pderivFunc_zero] at hch0 hch1
      rw [pderivFunc_aevalRat (0 : Fin 2) Q f] at hch0
      rw [pderivFunc_aevalRat (1 : Fin 2) Q f] at hch1
      have hJb : jacobian f * aevalRat f (MvPolynomial.pderiv 1 Q) = 0 := by
        calc jacobian f * aevalRat f (MvPolynomial.pderiv 1 Q)
            = pderivFunc 0 f.1 * (aevalRat f (MvPolynomial.pderiv 0 Q) * pderivFunc 1 f.1 +
                aevalRat f (MvPolynomial.pderiv 1 Q) * pderivFunc 1 f.2) -
              pderivFunc 1 f.1 * (aevalRat f (MvPolynomial.pderiv 0 Q) * pderivFunc 0 f.1 +
                aevalRat f (MvPolynomial.pderiv 1 Q) * pderivFunc 0 f.2) := by unfold jacobian; ring
          _ = 0 := by rw [hch0, hch1]; ring
      exact hJ ((mul_eq_zero.mp hJb).resolve_right hb_ne)
  have hinj : Function.Injective (aevalRat f) := algebraicIndependent_iff_injective_aeval.mp hind
  intro h0
  exact hP (hinj (h0.trans (map_zero _).symm))

private lemma jacobian_ne_zero_of_algIndep {k : Type*} [Field k] [CharZero k]
    {f : PlaneRatMap k} (hind : AlgebraicIndependent k (ratTuple f)) :
    jacobian f ≠ 0 := by
    by_contra hJ
    have hJ0 : pderivFunc 0 f.1 * pderivFunc 1 f.2 - pderivFunc 1 f.1 * pderivFunc 0 f.2 = 0 := hJ
    have halg := planeFunc_isAlgebraic_of_algIndep f hind
    let D : Derivation k (PlaneFunc k) (PlaneFunc k) :=
      { toLinearMap :=
          { toFun := fun u => pderivFunc 1 f.2 * pderivFunc 0 u - pderivFunc 0 f.2 * pderivFunc 1 u
            map_add' := fun u v => by rw [pderivFunc_add, pderivFunc_add]; ring
            map_smul' := fun c u => by
              dsimp
              rw [Algebra.smul_def, Algebra.smul_def]
              have hc0 : pderivFunc 0 (algebraMap k (PlaneFunc k) c) = 0 := by
                rw [show algebraMap k (PlaneFunc k) c = toFunc (MvPolynomial.C c) from rfl, pderivFunc_toFunc, MvPolynomial.pderiv_C, toFunc_zero]
              have hc1 : pderivFunc 1 (algebraMap k (PlaneFunc k) c) = 0 := by
                rw [show algebraMap k (PlaneFunc k) c = toFunc (MvPolynomial.C c) from rfl, pderivFunc_toFunc, MvPolynomial.pderiv_C, toFunc_zero]
              change pderivFunc 1 f.2 * pderivFunc 0 (algebraMap k (PlaneFunc k) c * u) -
                pderivFunc 0 f.2 * pderivFunc 1 (algebraMap k (PlaneFunc k) c * u) =
                algebraMap k (PlaneFunc k) c * (pderivFunc 1 f.2 * pderivFunc 0 u - pderivFunc 0 f.2 * pderivFunc 1 u)
              rw [pderivFunc_mul, pderivFunc_mul, hc0, hc1]; ring }
        leibniz' := fun u v => by
          change pderivFunc 1 f.2 * pderivFunc 0 (u * v) - pderivFunc 0 f.2 * pderivFunc 1 (u * v) =
            u * (pderivFunc 1 f.2 * pderivFunc 0 v - pderivFunc 0 f.2 * pderivFunc 1 v) +
            v * (pderivFunc 1 f.2 * pderivFunc 0 u - pderivFunc 0 f.2 * pderivFunc 1 u)
          rw [pderivFunc_mul, pderivFunc_mul]; ring
        map_one_eq_zero' := by
          change pderivFunc 1 f.2 * pderivFunc 0 1 - pderivFunc 0 f.2 * pderivFunc 1 1 = 0
          rw [pderivFunc_one, pderivFunc_one]; ring }
    have hD1 : D f.1 = 0 := by
      change pderivFunc 1 f.2 * pderivFunc 0 f.1 - pderivFunc 0 f.2 * pderivFunc 1 f.1 = 0
      calc _ = pderivFunc 0 f.1 * pderivFunc 1 f.2 - pderivFunc 1 f.1 * pderivFunc 0 f.2 := by ring
        _ = 0 := hJ0
    have hD2 : D f.2 = 0 := by
      change pderivFunc 1 f.2 * pderivFunc 0 f.2 - pderivFunc 0 f.2 * pderivFunc 1 f.2 = 0; ring
    have hDeq : D = 0 := derivation_eq_zero_of_vanish_on_adjoin halg D hD1 hD2
    have hDx : D (toFunc (MvPolynomial.X 0)) = 0 := congr_arg (fun d : Derivation k (PlaneFunc k) (PlaneFunc k) => d (toFunc (MvPolynomial.X 0))) hDeq
    have hDy : D (toFunc (MvPolynomial.X 1)) = 0 := congr_arg (fun d : Derivation k (PlaneFunc k) (PlaneFunc k) => d (toFunc (MvPolynomial.X 1))) hDeq
    have hpx0 : pderivFunc (0 : Fin 2) (toFunc (MvPolynomial.X 0 : PlanePoly k)) = 1 := by
      have : toFunc (MvPolynomial.X 0 : PlanePoly k) = ofFrac (MvPolynomial.X 0 : PlanePoly k) 1 :=
        (ofFrac_div_one (MvPolynomial.X 0 : PlanePoly k)).symm
      rw [this, pderivFunc_ofFrac (0 : Fin 2) one_ne_zero]; simp [ofFrac, toFunc_one]
    have hpx1 : pderivFunc (1 : Fin 2) (toFunc (MvPolynomial.X 0 : PlanePoly k)) = 0 := by
      have : toFunc (MvPolynomial.X 0 : PlanePoly k) = ofFrac (MvPolynomial.X 0 : PlanePoly k) 1 :=
        (ofFrac_div_one (MvPolynomial.X 0 : PlanePoly k)).symm
      rw [this, pderivFunc_ofFrac (1 : Fin 2) one_ne_zero]; simp [MvPolynomial.pderiv_X, ofFrac, toFunc_zero]
    have hpy0 : pderivFunc (0 : Fin 2) (toFunc (MvPolynomial.X 1 : PlanePoly k)) = 0 := by
      have : toFunc (MvPolynomial.X 1 : PlanePoly k) = ofFrac (MvPolynomial.X 1 : PlanePoly k) 1 :=
        (ofFrac_div_one (MvPolynomial.X 1 : PlanePoly k)).symm
      rw [this, pderivFunc_ofFrac (0 : Fin 2) one_ne_zero]; simp [MvPolynomial.pderiv_X, ofFrac, toFunc_zero]
    have hpy1 : pderivFunc (1 : Fin 2) (toFunc (MvPolynomial.X 1 : PlanePoly k)) = 1 := by
      have : toFunc (MvPolynomial.X 1 : PlanePoly k) = ofFrac (MvPolynomial.X 1 : PlanePoly k) 1 :=
        (ofFrac_div_one (MvPolynomial.X 1 : PlanePoly k)).symm
      rw [this, pderivFunc_ofFrac (1 : Fin 2) one_ne_zero]; simp [ofFrac, toFunc_one]
    change pderivFunc 1 f.2 * pderivFunc 0 (toFunc (MvPolynomial.X 0)) - pderivFunc 0 f.2 * pderivFunc 1 (toFunc (MvPolynomial.X 0)) = 0 at hDx
    change pderivFunc 1 f.2 * pderivFunc 0 (toFunc (MvPolynomial.X 1)) - pderivFunc 0 f.2 * pderivFunc 1 (toFunc (MvPolynomial.X 1)) = 0 at hDy
    rw [hpx0, hpx1, mul_one, mul_zero, sub_zero] at hDx
    rw [hpy0, hpy1, mul_zero, mul_one, zero_sub, neg_eq_zero] at hDy
    obtain ⟨c, hc⟩ := pderivFunc_eq_zero_implies_const hDy hDx
    have hrel : aevalRat f (MvPolynomial.X 1 - MvPolynomial.C c) = 0 := by
      rw [map_sub, aevalRat_X1, aevalRat_C, hc, ← toFunc_C, sub_self]
    have hzero := (algebraicIndependent_iff_injective_aeval.mp hind)
      (show MvPolynomial.aeval (ratTuple f) (MvPolynomial.X 1 - MvPolynomial.C c) =
        MvPolynomial.aeval (ratTuple f) 0 by simpa [aevalRat] using hrel)
    have h1 := congr_arg (fun P : PlanePoly k => P.coeff (Finsupp.single 1 1)) hzero
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C, poly_coeff_zero] at h1
    have h1' : (if Finsupp.single (1 : Fin 2) 1 = Finsupp.single (1 : Fin 2) 1 then (1 : k) else 0) -
        (if (0 : Fin 2 →₀ ℕ) = Finsupp.single (1 : Fin 2) 1 then c else 0) = 0 := by
      simpa using h1
    have ha : (if Finsupp.single (1 : Fin 2) 1 = Finsupp.single (1 : Fin 2) 1 then (1 : k) else 0) = 1 := by
      split_ifs with h
      · rfl
      · exact absurd rfl h
    have hb : (if (0 : Fin 2 →₀ ℕ) = Finsupp.single (1 : Fin 2) 1 then c else 0) = 0 := by
      split_ifs with h
      · exfalso
        have := congr_arg (fun g : Fin 2 →₀ ℕ => g 1) h
        simp at this
      · rfl
    rw [ha, hb, sub_zero] at h1'
    exact one_ne_zero h1'

lemma dominant_iff_jacobian_ne_zero {k : Type*} [Field k] [CharZero k] (f : PlaneRatMap k) :
    jacobian f ≠ 0 ↔ AlgebraicIndependent k (ratTuple f) ∧ f.1 ≠ 0 ∧ f.2 ≠ 0 := by
  constructor
  · intro hJ
    have h1 : f.1 ≠ 0 := by intro h0; apply hJ; unfold jacobian; rw [h0, pderivFunc_zero, pderivFunc_zero]; ring
    have h2 : f.2 ≠ 0 := by intro h0; apply hJ; unfold jacobian; rw [h0, pderivFunc_zero, pderivFunc_zero]; ring
    refine ⟨?_, h1, h2⟩
    rw [algebraicIndependent_iff_injective_aeval]
    intro P₁ P₂ hP
    by_contra hne
    classical
    have hdiff_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_zero : aevalRat f (P₁ - P₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hP
    have hex : ∃ n : ℕ, ∃ Q : PlanePoly k, Q ≠ 0 ∧ aevalRat f Q = 0 ∧ Q.totalDegree = n :=
      ⟨(P₁ - P₂).totalDegree, P₁ - P₂, hdiff_ne, hdiff_zero, rfl⟩
    let n := Nat.find hex
    obtain ⟨Q, hQ_ne, hQ_zero, _⟩ := Nat.find_spec hex
    have hQ_pos : 0 < Q.totalDegree := by
      by_contra h0
      set c0 := Q.coeff 0
      have hQ_const : Q = MvPolynomial.C c0 := poly_eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
      rw [hQ_const, aevalRat_C, ← toFunc_C] at hQ_zero
      have hc0 : c0 = 0 := MvPolynomial.C_eq_zero.mp (toFunc_injective (hQ_zero.trans toFunc_zero.symm))
      exact hQ_ne (by rw [hQ_const, hc0, map_zero])
    have hmin : ∀ R : PlanePoly k, R ≠ 0 → R.totalDegree < n → aevalRat f R ≠ 0 := by
      intro R hR hlt hzero; exact Nat.find_min hex hlt ⟨R, hR, hzero, rfl⟩
    rcases exists_pderiv_ne_zero_of_pos_totalDegree hQ_pos with h0 | h1
    · have ha_ne : aevalRat f (MvPolynomial.pderiv 0 Q) ≠ 0 := hmin _ h0 (by have := pderiv_totalDegree_le 0 Q; omega)
      have hch0 := congr_arg (pderivFunc 0) hQ_zero
      have hch1 := congr_arg (pderivFunc 1) hQ_zero
      rw [pderivFunc_zero] at hch0 hch1
      rw [pderivFunc_aevalRat (0 : Fin 2) Q f] at hch0
      rw [pderivFunc_aevalRat (1 : Fin 2) Q f] at hch1
      have hJa : jacobian f * aevalRat f (MvPolynomial.pderiv 0 Q) = 0 := by
        calc jacobian f * aevalRat f (MvPolynomial.pderiv 0 Q)
            = pderivFunc 1 f.2 * (aevalRat f (MvPolynomial.pderiv 0 Q) * pderivFunc 0 f.1 +
                aevalRat f (MvPolynomial.pderiv 1 Q) * pderivFunc 0 f.2) -
              pderivFunc 0 f.2 * (aevalRat f (MvPolynomial.pderiv 0 Q) * pderivFunc 1 f.1 +
                aevalRat f (MvPolynomial.pderiv 1 Q) * pderivFunc 1 f.2) := by unfold jacobian; ring
          _ = 0 := by rw [hch0, hch1]; ring
      exact hJ ((mul_eq_zero.mp hJa).resolve_right ha_ne)
    · have hb_ne : aevalRat f (MvPolynomial.pderiv 1 Q) ≠ 0 := hmin _ h1 (by have := pderiv_totalDegree_le 1 Q; omega)
      have hch0 := congr_arg (pderivFunc 0) hQ_zero
      have hch1 := congr_arg (pderivFunc 1) hQ_zero
      rw [pderivFunc_zero] at hch0 hch1
      rw [pderivFunc_aevalRat (0 : Fin 2) Q f] at hch0
      rw [pderivFunc_aevalRat (1 : Fin 2) Q f] at hch1
      have hJb : jacobian f * aevalRat f (MvPolynomial.pderiv 1 Q) = 0 := by
        calc jacobian f * aevalRat f (MvPolynomial.pderiv 1 Q)
            = pderivFunc 0 f.1 * (aevalRat f (MvPolynomial.pderiv 0 Q) * pderivFunc 1 f.1 +
                aevalRat f (MvPolynomial.pderiv 1 Q) * pderivFunc 1 f.2) -
              pderivFunc 1 f.1 * (aevalRat f (MvPolynomial.pderiv 0 Q) * pderivFunc 0 f.1 +
                aevalRat f (MvPolynomial.pderiv 1 Q) * pderivFunc 0 f.2) := by unfold jacobian; ring
          _ = 0 := by rw [hch0, hch1]; ring
      exact hJ ((mul_eq_zero.mp hJb).resolve_right hb_ne)
  · rintro ⟨hind, hf1, hf2⟩
    exact jacobian_ne_zero_of_algIndep hind

noncomputable def ratPullback {k : Type*} [Field k] [CharZero k]
    (f : PlaneRatMap k) (hf : jacobian f ≠ 0) : PlaneFunc k →+* PlaneFunc k :=
  IsLocalization.lift (M := nonZeroDivisors (PlanePoly k)) (S := PlaneFunc k) (g := aevalRat f) (by
    intro y
    have hy : (y : PlanePoly k) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    exact isUnit_iff_ne_zero.mpr (aevalRat_ne_zero_of_jacobian_ne_zero hf hy))

lemma ratPullback_toFunc {k : Type*} [Field k] [CharZero k]
    (f : PlaneRatMap k) (hf : jacobian f ≠ 0) (P : PlanePoly k) :
    ratPullback f hf (toFunc P) = aevalRat f P := by
  change IsLocalization.lift (M := nonZeroDivisors (PlanePoly k)) (S := PlaneFunc k) (g := aevalRat f) _
      (algebraMap (PlanePoly k) (PlaneFunc k) P) = aevalRat f P
  exact IsLocalization.lift_eq _ P

lemma ratPullback_ofFrac {k : Type*} [Field k] [CharZero k]
    (f : PlaneRatMap k) (hf : jacobian f ≠ 0) (P Q : PlanePoly k) (hQ : Q ≠ 0) :
    ratPullback f hf (ofFrac P Q) = aevalRat f P / aevalRat f Q := by
  have hQ0 : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
  rw [ofFrac, ← ratPullback_toFunc f hf P, ← ratPullback_toFunc f hf Q, ← map_div₀]

lemma ratPullback_div_aevalRat {k : Type*} [Field k] [CharZero k]
    {f : PlaneRatMap k} (hf : jacobian f ≠ 0) (P Q : PlanePoly k) :
    ratPullback f hf (aevalRat f Q / aevalRat f P) =
      ratPullback f hf (aevalRat f Q) / ratPullback f hf (aevalRat f P) :=
  map_div₀ (ratPullback f hf) (aevalRat f Q) (aevalRat f P)

lemma ratPullback_injective {k : Type*} [Field k] [CharZero k]
    {f : PlaneRatMap k} (hf : jacobian f ≠ 0) :
    Function.Injective (ratPullback f hf) :=
  (ratPullback f hf).injective

lemma pderivFunc_ratPullback {k : Type*} [Field k] [CharZero k] (i : Fin 2)
    (f : PlaneRatMap k) (hf : jacobian f ≠ 0) (u : PlaneFunc k) :
    pderivFunc i (ratPullback f hf u) =
      ratPullback f hf (pderivFunc 0 u) * pderivFunc i f.1 +
      ratPullback f hf (pderivFunc 1 u) * pderivFunc i f.2 := by
  have hpoly : ∀ P : PlanePoly k,
      pderivFunc i (ratPullback f hf (toFunc P)) =
        ratPullback f hf (pderivFunc 0 (toFunc P)) * pderivFunc i f.1 +
        ratPullback f hf (pderivFunc 1 (toFunc P)) * pderivFunc i f.2 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [ratPullback_toFunc, aevalRat_C, show algebraMap k (PlaneFunc k) a = toFunc (MvPolynomial.C a) from rfl,
        pderivFunc_const, pderivFunc_const, pderivFunc_const, map_zero]
      ring
    | add p q hp hq =>
      simp only [toFunc_add, map_add, pderivFunc_add, hp, hq]
      ring
    | mul_X p j hp =>
      have hpx0 : pderivFunc (0 : Fin 2) (toFunc (MvPolynomial.X 0 : PlanePoly k)) = 1 := by
        have : toFunc (MvPolynomial.X 0 : PlanePoly k) = ofFrac (MvPolynomial.X 0 : PlanePoly k) 1 :=
          (ofFrac_div_one (MvPolynomial.X 0 : PlanePoly k)).symm
        rw [this, pderivFunc_ofFrac (0 : Fin 2) one_ne_zero]; simp [ofFrac, toFunc_one]
      have hpx1 : pderivFunc (1 : Fin 2) (toFunc (MvPolynomial.X 0 : PlanePoly k)) = 0 := by
        have : toFunc (MvPolynomial.X 0 : PlanePoly k) = ofFrac (MvPolynomial.X 0 : PlanePoly k) 1 :=
          (ofFrac_div_one (MvPolynomial.X 0 : PlanePoly k)).symm
        rw [this, pderivFunc_ofFrac (1 : Fin 2) one_ne_zero]; simp [MvPolynomial.pderiv_X, ofFrac, toFunc_zero]
      have hpy0 : pderivFunc (0 : Fin 2) (toFunc (MvPolynomial.X 1 : PlanePoly k)) = 0 := by
        have : toFunc (MvPolynomial.X 1 : PlanePoly k) = ofFrac (MvPolynomial.X 1 : PlanePoly k) 1 :=
          (ofFrac_div_one (MvPolynomial.X 1 : PlanePoly k)).symm
        rw [this, pderivFunc_ofFrac (0 : Fin 2) one_ne_zero]; simp [MvPolynomial.pderiv_X, ofFrac, toFunc_zero]
      have hpy1 : pderivFunc (1 : Fin 2) (toFunc (MvPolynomial.X 1 : PlanePoly k)) = 1 := by
        have : toFunc (MvPolynomial.X 1 : PlanePoly k) = ofFrac (MvPolynomial.X 1 : PlanePoly k) 1 :=
          (ofFrac_div_one (MvPolynomial.X 1 : PlanePoly k)).symm
        rw [this, pderivFunc_ofFrac (1 : Fin 2) one_ne_zero]; simp [ofFrac, toFunc_one]
      have hX : ∀ (i' j' : Fin 2), pderivFunc i' (ratPullback f hf (toFunc (MvPolynomial.X j'))) =
          ratPullback f hf (pderivFunc 0 (toFunc (MvPolynomial.X j'))) * pderivFunc i' f.1 +
          ratPullback f hf (pderivFunc 1 (toFunc (MvPolynomial.X j'))) * pderivFunc i' f.2 := by
        intro i' j'
        rw [ratPullback_toFunc]
        fin_cases j'
        · dsimp
          rw [hpx0, hpx1, map_one, map_zero]
          fin_cases i' <;> simp [aevalRat_X0]
        · dsimp
          rw [hpy0, hpy1, map_one, map_zero]
          fin_cases i' <;> simp [aevalRat_X1]
      have hp' : pderivFunc i (ratPullback f hf (toFunc p)) =
          ratPullback f hf (pderivFunc 0 (toFunc p)) * pderivFunc i f.1 +
          ratPullback f hf (pderivFunc 1 (toFunc p)) * pderivFunc i f.2 := hp
      have htoX : ratPullback f hf (toFunc (MvPolynomial.X j)) = aevalRat f (MvPolynomial.X j) :=
        ratPullback_toFunc f hf (MvPolynomial.X j)
      have htoP : ratPullback f hf (toFunc p) = aevalRat f p :=
        ratPullback_toFunc f hf p
      rw [toFunc_mul, map_mul, pderivFunc_mul, hp', hX i j, htoX]
      simp only [pderivFunc_mul, map_add, map_mul]
      rw [← htoX]
      ring
  obtain ⟨p, q, hq, rfl⟩ :
      ∃ p q : PlanePoly k, q ≠ 0 ∧ u = ofFrac p q := by
    obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (PlanePoly k)) u
    refine ⟨p, q, mem_nonZeroDivisors_iff_ne_zero.mp q.2, ?_⟩
    rw [ofFrac, eq_div_iff (toFunc_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp q.2))]
    exact h
  have hq0 : toFunc q ≠ 0 := toFunc_ne_zero_iff.mpr hq
  have hqf : aevalRat f q ≠ 0 := aevalRat_ne_zero_of_jacobian_ne_zero hf hq
  rw [ratPullback_ofFrac f hf p q hq, pderivFunc_div i _ _ hqf]
  have hnum_poly : pderivFunc i (aevalRat f p) =
      ratPullback f hf (pderivFunc 0 (toFunc p)) * pderivFunc i f.1 +
      ratPullback f hf (pderivFunc 1 (toFunc p)) * pderivFunc i f.2 := by
    rw [← ratPullback_toFunc f hf p]; exact hpoly p
  have hden_poly : pderivFunc i (aevalRat f q) =
      ratPullback f hf (pderivFunc 0 (toFunc q)) * pderivFunc i f.1 +
      ratPullback f hf (pderivFunc 1 (toFunc q)) * pderivFunc i f.2 := by
    rw [← ratPullback_toFunc f hf q]; exact hpoly q
  have htoP : ratPullback f hf (toFunc p) = aevalRat f p := ratPullback_toFunc f hf p
  have htoQ : ratPullback f hf (toFunc q) = aevalRat f q := ratPullback_toFunc f hf q
  rw [hnum_poly, hden_poly, pderivFunc_ofFrac 0 hq, pderivFunc_ofFrac 1 hq, ofFrac, ofFrac,
    map_div₀, map_div₀, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  rw [div_eq_div_iff (pow_ne_zero 2 hqf) (by rw [toFunc_pow, map_pow, htoQ]; exact pow_ne_zero 2 hqf)]
  rw [← htoP, ← htoQ]
  simp only [toFunc_sub, toFunc_mul, map_sub, map_mul, map_pow, toFunc_pow, pderivFunc_toFunc]
  ring

/-- Composition of plane rational maps `g ∘ f` when `f` is dominant. -/
def ratComp {k : Type*} [Field k] [CharZero k]
    (g f : PlaneRatMap k) (hf : jacobian f ≠ 0) : PlaneRatMap k :=
  (ratPullback f hf g.1, ratPullback f hf g.2)

lemma jacobian_ratComp {k : Type*} [Field k] [CharZero k]
    {f g : PlaneRatMap k} (hf : jacobian f ≠ 0) :
    jacobian (ratComp g f hf) = ratPullback f hf (jacobian g) * jacobian f := by
  have h0 := pderivFunc_ratPullback 0 f hf g.1
  have h1 := pderivFunc_ratPullback 1 f hf g.2
  have h01 := pderivFunc_ratPullback 0 f hf g.2
  have h10 := pderivFunc_ratPullback 1 f hf g.1
  unfold jacobian
  rw [ratComp, h0, h1, h01, h10]
  simp only [map_sub, map_mul]
  ring

/-- Composition of dominant maps is dominant. -/
lemma jacobian_ratComp_ne_zero {k : Type*} [Field k] [CharZero k]
    {f g : PlaneRatMap k} (hf : jacobian f ≠ 0) (hg : jacobian g ≠ 0) :
    jacobian (ratComp g f hf) ≠ 0 := by
  rw [jacobian_ratComp hf]
  exact mul_ne_zero (fun h0 => hg (ratPullback_injective hf (h0.trans (map_zero _).symm))) hf

/-- Bounded-degree representation of a plane rational map `f : ℙ²_k ⇢ ℙ²_k`. -/
def HasRatDegLe (k : Type*) [Field k] (D : ℕ) (f : PlaneRatMap k) : Prop :=
  ∃ p₁ q₁ p₂ q₂ : PlanePoly k,
    q₁ ≠ 0 ∧ q₂ ≠ 0 ∧
    p₁.totalDegree ≤ D ∧ q₁.totalDegree ≤ D ∧
    p₂.totalDegree ≤ D ∧ q₂.totalDegree ≤ D ∧
    f.1 = ofFrac p₁ q₁ ∧ f.2 = ofFrac p₂ q₂

/-- Cleared-denominator Jacobian numerator polynomial for a 4-tuple `(p₁, q₁, p₂, q₂)`. -/
def jacobianNumPoly {k : Type*} [CommRing k] (p₁ q₁ p₂ q₂ : PlanePoly k) : PlanePoly k :=
  ((MvPolynomial.pderiv 0 p₁ * q₁ - p₁ * MvPolynomial.pderiv 0 q₁) *
     (MvPolynomial.pderiv 1 p₂ * q₂ - p₂ * MvPolynomial.pderiv 1 q₂) -
   (MvPolynomial.pderiv 1 p₁ * q₁ - p₁ * MvPolynomial.pderiv 1 q₁) *
     (MvPolynomial.pderiv 0 p₂ * q₂ - p₂ * MvPolynomial.pderiv 0 q₂)) * (q₁ * q₂)

lemma jacobian_eq_ofFrac_jacobianNumPoly {k : Type*} [Field k]
    {p₁ q₁ p₂ q₂ : PlanePoly k} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    jacobian (ofFrac p₁ q₁, ofFrac p₂ q₂) =
      ofFrac (jacobianNumPoly p₁ q₁ p₂ q₂) (q₁ ^ 3 * q₂ ^ 3) := by
  have h1 : toFunc (q₁ ^ 2) ≠ 0 := toFunc_ne_zero_iff.mpr (pow_ne_zero 2 hq₁)
  have h2 : toFunc (q₂ ^ 2) ≠ 0 := toFunc_ne_zero_iff.mpr (pow_ne_zero 2 hq₂)
  have hdiv : ∀ (p q : PlanePoly k) (i : Fin 2), q ≠ 0 →
      pderivFunc i (ofFrac p q) =
        toFunc (MvPolynomial.pderiv i p * q - p * MvPolynomial.pderiv i q) / toFunc (q ^ 2) := by
    intro p q i hq
    rw [pderivFunc_ofFrac i hq]
    unfold ofFrac
    rw [toFunc_pow]
  have hJ : jacobian (ofFrac p₁ q₁, ofFrac p₂ q₂) =
      ((toFunc (MvPolynomial.pderiv 0 p₁ * q₁ - p₁ * MvPolynomial.pderiv 0 q₁) *
          toFunc (MvPolynomial.pderiv 1 p₂ * q₂ - p₂ * MvPolynomial.pderiv 1 q₂) -
        toFunc (MvPolynomial.pderiv 1 p₁ * q₁ - p₁ * MvPolynomial.pderiv 1 q₁) *
          toFunc (MvPolynomial.pderiv 0 p₂ * q₂ - p₂ * MvPolynomial.pderiv 0 q₂)) *
        (toFunc q₁ * toFunc q₂)) /
      toFunc (q₁ ^ 3 * q₂ ^ 3) := by
    unfold jacobian
    rw [hdiv p₁ q₁ 0 hq₁, hdiv p₂ q₂ 1 hq₂, hdiv p₁ q₁ 1 hq₁, hdiv p₂ q₂ 0 hq₂]
    have hq3 : toFunc (q₁ ^ 3 * q₂ ^ 3) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero 3 hq₁) (pow_ne_zero 3 hq₂))
    rw [div_mul_div_comm, div_mul_div_comm, div_sub_div _ _ (mul_ne_zero h1 h2) (mul_ne_zero h1 h2),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)) hq3]
    simp only [toFunc_mul, toFunc_pow]
    ring
  rw [hJ]
  unfold ofFrac
  congr 1
  unfold jacobianNumPoly
  simp only [toFunc_sub, toFunc_mul]

lemma jacobian_ne_zero_iff_jacobianNumPoly_ne_zero {k : Type*} [Field k]
    {p₁ q₁ p₂ q₂ : PlanePoly k} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    jacobian (ofFrac p₁ q₁, ofFrac p₂ q₂) ≠ 0 ↔ jacobianNumPoly p₁ q₁ p₂ q₂ ≠ 0 := by
  rw [jacobian_eq_ofFrac_jacobianNumPoly hq₁ hq₂]
  unfold ofFrac
  rw [div_ne_zero_iff]
  have hden : toFunc (q₁ ^ 3 * q₂ ^ 3) ≠ 0 :=
    toFunc_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero 3 hq₁) (pow_ne_zero 3 hq₂))
  simp [hden, toFunc_ne_zero_iff]

private def monomialsFin2 (N : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ N)).image
    (fun p : ℕ × ℕ => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single (1 : Fin 2) p.2)

private lemma mem_monomialsFin2_iff {N : ℕ} {m : Fin 2 →₀ ℕ} :
    m ∈ monomialsFin2 N ↔ m.sum (fun _ e => e) ≤ N := by
  simp only [monomialsFin2, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨_, _⟩, hab⟩, rfl⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [sum_fin2, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h10, add_zero, zero_add]
    exact hab
  · intro h
    have h01 : m 0 + m 1 ≤ N := by rw [← sum_fin2]; exact h
    refine ⟨m 0, m 1, ⟨⟨Nat.lt_succ_of_le (by omega), Nat.lt_succ_of_le (by omega)⟩, h01⟩, ?_⟩
    ext i; fin_cases i
    · simp
    · simp

private lemma coeff_eq_zero_of_not_mem_monomialsFin2 {k : Type*} [CommRing k] {N : ℕ}
    {P : PlanePoly k} (hP : P.totalDegree ≤ N)
    {m : Fin 2 →₀ ℕ} (hm : m ∉ monomialsFin2 N) : P.coeff m = 0 := by
  by_contra hne
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  rw [mem_monomialsFin2_iff] at hm
  omega

lemma jacobianNumPoly_totalDegree_le {k : Type*} [CommRing k] {D : ℕ}
    {p₁ q₁ p₂ q₂ : PlanePoly k}
    (hp₁ : p₁.totalDegree ≤ D) (hq₁ : q₁.totalDegree ≤ D)
    (hp₂ : p₂.totalDegree ≤ D) (hq₂ : q₂.totalDegree ≤ D) :
    (jacobianNumPoly p₁ q₁ p₂ q₂).totalDegree ≤ 6 * D := by
  unfold jacobianNumPoly
  have hd1 : (MvPolynomial.pderiv 0 p₁ * q₁ - p₁ * MvPolynomial.pderiv 0 q₁).totalDegree ≤ 2 * D := by
    apply le_trans (MvPolynomial.totalDegree_sub _ _)
    apply max_le
    · calc (MvPolynomial.pderiv 0 p₁ * q₁).totalDegree
          ≤ (MvPolynomial.pderiv 0 p₁).totalDegree + q₁.totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ (D - 1) + D := Nat.add_le_add (le_trans (pderiv_totalDegree_le 0 p₁) (Nat.sub_le_sub_right hp₁ 1)) hq₁
        _ ≤ 2 * D := by omega
    · calc (p₁ * MvPolynomial.pderiv 0 q₁).totalDegree
          ≤ p₁.totalDegree + (MvPolynomial.pderiv 0 q₁).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ D + (D - 1) := Nat.add_le_add hp₁ (le_trans (pderiv_totalDegree_le 0 q₁) (Nat.sub_le_sub_right hq₁ 1))
        _ ≤ 2 * D := by omega
  have hd2 : (MvPolynomial.pderiv 1 p₂ * q₂ - p₂ * MvPolynomial.pderiv 1 q₂).totalDegree ≤ 2 * D := by
    apply le_trans (MvPolynomial.totalDegree_sub _ _)
    apply max_le
    · calc (MvPolynomial.pderiv 1 p₂ * q₂).totalDegree
          ≤ (MvPolynomial.pderiv 1 p₂).totalDegree + q₂.totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ (D - 1) + D := Nat.add_le_add (le_trans (pderiv_totalDegree_le 1 p₂) (Nat.sub_le_sub_right hp₂ 1)) hq₂
        _ ≤ 2 * D := by omega
    · calc (p₂ * MvPolynomial.pderiv 1 q₂).totalDegree
          ≤ p₂.totalDegree + (MvPolynomial.pderiv 1 q₂).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ D + (D - 1) := Nat.add_le_add hp₂ (le_trans (pderiv_totalDegree_le 1 q₂) (Nat.sub_le_sub_right hq₂ 1))
        _ ≤ 2 * D := by omega
  have hd3 : (MvPolynomial.pderiv 1 p₁ * q₁ - p₁ * MvPolynomial.pderiv 1 q₁).totalDegree ≤ 2 * D := by
    apply le_trans (MvPolynomial.totalDegree_sub _ _)
    apply max_le
    · calc (MvPolynomial.pderiv 1 p₁ * q₁).totalDegree
          ≤ (MvPolynomial.pderiv 1 p₁).totalDegree + q₁.totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ (D - 1) + D := Nat.add_le_add (le_trans (pderiv_totalDegree_le 1 p₁) (Nat.sub_le_sub_right hp₁ 1)) hq₁
        _ ≤ 2 * D := by omega
    · calc (p₁ * MvPolynomial.pderiv 1 q₁).totalDegree
          ≤ p₁.totalDegree + (MvPolynomial.pderiv 1 q₁).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ D + (D - 1) := Nat.add_le_add hp₁ (le_trans (pderiv_totalDegree_le 1 q₁) (Nat.sub_le_sub_right hq₁ 1))
        _ ≤ 2 * D := by omega
  have hd4 : (MvPolynomial.pderiv 0 p₂ * q₂ - p₂ * MvPolynomial.pderiv 0 q₂).totalDegree ≤ 2 * D := by
    apply le_trans (MvPolynomial.totalDegree_sub _ _)
    apply max_le
    · calc (MvPolynomial.pderiv 0 p₂ * q₂).totalDegree
          ≤ (MvPolynomial.pderiv 0 p₂).totalDegree + q₂.totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ (D - 1) + D := Nat.add_le_add (le_trans (pderiv_totalDegree_le 0 p₂) (Nat.sub_le_sub_right hp₂ 1)) hq₂
        _ ≤ 2 * D := by omega
    · calc (p₂ * MvPolynomial.pderiv 0 q₂).totalDegree
          ≤ p₂.totalDegree + (MvPolynomial.pderiv 0 q₂).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ D + (D - 1) := Nat.add_le_add hp₂ (le_trans (pderiv_totalDegree_le 0 q₂) (Nat.sub_le_sub_right hq₂ 1))
        _ ≤ 2 * D := by omega
  have hsub : (((MvPolynomial.pderiv 0 p₁ * q₁ - p₁ * MvPolynomial.pderiv 0 q₁) *
      (MvPolynomial.pderiv 1 p₂ * q₂ - p₂ * MvPolynomial.pderiv 1 q₂) -
    (MvPolynomial.pderiv 1 p₁ * q₁ - p₁ * MvPolynomial.pderiv 1 q₁) *
      (MvPolynomial.pderiv 0 p₂ * q₂ - p₂ * MvPolynomial.pderiv 0 q₂))).totalDegree ≤ 4 * D := by
    apply le_trans (MvPolynomial.totalDegree_sub _ _)
    apply max_le
    · calc _ ≤ _ + _ := MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 * D + 2 * D := Nat.add_le_add hd1 hd2
      _ = 4 * D := by ring
    · calc _ ≤ _ + _ := MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 * D + 2 * D := Nat.add_le_add hd3 hd4
      _ = 4 * D := by ring
  have hq12 : (q₁ * q₂).totalDegree ≤ 2 * D := by
    calc (q₁ * q₂).totalDegree ≤ q₁.totalDegree + q₂.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ D + D := Nat.add_le_add hq₁ hq₂
      _ = 2 * D := by ring
  calc _ ≤ _ + _ := MvPolynomial.totalDegree_mul _ _
    _ ≤ 4 * D + 2 * D := Nat.add_le_add hsub hq12
    _ = 6 * D := by ring

/-- Helper: lifting a sequence of polynomials of degree `≤ D` to `PlanePoly (UltraField 𝒰)`. -/
def liftPolySeq (𝒰 : Ultrafilter ℕ) (D : ℕ) (P : ℕ → PlanePoly ℂ) : PlanePoly (UltraField 𝒰) :=
  ∑ m ∈ monomialsFin2 D,
    MvPolynomial.monomial m (UltraField.mk 𝒰 (fun n => (P n).coeff m))

lemma liftPolySeq_coeff (𝒰 : Ultrafilter ℕ) (D : ℕ) (P : ℕ → PlanePoly ℂ) (m : Fin 2 →₀ ℕ)
    (hP : ∀ n, (P n).totalDegree ≤ D) :
    (liftPolySeq 𝒰 D P).coeff m = UltraField.mk 𝒰 (fun n => (P n).coeff m) := by
  unfold liftPolySeq
  have hsum_coeff : (∑ x ∈ monomialsFin2 D,
      MvPolynomial.monomial x (UltraField.mk 𝒰 (fun n => (P n).coeff x))).coeff m =
      ∑ x ∈ monomialsFin2 D,
        (MvPolynomial.monomial x (UltraField.mk 𝒰 (fun n => (P n).coeff x))).coeff m := by
    classical
    induction (monomialsFin2 D) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, show ((MvPolynomial.monomial a (UltraField.mk 𝒰 fun n => (P n).coeff a)) +
          ∑ x ∈ s, MvPolynomial.monomial x (UltraField.mk 𝒰 fun n => (P n).coeff x)).coeff m =
          (MvPolynomial.monomial a (UltraField.mk 𝒰 fun n => (P n).coeff a)).coeff m +
          (∑ x ∈ s, MvPolynomial.monomial x (UltraField.mk 𝒰 fun n => (P n).coeff x)).coeff m from rfl,
        ih, Finset.sum_insert ha]
  rw [hsum_coeff]
  by_cases hm : m ∈ monomialsFin2 D
  · rw [Finset.sum_eq_single m]
    · rw [MvPolynomial.coeff_monomial]; simp
    · intro m' _ hne; rw [MvPolynomial.coeff_monomial]; simp [hne]
    · intro h; exact absurd hm h
  · have hsum0 : ∑ x ∈ monomialsFin2 D,
        (MvPolynomial.monomial x (UltraField.mk 𝒰 (fun n => (P n).coeff x))).coeff m = 0 := by
      apply Finset.sum_eq_zero
      intro m' hm'
      have hne : m' ≠ m := fun h => hm (h ▸ hm')
      rw [MvPolynomial.coeff_monomial]; simp [hne]
    rw [hsum0]
    have h0 : ∀ n, (P n).coeff m = 0 := fun n => coeff_eq_zero_of_not_mem_monomialsFin2 (hP n) hm
    simp only [h0]
    rfl

private lemma eventually_all_finset {α : Type*} {𝒰 : Ultrafilter α} {s : Finset (Fin 2 →₀ ℕ)}
    {P : (Fin 2 →₀ ℕ) → α → Prop} (h : ∀ m ∈ s, {n : α | P m n} ∈ (𝒰 : Filter α)) :
    (⋂ m ∈ s, {n : α | P m n}) ∈ (𝒰 : Filter α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [𝒰.univ_mem]
  | insert a s ha ih =>
    have h1 : {n : α | P a n} ∈ (𝒰 : Filter α) := h a (Finset.mem_insert_self a s)
    have h2 : (⋂ m ∈ s, {n : α | P m n}) ∈ (𝒰 : Filter α) :=
      ih (fun m hm => h m (Finset.mem_insert_of_mem hm))
    have heq : (⋂ m ∈ insert a s, {n : α | P m n}) =
        {n : α | P a n} ∩ (⋂ m ∈ s, {n : α | P m n}) := by
      ext n; simp
    rw [heq]
    exact 𝒰.inter_mem h1 h2

private lemma eventually_exists_finset {𝒰 : Ultrafilter ℕ} {s : Finset (Fin 2 →₀ ℕ)}
    {P : (Fin 2 →₀ ℕ) → ℕ → Prop}
    (h : (⋃ m ∈ s, {n : ℕ | P m n}) ∈ (𝒰 : Filter ℕ)) :
    ∃ m ∈ s, {n : ℕ | P m n} ∈ (𝒰 : Filter ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at h
    exact absurd h 𝒰.empty_notMem
  | insert a s ha ih =>
    have heq : (⋃ m ∈ insert a s, {n : ℕ | P m n}) =
        {n : ℕ | P a n} ∪ (⋃ m ∈ s, {n : ℕ | P m n}) := by
      ext n; simp
    rw [heq] at h
    rcases (Ultrafilter.union_mem_iff.mp h) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨m, hm, hm_mem⟩ := ih h2
      exact ⟨m, Finset.mem_insert_of_mem hm, hm_mem⟩

lemma liftPolySeq_ne_zero_of_seq_ne_zero (𝒰 : Ultrafilter ℕ) (D : ℕ) (P : ℕ → PlanePoly ℂ)
    (hP : ∀ n, (P n).totalDegree ≤ D) (hne : ∀ n, P n ≠ 0) :
    liftPolySeq 𝒰 D P ≠ 0 := by
  intro h0
  have hmem : {n : ℕ | ∀ m ∈ monomialsFin2 D, (P n).coeff m = 0} ∈ (𝒰 : Filter ℕ) := by
    have hbi : (⋂ m ∈ monomialsFin2 D, {n : ℕ | (P n).coeff m = 0}) ∈ (𝒰 : Filter ℕ) := by
      apply eventually_all_finset
      intro m _
      have hc : (liftPolySeq 𝒰 D P).coeff m = 0 := by rw [h0]; exact poly_coeff_zero m
      rw [liftPolySeq_coeff 𝒰 D P m hP] at hc
      exact (UltraField.mk_eq_zero_iff (𝒰 := 𝒰)).mp hc
    convert hbi using 1
    ext n; simp
  have hemp : {n : ℕ | ∀ m ∈ monomialsFin2 D, (P n).coeff m = 0} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (hne n)
    have hmM : m ∈ monomialsFin2 D := (mem_monomialsFin2_iff).mpr (by
      have := MvPolynomial.le_totalDegree hm; have := hP n; omega)
    exact ⟨m, hmM, MvPolynomial.mem_support_iff.mp hm⟩
  rw [hemp] at hmem
  exact 𝒰.empty_notMem hmem

lemma liftPolySeq_coeff_mul (𝒰 : Ultrafilter ℕ) (D₁ D₂ : ℕ)
    (A B : ℕ → PlanePoly ℂ)
    (hA : ∀ n, (A n).totalDegree ≤ D₁) (hB : ∀ n, (B n).totalDegree ≤ D₂)
    (m : Fin 2 →₀ ℕ) :
    (liftPolySeq 𝒰 D₁ A * liftPolySeq 𝒰 D₂ B).coeff m =
      UltraField.mk 𝒰 (fun n => (A n * B n).coeff m) := by
  rw [MvPolynomial.coeff_mul]
  have hterm : ∀ uv ∈ Finset.HasAntidiagonal.antidiagonal m,
      (liftPolySeq 𝒰 D₁ A).coeff uv.1 * (liftPolySeq 𝒰 D₂ B).coeff uv.2 =
        UltraField.mk 𝒰 (fun n => (A n).coeff uv.1 * (B n).coeff uv.2) := by
    intro uv _
    rw [liftPolySeq_coeff 𝒰 D₁ A uv.1 hA, liftPolySeq_coeff 𝒰 D₂ B uv.2 hB]
    rw [UltraField.mk_mul (𝒰 := 𝒰) (fun n => (A n).coeff uv.1) (fun n => (B n).coeff uv.2)]
    rfl
  rw [Finset.sum_congr rfl hterm]
  rw [UltraField.mk_sum (𝒰 := 𝒰) (Finset.HasAntidiagonal.antidiagonal m) (fun uv n => (A n).coeff uv.1 * (B n).coeff uv.2)]
  congr 1; funext n
  rw [MvPolynomial.coeff_mul]

lemma liftPolySeq_coeff_sub (𝒰 : Ultrafilter ℕ) (D : ℕ)
    (A B : ℕ → PlanePoly ℂ)
    (hA : ∀ n, (A n).totalDegree ≤ D) (hB : ∀ n, (B n).totalDegree ≤ D)
    (m : Fin 2 →₀ ℕ) :
    (liftPolySeq 𝒰 D A - liftPolySeq 𝒰 D B).coeff m =
      UltraField.mk 𝒰 (fun n => (A n - B n).coeff m) := by
  rw [MvPolynomial.coeff_sub, liftPolySeq_coeff 𝒰 D A m hA, liftPolySeq_coeff 𝒰 D B m hB]
  rw [UltraField.mk_sub (𝒰 := 𝒰) (fun n => (A n).coeff m) (fun n => (B n).coeff m)]
  rfl

lemma liftPolySeq_coeff_pderiv (𝒰 : Ultrafilter ℕ) (D : ℕ)
    (A : ℕ → PlanePoly ℂ) (hA : ∀ n, (A n).totalDegree ≤ D)
    (i : Fin 2) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.pderiv i (liftPolySeq 𝒰 D A)).coeff m =
      UltraField.mk 𝒰 (fun n => (MvPolynomial.pderiv i (A n)).coeff m) := by
  rw [pderiv_coeff_eq i (liftPolySeq 𝒰 D A) m, liftPolySeq_coeff 𝒰 D A (m + Finsupp.single i 1) hA]
  have hnat_all : ∀ c : ℕ, (c : UltraField 𝒰) = UltraField.mk 𝒰 (fun _ => (c : ℂ)) := by
    intro c
    induction c with
    | zero =>
      simp only [Nat.cast_zero]
      rfl
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ, ih]
      change UltraField.mk 𝒰 (fun _ => (k : ℂ)) + UltraField.mk 𝒰 (fun _ => (1 : ℂ)) = _
      rw [UltraField.mk_add (𝒰 := 𝒰)]
      apply congr_arg (UltraField.mk 𝒰); funext (_ : ℕ)
      rfl
  rw [hnat_all (m i + 1), UltraField.mk_mul (𝒰 := 𝒰) (fun _ => ((m i + 1 : ℕ) : ℂ)) (fun n => (A n).coeff (m + Finsupp.single i 1))]
  apply congr_arg (UltraField.mk 𝒰); funext n; rw [pderiv_coeff_eq]; rfl

lemma liftPolySeq_totalDegree_le (𝒰 : Ultrafilter ℕ) (D : ℕ)
    (P : ℕ → PlanePoly ℂ) (hP : ∀ n, (P n).totalDegree ≤ D) :
    (liftPolySeq 𝒰 D P).totalDegree ≤ D := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hc : (liftPolySeq 𝒰 D P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  by_contra hgt
  have hnot : m ∉ monomialsFin2 D := by rw [mem_monomialsFin2_iff]; exact hgt
  have h0 : (liftPolySeq 𝒰 D P).coeff m = 0 := by
    rw [liftPolySeq_coeff 𝒰 D P m hP]
    have h0n : ∀ n, (P n).coeff m = 0 := fun n => coeff_eq_zero_of_not_mem_monomialsFin2 (hP n) hnot
    simp only [h0n]; rfl
  exact hc h0

/-- Canonical ultraproduct of a sequence of plane rational maps of degree `≤ D`. -/
def liftRatMap (𝒰 : Ultrafilter ℕ) (D : ℕ) (f : ℕ → PlaneRatMap ℂ)
    (hf : ∀ n, HasRatDegLe ℂ D (f n)) : PlaneRatMap (UltraField 𝒰) :=
  (ofFrac (liftPolySeq 𝒰 D (fun n => Classical.choose (hf n)))
     (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (hf n)))),
   ofFrac (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf n)))))
     (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf n)))))))

/-- Ultraproduct transfer of dominance (`main.tex`, lines 3540–3545):
given a sequence of dominant plane rational maps `h_n : ℙ²_ℂ ⇢ ℙ²_ℂ` of uniformly bounded degree `≤ D`,
their ultraproduct `h_∞ : ℙ²_K ⇢ ℙ²_K` over `K = UltraField 𝒰` has bounded degree `≤ D`
and is dominant (`jacobian h_∞ ≠ 0`). -/

private lemma choose_q1_ne_zero {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    Classical.choose (Classical.choose_spec h) ≠ 0 := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).1

private lemma choose_q2_ne_zero {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))) ≠ 0 := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.1

private lemma choose_p1_deg {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    (Classical.choose h).totalDegree ≤ D := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.1

private lemma choose_q1_deg {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    (Classical.choose (Classical.choose_spec h)).totalDegree ≤ D := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.2.1

private lemma choose_p2_deg {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    (Classical.choose (Classical.choose_spec (Classical.choose_spec h))).totalDegree ≤ D := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.2.2.1

private lemma choose_q2_deg {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).totalDegree ≤ D := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.2.2.2.1

private lemma choose_f1 {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    f.1 = ofFrac (Classical.choose h) (Classical.choose (Classical.choose_spec h)) := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.2.2.2.2.1

private lemma choose_f2 {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    f.2 = ofFrac (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
      (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))) := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.2.2.2.2.2

theorem ultra_dominant_transfer (𝒰 : Ultrafilter ℕ) {D : ℕ}
    (h : ℕ → PlaneRatMap ℂ)
    (hdeg : ∀ n, HasRatDegLe ℂ D (h n))
    (hdom : ∀ n, jacobian (h n) ≠ 0) :
    ∃ h_inf : PlaneRatMap (UltraField 𝒰),
      HasRatDegLe (UltraField 𝒰) D h_inf ∧
      h_inf = liftRatMap 𝒰 D h hdeg ∧
      jacobian h_inf ≠ 0 := by
  classical
  let p₁ : ℕ → PlanePoly ℂ := fun n => Classical.choose (hdeg n)
  let q₁ : ℕ → PlanePoly ℂ := fun n => Classical.choose (Classical.choose_spec (hdeg n))
  let p₂ : ℕ → PlanePoly ℂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hdeg n)))
  let q₂ : ℕ → PlanePoly ℂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdeg n))))
  have hq₁ : ∀ n, q₁ n ≠ 0 := fun n => choose_q1_ne_zero (hdeg n)
  have hq₂ : ∀ n, q₂ n ≠ 0 := fun n => choose_q2_ne_zero (hdeg n)
  have hp₁d : ∀ n, (p₁ n).totalDegree ≤ D := fun n => choose_p1_deg (hdeg n)
  have hq₁d : ∀ n, (q₁ n).totalDegree ≤ D := fun n => choose_q1_deg (hdeg n)
  have hp₂d : ∀ n, (p₂ n).totalDegree ≤ D := fun n => choose_p2_deg (hdeg n)
  have hq₂d : ∀ n, (q₂ n).totalDegree ≤ D := fun n => choose_q2_deg (hdeg n)
  have hh1 : ∀ n, (h n).1 = ofFrac (p₁ n) (q₁ n) := fun n => choose_f1 (hdeg n)
  have hh2 : ∀ n, (h n).2 = ofFrac (p₂ n) (q₂ n) := fun n => choose_f2 (hdeg n)
  let N := 6 * D
  let M := monomialsFin2 N
  have hM : ∀ n, ∃ m ∈ M, (jacobianNumPoly (p₁ n) (q₁ n) (p₂ n) (q₂ n)).coeff m ≠ 0 := by
    intro n
    have hne : jacobianNumPoly (p₁ n) (q₁ n) (p₂ n) (q₂ n) ≠ 0 := by
      have hdn : jacobian (ofFrac (p₁ n) (q₁ n), ofFrac (p₂ n) (q₂ n)) ≠ 0 := by
        have hpair_n : h n = (ofFrac (p₁ n) (q₁ n), ofFrac (p₂ n) (q₂ n)) :=
          Prod.ext (hh1 n) (hh2 n)
        have h0 : jacobian (h n) ≠ 0 := hdom n
        rwa [hpair_n] at h0
      exact (jacobian_ne_zero_iff_jacobianNumPoly_ne_zero (hq₁ n) (hq₂ n)).mp hdn
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
    have hle := MvPolynomial.le_totalDegree hm
    have hbd := jacobianNumPoly_totalDegree_le (hp₁d n) (hq₁d n) (hp₂d n) (hq₂d n)
    exact ⟨m, (mem_monomialsFin2_iff).mpr (by omega), MvPolynomial.mem_support_iff.mp hm⟩
  have hcover : (⋃ m ∈ M, {n : ℕ | (jacobianNumPoly (p₁ n) (q₁ n) (p₂ n) (q₂ n)).coeff m ≠ 0}) = Set.univ := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨m, hmM, hmne⟩ := hM n
    exact ⟨m, hmM, hmne⟩
  have huniv : (⋃ m ∈ M, {n : ℕ | (jacobianNumPoly (p₁ n) (q₁ n) (p₂ n) (q₂ n)).coeff m ≠ 0}) ∈ (𝒰 : Filter ℕ) := by
    rw [hcover]; exact 𝒰.univ_mem
  obtain ⟨m₀, hm₀M, hm₀_mem⟩ := eventually_exists_finset huniv
  let P₁ := liftPolySeq 𝒰 D p₁
  let Q₁ := liftPolySeq 𝒰 D q₁
  let P₂ := liftPolySeq 𝒰 D p₂
  let Q₂ := liftPolySeq 𝒰 D q₂
  have hQ₁_ne : Q₁ ≠ 0 := liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D q₁ hq₁d hq₁
  have hQ₂_ne : Q₂ ≠ 0 := liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D q₂ hq₂d hq₂
  refine ⟨(ofFrac P₁ Q₁, ofFrac P₂ Q₂),
    ⟨P₁, Q₁, P₂, Q₂, hQ₁_ne, hQ₂_ne,
      liftPolySeq_totalDegree_le 𝒰 D p₁ hp₁d,
      liftPolySeq_totalDegree_le 𝒰 D q₁ hq₁d,
      liftPolySeq_totalDegree_le 𝒰 D p₂ hp₂d,
      liftPolySeq_totalDegree_le 𝒰 D q₂ hq₂d, rfl, rfl⟩, rfl, ?_⟩
  rw [jacobian_ne_zero_iff_jacobianNumPoly_ne_zero hQ₁_ne hQ₂_ne]
  intro h0
  have hc0 : (jacobianNumPoly P₁ Q₁ P₂ Q₂).coeff m₀ = 0 := by rw [h0]; exact poly_coeff_zero m₀
  have hpderiv_lift : ∀ (A : ℕ → PlanePoly ℂ) (i : Fin 2),
      (∀ n, (A n).totalDegree ≤ D) →
      MvPolynomial.pderiv i (liftPolySeq 𝒰 D A) = liftPolySeq 𝒰 D (fun n => MvPolynomial.pderiv i (A n)) := by
    intro A i hA
    apply MvPolynomial.ext; intro m
    rw [liftPolySeq_coeff_pderiv 𝒰 D A hA i m, liftPolySeq_coeff 𝒰 D _ m (fun n =>
      le_trans (pderiv_totalDegree_le i (A n)) (le_trans (Nat.sub_le _ _) (hA n)))]
  have hm₀_deg : m₀.sum (fun _ e => e) ≤ 6 * D := (mem_monomialsFin2_iff).mp hm₀M
  have hmul_coeff : ∀ (A B : ℕ → PlanePoly ℂ) (hA : ∀ n, (A n).totalDegree ≤ D)
      (hB : ∀ n, (B n).totalDegree ≤ D) (uv : Fin 2 →₀ ℕ),
      (liftPolySeq 𝒰 D A * liftPolySeq 𝒰 D B).coeff uv =
        if uv.sum (fun _ e => e) ≤ 2 * D then
          UltraField.mk 𝒰 (fun n => (A n * B n).coeff uv)
        else 0 := by
    intro A B hA hB uv
    split_ifs with hle
    · exact liftPolySeq_coeff_mul 𝒰 D D A B hA hB uv
    · rw [liftPolySeq_coeff_mul 𝒰 D D A B hA hB uv, UltraField.mk_eq_zero_iff]
      exact Filter.Eventually.of_forall fun n =>
        coeff_eq_zero_of_not_mem_monomialsFin2 (N := 2 * D)
          (le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [two_mul]; exact Nat.add_le_add (hA n) (hB n)))
          (by rw [mem_monomialsFin2_iff]; omega)
  have hpair : ∀ (A B C E : ℕ → PlanePoly ℂ) (hA : ∀ n, (A n).totalDegree ≤ D)
      (hB : ∀ n, (B n).totalDegree ≤ D) (hC : ∀ n, (C n).totalDegree ≤ D)
      (hE : ∀ n, (E n).totalDegree ≤ D) (uv : Fin 2 →₀ ℕ),
      (liftPolySeq 𝒰 D A * liftPolySeq 𝒰 D B - liftPolySeq 𝒰 D C * liftPolySeq 𝒰 D E).coeff uv =
        if uv.sum (fun _ e => e) ≤ 2 * D then
          UltraField.mk 𝒰 (fun n => (A n * B n - C n * E n).coeff uv)
        else 0 := by
    intro A B C E hA hB hC hE uv
    rw [MvPolynomial.coeff_sub, hmul_coeff A B hA hB uv, hmul_coeff C E hC hE uv]
    split_ifs with hle
    · rw [UltraField.mk_sub (𝒰 := 𝒰)]
      rfl
    · simp
  have hquad : ∀ (A₁ B₁ C₁ E₁ A₂ B₂ C₂ E₂ : ℕ → PlanePoly ℂ)
      (hA₁ : ∀ n, (A₁ n).totalDegree ≤ D) (hB₁ : ∀ n, (B₁ n).totalDegree ≤ D)
      (hC₁ : ∀ n, (C₁ n).totalDegree ≤ D) (hE₁ : ∀ n, (E₁ n).totalDegree ≤ D)
      (hA₂ : ∀ n, (A₂ n).totalDegree ≤ D) (hB₂ : ∀ n, (B₂ n).totalDegree ≤ D)
      (hC₂ : ∀ n, (C₂ n).totalDegree ≤ D) (hE₂ : ∀ n, (E₂ n).totalDegree ≤ D),
      ((liftPolySeq 𝒰 D A₁ * liftPolySeq 𝒰 D B₁ - liftPolySeq 𝒰 D C₁ * liftPolySeq 𝒰 D E₁) *
       (liftPolySeq 𝒰 D A₂ * liftPolySeq 𝒰 D B₂ - liftPolySeq 𝒰 D C₂ * liftPolySeq 𝒰 D E₂) *
       (Q₁ * Q₂)).coeff m₀ =
      UltraField.mk 𝒰 (fun n =>
        ((A₁ n * B₁ n - C₁ n * E₁ n) * (A₂ n * B₂ n - C₂ n * E₂ n) * (q₁ n * q₂ n)).coeff m₀) := by
    intro A₁ B₁ C₁ E₁ A₂ B₂ C₂ E₂ hA₁ hB₁ hC₁ hE₁ hA₂ hB₂ hC₂ hE₂
    have hinner : ∀ uv ∈ Finset.HasAntidiagonal.antidiagonal m₀,
        ((liftPolySeq 𝒰 D A₁ * liftPolySeq 𝒰 D B₁ - liftPolySeq 𝒰 D C₁ * liftPolySeq 𝒰 D E₁) *
         (liftPolySeq 𝒰 D A₂ * liftPolySeq 𝒰 D B₂ - liftPolySeq 𝒰 D C₂ * liftPolySeq 𝒰 D E₂)).coeff uv.1 *
        (Q₁ * Q₂).coeff uv.2 =
        UltraField.mk 𝒰 (fun n =>
          ((A₁ n * B₁ n - C₁ n * E₁ n) * (A₂ n * B₂ n - C₂ n * E₂ n)).coeff uv.1 * (q₁ n * q₂ n).coeff uv.2) := by
      intro uv _
      dsimp only [Q₁, Q₂]
      rw [MvPolynomial.coeff_mul]
      by_cases h3 : uv.2.sum (fun _ e => e) ≤ 2 * D
      · rw [liftPolySeq_coeff_mul 𝒰 D D q₁ q₂ hq₁d hq₂d uv.2, Finset.sum_mul]
        have hterm : ∀ vw ∈ Finset.HasAntidiagonal.antidiagonal uv.1,
            (liftPolySeq 𝒰 D A₁ * liftPolySeq 𝒰 D B₁ - liftPolySeq 𝒰 D C₁ * liftPolySeq 𝒰 D E₁).coeff vw.1 *
            (liftPolySeq 𝒰 D A₂ * liftPolySeq 𝒰 D B₂ - liftPolySeq 𝒰 D C₂ * liftPolySeq 𝒰 D E₂).coeff vw.2 *
            UltraField.mk 𝒰 (fun n => (q₁ n * q₂ n).coeff uv.2) =
            UltraField.mk 𝒰 (fun n =>
              (A₁ n * B₁ n - C₁ n * E₁ n).coeff vw.1 * (A₂ n * B₂ n - C₂ n * E₂ n).coeff vw.2 * (q₁ n * q₂ n).coeff uv.2) := by
          intro vw _
          rw [hpair A₁ B₁ C₁ E₁ hA₁ hB₁ hC₁ hE₁ vw.1, hpair A₂ B₂ C₂ E₂ hA₂ hB₂ hC₂ hE₂ vw.2]
          by_cases h1 : vw.1.sum (fun _ e => e) ≤ 2 * D
          · by_cases h2 : vw.2.sum (fun _ e => e) ≤ 2 * D
            · simp only [h1, h2, ↓reduceIte]
              rw [UltraField.mk_mul (𝒰 := 𝒰), UltraField.mk_mul (𝒰 := 𝒰)]
              apply congr_arg (UltraField.mk 𝒰); funext n; rfl
            · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
              symm
              rw [show (0 : UltraField 𝒰) = UltraField.mk 𝒰 (fun _ => 0) from rfl]
              apply congr_arg (UltraField.mk 𝒰); funext n
              have hz : (A₂ n * B₂ n - C₂ n * E₂ n).coeff vw.2 = 0 :=
                coeff_eq_zero_of_not_mem_monomialsFin2 (N := 2 * D) (P := A₂ n * B₂ n - C₂ n * E₂ n)
                  (by
                    apply le_trans (MvPolynomial.totalDegree_sub _ _); apply max_le
                    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [two_mul]; exact Nat.add_le_add (hA₂ n) (hB₂ n))
                    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [two_mul]; exact Nat.add_le_add (hC₂ n) (hE₂ n)))
                  (by rw [mem_monomialsFin2_iff]; omega)
              rw [hz, mul_zero, zero_mul]
          · simp only [h1, ↓reduceIte, zero_mul]
            symm
            rw [show (0 : UltraField 𝒰) = UltraField.mk 𝒰 (fun _ => 0) from rfl]
            apply congr_arg (UltraField.mk 𝒰); funext n
            have hz : (A₁ n * B₁ n - C₁ n * E₁ n).coeff vw.1 = 0 :=
              coeff_eq_zero_of_not_mem_monomialsFin2 (N := 2 * D) (P := A₁ n * B₁ n - C₁ n * E₁ n)
                (by
                  apply le_trans (MvPolynomial.totalDegree_sub _ _); apply max_le
                  · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [two_mul]; exact Nat.add_le_add (hA₁ n) (hB₁ n))
                  · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [two_mul]; exact Nat.add_le_add (hC₁ n) (hE₁ n)))
                (by rw [mem_monomialsFin2_iff]; omega)
            rw [hz, zero_mul, zero_mul]
        rw [Finset.sum_congr rfl hterm]
        symm
        rw [UltraField.mk_sum (𝒰 := 𝒰) (Finset.HasAntidiagonal.antidiagonal uv.1)
          (fun vw n => (A₁ n * B₁ n - C₁ n * E₁ n).coeff vw.1 * (A₂ n * B₂ n - C₂ n * E₂ n).coeff vw.2 * (q₁ n * q₂ n).coeff uv.2)]
        apply congr_arg (UltraField.mk 𝒰); funext n
        rw [MvPolynomial.coeff_mul, Finset.sum_mul]
      · have hz : (liftPolySeq 𝒰 D q₁ * liftPolySeq 𝒰 D q₂).coeff uv.2 = 0 :=
          coeff_eq_zero_of_not_mem_monomialsFin2 (N := 2 * D)
            (le_trans (MvPolynomial.totalDegree_mul _ _)
              (by rw [two_mul]; exact Nat.add_le_add (liftPolySeq_totalDegree_le 𝒰 D q₁ hq₁d) (liftPolySeq_totalDegree_le 𝒰 D q₂ hq₂d)))
            (by rw [mem_monomialsFin2_iff]; omega)
        rw [hz, mul_zero]
        symm
        rw [show (0 : UltraField 𝒰) = UltraField.mk 𝒰 (fun _ => 0) from rfl]
        apply congr_arg (UltraField.mk 𝒰); funext n
        have hz' : (q₁ n * q₂ n).coeff uv.2 = 0 :=
          coeff_eq_zero_of_not_mem_monomialsFin2 (N := 2 * D) (P := q₁ n * q₂ n)
            (by rw [two_mul]; exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hq₁d n) (hq₂d n)))
            (by rw [mem_monomialsFin2_iff]; omega)
        simp [MvPolynomial.coeff_mul, hz']
    rw [MvPolynomial.coeff_mul, Finset.sum_congr rfl hinner]
    symm
    rw [UltraField.mk_sum (𝒰 := 𝒰) (Finset.HasAntidiagonal.antidiagonal m₀)
      (fun uv n => ((A₁ n * B₁ n - C₁ n * E₁ n) * (A₂ n * B₂ n - C₂ n * E₂ n)).coeff uv.1 * (q₁ n * q₂ n).coeff uv.2)]
    apply congr_arg (UltraField.mk 𝒰); funext n
    rw [MvPolynomial.coeff_mul]
  have hcoeff_eq : (jacobianNumPoly P₁ Q₁ P₂ Q₂).coeff m₀ =
      UltraField.mk 𝒰 (fun n => (jacobianNumPoly (p₁ n) (q₁ n) (p₂ n) (q₂ n)).coeff m₀) := by
    conv_lhs => unfold jacobianNumPoly
    rw [sub_mul, MvPolynomial.coeff_sub]
    rw [hpderiv_lift p₁ 0 hp₁d, hpderiv_lift q₁ 0 hq₁d,
      hpderiv_lift p₁ 1 hp₁d, hpderiv_lift q₁ 1 hq₁d,
      hpderiv_lift p₂ 0 hp₂d, hpderiv_lift q₂ 0 hq₂d,
      hpderiv_lift p₂ 1 hp₂d, hpderiv_lift q₂ 1 hq₂d]
    rw [hquad _ _ _ _ _ _ _ _
      (fun n => le_trans (pderiv_totalDegree_le 0 (p₁ n)) (le_trans (Nat.sub_le _ _) (hp₁d n))) hq₁d
      hp₁d (fun n => le_trans (pderiv_totalDegree_le 0 (q₁ n)) (le_trans (Nat.sub_le _ _) (hq₁d n)))
      (fun n => le_trans (pderiv_totalDegree_le 1 (p₂ n)) (le_trans (Nat.sub_le _ _) (hp₂d n))) hq₂d
      hp₂d (fun n => le_trans (pderiv_totalDegree_le 1 (q₂ n)) (le_trans (Nat.sub_le _ _) (hq₂d n)))]
    rw [hquad _ _ _ _ _ _ _ _
      (fun n => le_trans (pderiv_totalDegree_le 1 (p₁ n)) (le_trans (Nat.sub_le _ _) (hp₁d n))) hq₁d
      hp₁d (fun n => le_trans (pderiv_totalDegree_le 1 (q₁ n)) (le_trans (Nat.sub_le _ _) (hq₁d n)))
      (fun n => le_trans (pderiv_totalDegree_le 0 (p₂ n)) (le_trans (Nat.sub_le _ _) (hp₂d n))) hq₂d
      hp₂d (fun n => le_trans (pderiv_totalDegree_le 0 (q₂ n)) (le_trans (Nat.sub_le _ _) (hq₂d n)))]
    have hjn : ∀ (a₁ b₁ c₁ d₁ : PlanePoly ℂ),
        (jacobianNumPoly a₁ b₁ c₁ d₁).coeff m₀ =
          (((MvPolynomial.pderiv 0 a₁ * b₁ - a₁ * MvPolynomial.pderiv 0 b₁) *
            (MvPolynomial.pderiv 1 c₁ * d₁ - c₁ * MvPolynomial.pderiv 1 d₁) * (b₁ * d₁)).coeff m₀ -
          ((MvPolynomial.pderiv 1 a₁ * b₁ - a₁ * MvPolynomial.pderiv 1 b₁) *
            (MvPolynomial.pderiv 0 c₁ * d₁ - c₁ * MvPolynomial.pderiv 0 d₁) * (b₁ * d₁)).coeff m₀) := by
      intro a₁ b₁ c₁ d₁
      unfold jacobianNumPoly
      rw [sub_mul, MvPolynomial.coeff_sub]
    rw [UltraField.mk_sub (𝒰 := 𝒰)]
    apply congr_arg (UltraField.mk 𝒰); funext n
    rw [hjn]
  rw [hcoeff_eq] at hc0
  have hzero_mem : {n : ℕ | (jacobianNumPoly (p₁ n) (q₁ n) (p₂ n) (q₂ n)).coeff m₀ = 0} ∈ (𝒰 : Filter ℕ) :=
    (UltraField.mk_eq_zero_iff (𝒰 := 𝒰)).mp hc0
  have hinter := 𝒰.inter_sets hzero_mem hm₀_mem
  have hsub : {n : ℕ | (jacobianNumPoly (p₁ n) (q₁ n) (p₂ n) (q₂ n)).coeff m₀ = 0} ∩
      {n : ℕ | (jacobianNumPoly (p₁ n) (q₁ n) (p₂ n) (q₂ n)).coeff m₀ ≠ 0} ⊆ ∅ := by
    intro n ⟨h1, h2⟩; exact absurd h1 h2
  rw [Set.subset_empty_iff.mp hsub] at hinter
  exact 𝒰.empty_notMem hinter

end PlaneRatMaps


/-! ### Part 3: Ultraproduct of bounded-degree finite subgroups of `Bir(ℙ²_ℂ)` and `χ_n` -/

noncomputable section UltraGroup

/-- Identity rational map `(x₀, x₁)` of `ℙ²_k`. -/
def planeId (k : Type*) [Field k] : PlaneRatMap k :=
  (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.X 1))

lemma jacobian_planeId (k : Type*) [Field k] : jacobian (planeId k) = 1 := by
  have hx0 : pderivFunc (0 : Fin 2) (toFunc (MvPolynomial.X 0 : PlanePoly k)) = 1 := by
    have : toFunc (MvPolynomial.X 0 : PlanePoly k) = ofFrac (MvPolynomial.X 0 : PlanePoly k) 1 :=
      (ofFrac_div_one _).symm
    rw [this, pderivFunc_ofFrac (0 : Fin 2) one_ne_zero]; simp [ofFrac, toFunc_one]
  have hx1 : pderivFunc (1 : Fin 2) (toFunc (MvPolynomial.X 0 : PlanePoly k)) = 0 := by
    have : toFunc (MvPolynomial.X 0 : PlanePoly k) = ofFrac (MvPolynomial.X 0 : PlanePoly k) 1 :=
      (ofFrac_div_one _).symm
    rw [this, pderivFunc_ofFrac (1 : Fin 2) one_ne_zero]; simp [MvPolynomial.pderiv_X, ofFrac, toFunc_zero]
  have hy0 : pderivFunc (0 : Fin 2) (toFunc (MvPolynomial.X 1 : PlanePoly k)) = 0 := by
    have : toFunc (MvPolynomial.X 1 : PlanePoly k) = ofFrac (MvPolynomial.X 1 : PlanePoly k) 1 :=
      (ofFrac_div_one _).symm
    rw [this, pderivFunc_ofFrac (0 : Fin 2) one_ne_zero]; simp [MvPolynomial.pderiv_X, ofFrac, toFunc_zero]
  have hy1 : pderivFunc (1 : Fin 2) (toFunc (MvPolynomial.X 1 : PlanePoly k)) = 1 := by
    have : toFunc (MvPolynomial.X 1 : PlanePoly k) = ofFrac (MvPolynomial.X 1 : PlanePoly k) 1 :=
      (ofFrac_div_one _).symm
    rw [this, pderivFunc_ofFrac (1 : Fin 2) one_ne_zero]; simp [ofFrac, toFunc_one]
  unfold jacobian planeId
  rw [hx0, hx1, hy0, hy1]; ring

lemma jacobian_planeId_ne_zero (k : Type*) [Field k] : jacobian (planeId k) ≠ 0 := by
  rw [jacobian_planeId]; exact one_ne_zero

lemma aevalRat_planeId {k : Type*} [Field k] (P : PlanePoly k) :
    aevalRat (planeId k) P = toFunc P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aevalRat_C, toFunc_C]
  | add p q hp hq => rw [map_add, toFunc_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, toFunc_mul, hp]
    congr 1
    fin_cases i
    · exact aevalRat_X0 (planeId k)
    · exact aevalRat_X1 (planeId k)

lemma ratComp_planeId_left {k : Type*} [Field k] [CharZero k] (f : PlaneRatMap k) :
    ratComp f (planeId k) (jacobian_planeId_ne_zero k) = f := by
  apply Prod.ext
  · change ratPullback (planeId k) (jacobian_planeId_ne_zero k) f.1 = f.1
    obtain ⟨P, Q, hQ, hf1⟩ := planeFunc_eq_div f.1
    rw [hf1, ← ofFrac, ratPullback_ofFrac _ _ P Q hQ, aevalRat_planeId, aevalRat_planeId, ofFrac]
  · change ratPullback (planeId k) (jacobian_planeId_ne_zero k) f.2 = f.2
    obtain ⟨P, Q, hQ, hf2⟩ := planeFunc_eq_div f.2
    rw [hf2, ← ofFrac, ratPullback_ofFrac _ _ P Q hQ, aevalRat_planeId, aevalRat_planeId, ofFrac]

lemma ratComp_planeId_right {k : Type*} [Field k] [CharZero k]
    (f : PlaneRatMap k) (hf : jacobian f ≠ 0) :
    ratComp (planeId k) f hf = f := by
  apply Prod.ext
  · change ratPullback f hf (toFunc (MvPolynomial.X 0)) = f.1
    rw [ratPullback_toFunc, aevalRat_X0]
  · change ratPullback f hf (toFunc (MvPolynomial.X 1)) = f.2
    rw [ratPullback_toFunc, aevalRat_X1]

lemma ratPullback_ratComp {k : Type*} [Field k] [CharZero k]
    {f g : PlaneRatMap k} (hf : jacobian f ≠ 0) (hg : jacobian g ≠ 0) (u : PlaneFunc k) :
    ratPullback g hg (ratPullback f hf u) = ratPullback (ratComp f g hg) (jacobian_ratComp_ne_zero hg hf) u := by
  obtain ⟨P, Q, hQ, hu⟩ := planeFunc_eq_div u
  have hof : ofFrac P Q = toFunc P / toFunc Q := rfl
  have hP : ∀ R : PlanePoly k, ratPullback g hg (aevalRat f R) = aevalRat (ratComp f g hg) R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a =>
      rw [aevalRat_C, aevalRat_C,
        show algebraMap k (PlaneFunc k) a = toFunc (MvPolynomial.C a) from rfl,
        ratPullback_toFunc, aevalRat_C, toFunc_C]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      fin_cases i
      · dsimp; rw [aevalRat_X0, aevalRat_X0]; rfl
      · dsimp; rw [aevalRat_X1, aevalRat_X1]; rfl
  rw [hu]
  conv_lhs => rw [← hof]
  conv_rhs => rw [← hof]
  rw [ratPullback_ofFrac f hf P Q hQ,
    ratPullback_ofFrac (ratComp f g hg) (jacobian_ratComp_ne_zero hg hf) P Q hQ,
    map_div₀, hP P, hP Q]

/-- Diagram-order associativity: `ratComp (ratComp f g) h = ratComp f (ratComp g h)`
(representing function composition `h ∘ (g ∘ f) = (h ∘ g) ∘ f`). -/
lemma ratComp_assoc {k : Type*} [Field k] [CharZero k]
    (f g h : PlaneRatMap k) (hg : jacobian g ≠ 0) (hh : jacobian h ≠ 0) :
    ratComp (ratComp f g hg) h hh =
      ratComp f (ratComp g h hh) (jacobian_ratComp_ne_zero hh hg) := by
  apply Prod.ext
  · exact ratPullback_ratComp hg hh f.1
  · exact ratPullback_ratComp hg hh f.2

/-- Two dominant plane rational maps are birational inverses of each other. -/
def IsBirationalInv {k : Type*} [Field k] [CharZero k] (f g : PlaneRatMap k) : Prop :=
  ∃ (hf : jacobian f ≠ 0) (hg : jacobian g ≠ 0),
    ratComp g f hf = planeId k ∧ ratComp f g hg = planeId k

lemma isBirationalInv_planeId (k : Type*) [Field k] [CharZero k] :
    IsBirationalInv (planeId k) (planeId k) :=
  ⟨jacobian_planeId_ne_zero k, jacobian_planeId_ne_zero k,
    ratComp_planeId_right (planeId k) (jacobian_planeId_ne_zero k),
    ratComp_planeId_right (planeId k) (jacobian_planeId_ne_zero k)⟩

lemma isBirationalInv_symm {k : Type*} [Field k] [CharZero k] {f g : PlaneRatMap k}
    (h : IsBirationalInv f g) : IsBirationalInv g f := by
  obtain ⟨hf, hg, h1, h2⟩ := h
  exact ⟨hg, hf, h2, h1⟩

lemma ratComp_congr_left {k : Type*} [Field k] [CharZero k] {f₁ f₂ g : PlaneRatMap k}
    (hg : jacobian g ≠ 0) (heq : f₁ = f₂) :
    ratComp f₁ g hg = ratComp f₂ g hg := by
  subst heq; rfl

lemma ratComp_congr_right {k : Type*} [Field k] [CharZero k] {f g₁ g₂ : PlaneRatMap k}
    (h₁ : jacobian g₁ ≠ 0) (h₂ : jacobian g₂ ≠ 0) (heq : g₁ = g₂) :
    ratComp f g₁ h₁ = ratComp f g₂ h₂ := by
  subst heq; rfl

lemma ratComp_left_cancel {k : Type*} [Field k] [CharZero k]
    {φ ψ f g : PlaneRatMap k} (hφ : jacobian φ ≠ 0) (_hψ : jacobian ψ ≠ 0)
    (hinv : ratComp ψ φ hφ = planeId k)
    (hf : jacobian f ≠ 0) (hg : jacobian g ≠ 0)
    (heq : ratComp φ f hf = ratComp φ g hg) : f = g := by
  have h1 : ratComp ψ (ratComp φ f hf) (jacobian_ratComp_ne_zero hf hφ) = f := by
    calc ratComp ψ (ratComp φ f hf) (jacobian_ratComp_ne_zero hf hφ)
        = ratComp (ratComp ψ φ hφ) f hf := (ratComp_assoc ψ φ f hφ hf).symm
      _ = ratComp (planeId k) f hf := ratComp_congr_left hf hinv
      _ = f := ratComp_planeId_right f hf
  have h2 : ratComp ψ (ratComp φ g hg) (jacobian_ratComp_ne_zero hg hφ) = g := by
    calc ratComp ψ (ratComp φ g hg) (jacobian_ratComp_ne_zero hg hφ)
        = ratComp (ratComp ψ φ hφ) g hg := (ratComp_assoc ψ φ g hφ hg).symm
      _ = ratComp (planeId k) g hg := ratComp_congr_left hg hinv
      _ = g := ratComp_planeId_right g hg
  rw [← h1, ← h2]
  exact ratComp_congr_right (jacobian_ratComp_ne_zero hf hφ) (jacobian_ratComp_ne_zero hg hφ) heq

/-- Given birational inverse `ψ ∘ φ = id` (in diagram order `ratComp ψ φ = id`, `ratComp φ ψ = id`)
and `ratComp φ h₁ = ratComp h₂ φ` (i.e. `h₁(φ) = φ(h₂)`), we recover `h₂ = ratComp (ratComp ψ h₁) φ`
(i.e. `h₂ = φ⁻¹ ∘ h₁ ∘ φ`). -/
lemma ratComp_eq_of_birat_conj {k : Type*} [Field k] [CharZero k]
    {φ ψ h₁ h₂ : PlaneRatMap k} (hφ : jacobian φ ≠ 0) (hψ : jacobian ψ ≠ 0)
    (hψφ : ratComp ψ φ hφ = planeId k) (hφψ : ratComp φ ψ hψ = planeId k)
    (hh₁ : jacobian h₁ ≠ 0) (hh₂ : jacobian h₂ ≠ 0)
    (hconj : ratComp h₁ φ hφ = ratComp φ h₂ hh₂) :
    h₂ = ratComp (ratComp ψ h₁ hh₁) φ hφ := by
  have hψh₁ : jacobian (ratComp ψ h₁ hh₁) ≠ 0 := jacobian_ratComp_ne_zero hh₁ hψ
  have hψh₁φ : jacobian (ratComp (ratComp ψ h₁ hh₁) φ hφ) ≠ 0 := jacobian_ratComp_ne_zero hφ hψh₁
  refine ratComp_left_cancel hφ hψ hψφ hh₂ hψh₁φ ?_
  have h1 : ratComp φ (ratComp (ratComp ψ h₁ hh₁) φ hφ) hψh₁φ =
      ratComp (ratComp φ (ratComp ψ h₁ hh₁) hψh₁) φ hφ :=
    (ratComp_assoc φ (ratComp ψ h₁ hh₁) φ hψh₁ hφ).symm
  rw [h1]
  have h2 : ratComp φ (ratComp ψ h₁ hh₁) hψh₁ = h₁ := by
    calc ratComp φ (ratComp ψ h₁ hh₁) hψh₁
        = ratComp (ratComp φ ψ hψ) h₁ hh₁ := (ratComp_assoc φ ψ h₁ hψ hh₁).symm
      _ = ratComp (planeId k) h₁ hh₁ := ratComp_congr_left hh₁ hφψ
      _ = h₁ := ratComp_planeId_right h₁ hh₁
  rw [ratComp_congr_left hφ h2]
  exact hconj.symm
/-! #### Explicit bounded-degree polynomial composition `aevalRat` -/

lemma toFunc_sum {k : Type*} [Field k] {ι : Type*} (t : Finset ι) (F : ι → PlanePoly k) :
    toFunc (∑ i ∈ t, F i) = ∑ i ∈ t, toFunc (F i) :=
  map_sum (algebraMap (PlanePoly k) (PlaneFunc k)) F t

/-- Common denominator `s₁ ^ D₁ * s₂ ^ D₁` for substituting `(r₁/s₁, r₂/s₂)` into a polynomial of degree `≤ D₁`. -/
def compPolyDen {k : Type*} [CommRing k] (D₁ : ℕ) (s₁ s₂ : PlanePoly k) : PlanePoly k :=
  s₁ ^ D₁ * s₂ ^ D₁

/-- Cleared numerator for substituting `(r₁/s₁, r₂/s₂)` into `P` of degree `≤ D₁`. -/
def compPolyNum {k : Type*} [CommRing k] (D₁ : ℕ) (P r₁ s₁ r₂ s₂ : PlanePoly k) : PlanePoly k :=
  ∑ m ∈ monomialsFin2 D₁,
    MvPolynomial.C (P.coeff m) * r₁ ^ (m 0) * r₂ ^ (m 1) * s₁ ^ (D₁ - m 0) * s₂ ^ (D₁ - m 1)

lemma compPolyDen_totalDegree_le {k : Type*} [CommRing k] {D₁ D₂ : ℕ} {s₁ s₂ : PlanePoly k}
    (hs₁ : s₁.totalDegree ≤ D₂) (hs₂ : s₂.totalDegree ≤ D₂) :
    (compPolyDen D₁ s₁ s₂).totalDegree ≤ 2 * D₁ * D₂ := by
  unfold compPolyDen
  calc (s₁ ^ D₁ * s₂ ^ D₁).totalDegree
      ≤ (s₁ ^ D₁).totalDegree + (s₂ ^ D₁).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ D₁ * s₁.totalDegree + D₁ * s₂.totalDegree :=
        Nat.add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)
    _ ≤ D₁ * D₂ + D₁ * D₂ := Nat.add_le_add (Nat.mul_le_mul_left _ hs₁) (Nat.mul_le_mul_left _ hs₂)
    _ = 2 * D₁ * D₂ := by ring

lemma compPolyNum_totalDegree_le {k : Type*} [CommRing k] {D₁ D₂ : ℕ}
    {P r₁ s₁ r₂ s₂ : PlanePoly k}
    (hr₁ : r₁.totalDegree ≤ D₂) (hs₁ : s₁.totalDegree ≤ D₂)
    (hr₂ : r₂.totalDegree ≤ D₂) (hs₂ : s₂.totalDegree ≤ D₂) :
    (compPolyNum D₁ P r₁ s₁ r₂ s₂).totalDegree ≤ 2 * D₁ * D₂ := by
  unfold compPolyNum
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro m hm
  have hm_deg : m 0 + m 1 ≤ D₁ := by
    have := (mem_monomialsFin2_iff).mp hm; rw [← sum_fin2]; exact this
  have h1 : (MvPolynomial.C (P.coeff m) : PlanePoly k).totalDegree ≤ 0 := by
    rw [MvPolynomial.totalDegree_C]
  have h2 : (r₁ ^ (m 0)).totalDegree ≤ m 0 * D₂ :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hr₁)
  have h3 : (r₂ ^ (m 1)).totalDegree ≤ m 1 * D₂ :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hr₂)
  have h4 : (s₁ ^ (D₁ - m 0)).totalDegree ≤ (D₁ - m 0) * D₂ :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hs₁)
  have h5 : (s₂ ^ (D₁ - m 1)).totalDegree ≤ (D₁ - m 1) * D₂ :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hs₂)
  have t1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff m) * r₁ ^ (m 0) * r₂ ^ (m 1) * s₁ ^ (D₁ - m 0)) (s₂ ^ (D₁ - m 1))
  have t2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff m) * r₁ ^ (m 0) * r₂ ^ (m 1)) (s₁ ^ (D₁ - m 0))
  have t3 := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff m) * r₁ ^ (m 0)) (r₂ ^ (m 1))
  have t4 := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff m)) (r₁ ^ (m 0))
  have hm_add : (D₁ - m 0) + (D₁ - m 1) + m 0 + m 1 = 2 * D₁ := by omega
  calc _ ≤ (MvPolynomial.C (P.coeff m) * r₁ ^ (m 0) * r₂ ^ (m 1) * s₁ ^ (D₁ - m 0)).totalDegree +
        (s₂ ^ (D₁ - m 1)).totalDegree := t1
    _ ≤ ((MvPolynomial.C (P.coeff m) * r₁ ^ (m 0) * r₂ ^ (m 1)).totalDegree + (s₁ ^ (D₁ - m 0)).totalDegree) +
        (s₂ ^ (D₁ - m 1)).totalDegree := Nat.add_le_add_right t2 _
    _ ≤ (((MvPolynomial.C (P.coeff m) * r₁ ^ (m 0)).totalDegree + (r₂ ^ (m 1)).totalDegree) + (s₁ ^ (D₁ - m 0)).totalDegree) +
        (s₂ ^ (D₁ - m 1)).totalDegree := Nat.add_le_add_right (Nat.add_le_add_right t3 _) _
    _ ≤ ((((MvPolynomial.C (P.coeff m)).totalDegree + (r₁ ^ (m 0)).totalDegree) + (r₂ ^ (m 1)).totalDegree) + (s₁ ^ (D₁ - m 0)).totalDegree) +
        (s₂ ^ (D₁ - m 1)).totalDegree := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right t4 _) _) _
    _ ≤ (((0 + m 0 * D₂) + m 1 * D₂) + (D₁ - m 0) * D₂) + (D₁ - m 1) * D₂ := by omega
    _ = ((D₁ - m 0) + (D₁ - m 1) + m 0 + m 1) * D₂ := by ring
    _ = 2 * D₁ * D₂ := by rw [hm_add]

lemma aevalRat_ofFrac_eq_compPoly {k : Type*} [Field k] {D₁ : ℕ}
    {P r₁ s₁ r₂ s₂ : PlanePoly k} (hP : P.totalDegree ≤ D₁) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    aevalRat (ofFrac r₁ s₁, ofFrac r₂ s₂) P =
      ofFrac (compPolyNum D₁ P r₁ s₁ r₂ s₂) (compPolyDen D₁ s₁ s₂) := by
  have hP_eq : P = ∑ m ∈ monomialsFin2 D₁, MvPolynomial.monomial m (P.coeff m) := by
    conv_lhs => rw [P.as_sum]
    apply Finset.sum_subset
    · intro m hm
      have hle := MvPolynomial.le_totalDegree hm
      exact (mem_monomialsFin2_iff).mpr (hle.trans hP)
    · intro m _ hm
      exact MvPolynomial.monomial_eq_zero.mpr (MvPolynomial.notMem_support_iff.mp hm)
  have haeval_sum : aevalRat (ofFrac r₁ s₁, ofFrac r₂ s₂) P =
      ∑ m ∈ monomialsFin2 D₁,
        algebraMap k (PlaneFunc k) (P.coeff m) *
          (ofFrac r₁ s₁) ^ (m 0) * (ofFrac r₂ s₂) ^ (m 1) := by
    conv_lhs => rw [hP_eq]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [aevalRat, MvPolynomial.aeval_monomial, mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [ratTuple]
  rw [haeval_sum]
  have hs₁' : toFunc s₁ ≠ 0 := toFunc_ne_zero_iff.mpr hs₁
  have hs₂' : toFunc s₂ ≠ 0 := toFunc_ne_zero_iff.mpr hs₂
  unfold ofFrac compPolyNum
  rw [toFunc_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_deg : m 0 + m 1 ≤ D₁ := by
    have := (mem_monomialsFin2_iff).mp hm; rw [← sum_fin2]; exact this
  unfold compPolyDen
  simp only [toFunc_mul, toFunc_pow]
  rw [div_pow, div_pow]
  have hs1m : toFunc s₁ ^ m 0 * toFunc s₁ ^ (D₁ - m 0) = toFunc s₁ ^ D₁ := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hs2m : toFunc s₂ ^ m 1 * toFunc s₂ ^ (D₁ - m 1) = toFunc s₂ ^ D₁ := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hne_prod : toFunc s₁ ^ m 0 * toFunc s₂ ^ m 1 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hs₁') (pow_ne_zero _ hs₂')
  have hne_rem : toFunc s₁ ^ (D₁ - m 0) * toFunc s₂ ^ (D₁ - m 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hs₁') (pow_ne_zero _ hs₂')
  calc algebraMap k (PlaneFunc k) (P.coeff m) * (toFunc r₁ ^ m 0 / toFunc s₁ ^ m 0) *
        (toFunc r₂ ^ m 1 / toFunc s₂ ^ m 1)
      = (algebraMap k (PlaneFunc k) (P.coeff m) * (toFunc r₁ ^ m 0 * toFunc r₂ ^ m 1)) /
          (toFunc s₁ ^ m 0 * toFunc s₂ ^ m 1) := by
        field_simp [hne_prod]
    _ = (algebraMap k (PlaneFunc k) (P.coeff m) * (toFunc r₁ ^ m 0 * toFunc r₂ ^ m 1) *
          (toFunc s₁ ^ (D₁ - m 0) * toFunc s₂ ^ (D₁ - m 1))) /
          (toFunc s₁ ^ m 0 * toFunc s₂ ^ m 1 *
            (toFunc s₁ ^ (D₁ - m 0) * toFunc s₂ ^ (D₁ - m 1))) := by
        symm
        exact mul_div_mul_right _ _ hne_rem
    _ = toFunc (MvPolynomial.C (P.coeff m) * r₁ ^ m 0 * r₂ ^ m 1 * s₁ ^ (D₁ - m 0) * s₂ ^ (D₁ - m 1)) /
          (toFunc s₁ ^ D₁ * toFunc s₂ ^ D₁) := by
        have hden_ne : toFunc s₁ ^ m 0 * toFunc s₂ ^ m 1 *
            (toFunc s₁ ^ (D₁ - m 0) * toFunc s₂ ^ (D₁ - m 1)) ≠ 0 := mul_ne_zero hne_prod hne_rem
        have hden_ne' : toFunc s₁ ^ D₁ * toFunc s₂ ^ D₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ hs₁') (pow_ne_zero _ hs₂')
        rw [div_eq_div_iff hden_ne hden_ne']
        have hnum : toFunc (MvPolynomial.C (P.coeff m) * r₁ ^ m 0 * r₂ ^ m 1 * s₁ ^ (D₁ - m 0) * s₂ ^ (D₁ - m 1)) =
            algebraMap k (PlaneFunc k) (P.coeff m) * (toFunc r₁ ^ m 0 * toFunc r₂ ^ m 1) *
              (toFunc s₁ ^ (D₁ - m 0) * toFunc s₂ ^ (D₁ - m 1)) := by
          rw [toFunc_mul, toFunc_mul, toFunc_mul, toFunc_mul, toFunc_pow, toFunc_pow, toFunc_pow, toFunc_pow, toFunc_C]
          ring
        have hd1 : toFunc s₁ ^ m 0 * toFunc s₂ ^ m 1 * (toFunc s₁ ^ (D₁ - m 0) * toFunc s₂ ^ (D₁ - m 1)) =
            toFunc s₁ ^ D₁ * toFunc s₂ ^ D₁ := by
          calc toFunc s₁ ^ m 0 * toFunc s₂ ^ m 1 * (toFunc s₁ ^ (D₁ - m 0) * toFunc s₂ ^ (D₁ - m 1))
              = (toFunc s₁ ^ m 0 * toFunc s₁ ^ (D₁ - m 0)) * (toFunc s₂ ^ m 1 * toFunc s₂ ^ (D₁ - m 1)) := by ring
            _ = toFunc s₁ ^ D₁ * toFunc s₂ ^ D₁ := by rw [hs1m, hs2m]
        rw [hnum, hd1]
  simp only [toFunc_mul, toFunc_pow, toFunc_C, mul_assoc]

lemma hasRatDegLe_ratComp {k : Type*} [Field k] [CharZero k] {D₁ D₂ : ℕ}
    {f g : PlaneRatMap k} (hf : HasRatDegLe k D₁ f) (hg : HasRatDegLe k D₂ g) (hgJ : jacobian g ≠ 0) :
    HasRatDegLe k (2 * D₁ * D₂) (ratComp f g hgJ) := by
  obtain ⟨p₁, q₁, p₂, q₂, hq₁, hq₂, hp₁d, hq₁d, hp₂d, hq₂d, hf1, hf2⟩ := hf
  obtain ⟨r₁, s₁, r₂, s₂, hs₁, hs₂, hr₁d, hs₁d, hr₂d, hs₂d, hg1, hg2⟩ := hg
  have hg_pair : g = (ofFrac r₁ s₁, ofFrac r₂ s₂) := Prod.ext hg1 hg2
  have hq₁g : aevalRat g q₁ ≠ 0 := aevalRat_ne_zero_of_jacobian_ne_zero hgJ hq₁
  have hq₂g : aevalRat g q₂ ≠ 0 := aevalRat_ne_zero_of_jacobian_ne_zero hgJ hq₂
  refine ⟨compPolyNum D₁ p₁ r₁ s₁ r₂ s₂, compPolyNum D₁ q₁ r₁ s₁ r₂ s₂,
    compPolyNum D₁ p₂ r₁ s₁ r₂ s₂, compPolyNum D₁ q₂ r₁ s₁ r₂ s₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hq₁g
    rw [hg_pair, aevalRat_ofFrac_eq_compPoly hq₁d hs₁ hs₂, h0, ofFrac, toFunc_zero, zero_div]
  · intro h0
    apply hq₂g
    rw [hg_pair, aevalRat_ofFrac_eq_compPoly hq₂d hs₁ hs₂, h0, ofFrac, toFunc_zero, zero_div]
  · exact compPolyNum_totalDegree_le hr₁d hs₁d hr₂d hs₂d
  · exact compPolyNum_totalDegree_le hr₁d hs₁d hr₂d hs₂d
  · exact compPolyNum_totalDegree_le hr₁d hs₁d hr₂d hs₂d
  · exact compPolyNum_totalDegree_le hr₁d hs₁d hr₂d hs₂d
  · change ratPullback g hgJ f.1 = _
    have hof1 : ofFrac p₁ q₁ = f.1 := hf1.symm
    rw [← hof1, ratPullback_ofFrac g hgJ p₁ q₁ hq₁]
    have hden_ne : toFunc (compPolyDen D₁ s₁ s₂) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero D₁ hs₁) (pow_ne_zero D₁ hs₂))
    have h1 := aevalRat_ofFrac_eq_compPoly (r₁ := r₁) (r₂ := r₂) hp₁d hs₁ hs₂
    have h2 := aevalRat_ofFrac_eq_compPoly (r₁ := r₁) (r₂ := r₂) hq₁d hs₁ hs₂
    rw [← hg_pair] at h1 h2
    have hq₁_ne : toFunc (compPolyNum D₁ q₁ r₁ s₁ r₂ s₂) ≠ 0 := by
      intro h0; apply hq₁g; rw [h2]; unfold ofFrac; rw [h0, zero_div]
    rw [div_eq_iff hq₁g, h1, h2]; unfold ofFrac; field_simp [hden_ne, hq₁_ne]
  · change ratPullback g hgJ f.2 = _
    have hof2 : ofFrac p₂ q₂ = f.2 := hf2.symm
    rw [← hof2, ratPullback_ofFrac g hgJ p₂ q₂ hq₂]
    have hden_ne : toFunc (compPolyDen D₁ s₁ s₂) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero D₁ hs₁) (pow_ne_zero D₁ hs₂))
    have h1 := aevalRat_ofFrac_eq_compPoly (r₁ := r₁) (r₂ := r₂) hp₂d hs₁ hs₂
    have h2 := aevalRat_ofFrac_eq_compPoly (r₁ := r₁) (r₂ := r₂) hq₂d hs₁ hs₂
    rw [← hg_pair] at h1 h2
    have hq₂_ne : toFunc (compPolyNum D₁ q₂ r₁ s₁ r₂ s₂) ≠ 0 := by
      intro h0; apply hq₂g; rw [h2]; unfold ofFrac; rw [h0, zero_div]
    rw [div_eq_iff hq₂g, h1, h2]; unfold ofFrac; field_simp [hden_ne, hq₂_ne]

/-! #### Ultraproduct lift `liftRatMap` and composition/identity transfer -/

lemma liftPolySeq_C_mul (𝒰 : Ultrafilter ℕ) (D : ℕ) (c : ℕ → ℂ) (P : ℕ → PlanePoly ℂ)
    (hP : ∀ n, (P n).totalDegree ≤ D) :
    liftPolySeq 𝒰 D (fun n => MvPolynomial.C (c n) * P n) =
      MvPolynomial.C (UltraField.mk 𝒰 c) * liftPolySeq 𝒰 D P := by
  have hdeg : ∀ n, (MvPolynomial.C (c n) * P n).totalDegree ≤ D := fun n =>
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP n)
  apply MvPolynomial.ext; intro m
  rw [liftPolySeq_coeff 𝒰 D _ m hdeg, MvPolynomial.coeff_C_mul, liftPolySeq_coeff 𝒰 D P m hP]
  simp_rw [MvPolynomial.coeff_C_mul]
  exact UltraField.mk_mul (𝒰 := 𝒰) c (fun n => (P n).coeff m)

lemma liftPolySeq_mul (𝒰 : Ultrafilter ℕ) (D₁ D₂ : ℕ)
    (A B : ℕ → PlanePoly ℂ) (hA : ∀ n, (A n).totalDegree ≤ D₁) (hB : ∀ n, (B n).totalDegree ≤ D₂) :
    liftPolySeq 𝒰 (D₁ + D₂) (fun n => A n * B n) =
      liftPolySeq 𝒰 D₁ A * liftPolySeq 𝒰 D₂ B := by
  apply MvPolynomial.ext; intro m
  rw [liftPolySeq_coeff 𝒰 (D₁ + D₂) _ m
    (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA n) (hB n)))]
  exact (liftPolySeq_coeff_mul 𝒰 D₁ D₂ A B hA hB m).symm

lemma liftPolySeq_pow (𝒰 : Ultrafilter ℕ) (D₁ : ℕ) (A : ℕ → PlanePoly ℂ)
    (hA : ∀ n, (A n).totalDegree ≤ D₁) (k : ℕ) :
    liftPolySeq 𝒰 (k * D₁) (fun n => (A n) ^ k) = (liftPolySeq 𝒰 D₁ A) ^ k := by
  induction k with
  | zero =>
    apply MvPolynomial.ext; intro m
    have hdeg1 : ∀ n : ℕ, (MvPolynomial.C (1 : ℂ) : PlanePoly ℂ).totalDegree ≤ 0 := fun _ => by simp
    have h1eq : liftPolySeq 𝒰 (0 * D₁) (fun n => (A n) ^ 0) = liftPolySeq 𝒰 0 (fun _ => MvPolynomial.C (1 : ℂ)) := by
      simp only [zero_mul, pow_zero, map_one]
    rw [h1eq, pow_zero, liftPolySeq_coeff 𝒰 0 (fun _ => MvPolynomial.C (1 : ℂ)) m hdeg1,
      MvPolynomial.coeff_C, MvPolynomial.coeff_one]
    by_cases hm : m = 0
    · subst hm; simp only [↓reduceIte]; rfl
    · simp only [Ne.symm hm, ↓reduceIte]
      have h0 : UltraField.mk 𝒰 (fun _ : ℕ => (0 : ℂ)) = 0 := rfl
      exact h0
  | succ k ih =>
    have hstep : (liftPolySeq 𝒰 ((k + 1) * D₁) (fun n => (A n) ^ (k + 1))) =
        liftPolySeq 𝒰 (k * D₁ + D₁) (fun n => (A n) ^ k * A n) := by
      simp_rw [pow_succ, Nat.succ_mul]
    rw [hstep, pow_succ, ← ih]
    exact liftPolySeq_mul 𝒰 (k * D₁) D₁ (fun n => (A n) ^ k) A
      (fun n => (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hA n))) hA

lemma liftPolySeq_finset_sum {ι : Type*} [DecidableEq ι] (𝒰 : Ultrafilter ℕ) (D : ℕ) (s : Finset ι)
    (F : ι → ℕ → PlanePoly ℂ) (hF : ∀ i ∈ s, ∀ n, (F i n).totalDegree ≤ D) :
    liftPolySeq 𝒰 D (fun n => ∑ i ∈ s, F i n) = ∑ i ∈ s, liftPolySeq 𝒰 D (F i) := by
  have hsum_deg : ∀ n, (∑ i ∈ s, F i n).totalDegree ≤ D := fun n =>
    (MvPolynomial.totalDegree_finsetSum s (fun i => F i n)).trans
      (Finset.sup_le fun i hi => hF i hi n)
  apply MvPolynomial.ext; intro m
  rw [liftPolySeq_coeff 𝒰 D _ m hsum_deg]; simp_rw [MvPolynomial.coeff_sum]
  have hmk : UltraField.mk 𝒰 (fun n => ∑ i ∈ s, (F i n).coeff m) =
      ∑ i ∈ s, UltraField.mk 𝒰 (fun n => (F i n).coeff m) :=
    (UltraField.mk_sum (𝒰 := 𝒰) s (fun i n => (F i n).coeff m)).symm
  rw [hmk]
  apply Finset.sum_congr rfl
  intro i hi
  exact (liftPolySeq_coeff 𝒰 D (F i) m (hF i hi)).symm




lemma liftRatMap_hasRatDegLe (𝒰 : Ultrafilter ℕ) (D : ℕ) (f : ℕ → PlaneRatMap ℂ)
    (hf : ∀ n, HasRatDegLe ℂ D (f n)) :
    HasRatDegLe (UltraField 𝒰) D (liftRatMap 𝒰 D f hf) :=
  ⟨_, _, _, _,
    liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D _ (fun n => choose_q1_deg (hf n)) (fun n => choose_q1_ne_zero (hf n)),
    liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D _ (fun n => choose_q2_deg (hf n)) (fun n => choose_q2_ne_zero (hf n)),
    liftPolySeq_totalDegree_le 𝒰 D _ (fun n => choose_p1_deg (hf n)),
    liftPolySeq_totalDegree_le 𝒰 D _ (fun n => choose_q1_deg (hf n)),
    liftPolySeq_totalDegree_le 𝒰 D _ (fun n => choose_p2_deg (hf n)),
    liftPolySeq_totalDegree_le 𝒰 D _ (fun n => choose_q2_deg (hf n)), rfl, rfl⟩

theorem liftRatMap_dom (𝒰 : Ultrafilter ℕ) (D : ℕ) (f : ℕ → PlaneRatMap ℂ)
    (hf : ∀ n, HasRatDegLe ℂ D (f n)) (hdom : ∀ n, jacobian (f n) ≠ 0) :
    jacobian (liftRatMap 𝒰 D f hf) ≠ 0 := by
  obtain ⟨_, _, hEq, hJ⟩ := ultra_dominant_transfer (D := D) 𝒰 f hf hdom
  rw [← hEq]; exact hJ

lemma liftRatMap_eq_of_ae_eq (𝒰 : Ultrafilter ℕ) (D : ℕ) (f g : ℕ → PlaneRatMap ℂ)
    (hf : ∀ n, HasRatDegLe ℂ D (f n)) (hg : ∀ n, HasRatDegLe ℂ D (g n))
    (heq : {n : ℕ | (f n).1 = (g n).1 ∧ (f n).2 = (g n).2} ∈ (𝒰 : Filter ℕ)) :
    liftRatMap 𝒰 D f hf = liftRatMap 𝒰 D g hg := by
  have hcoord : ∀ (p q p' q' : ℕ → PlanePoly ℂ),
      (∀ n, (p n).totalDegree ≤ D) → (∀ n, (q n).totalDegree ≤ D) →
      (∀ n, (p' n).totalDegree ≤ D) → (∀ n, (q' n).totalDegree ≤ D) →
      (∀ n, q n ≠ 0) → (∀ n, q' n ≠ 0) →
      ({n : ℕ | ofFrac (p n) (q n) = ofFrac (p' n) (q' n)} ∈ (𝒰 : Filter ℕ)) →
      ofFrac (liftPolySeq 𝒰 D p) (liftPolySeq 𝒰 D q) =
        ofFrac (liftPolySeq 𝒰 D p') (liftPolySeq 𝒰 D q') := by
    intro p q p' q' hp hq hp' hq' hq0 hq'0 hae
    have hcross : ∀ n, (p n * q' n).totalDegree ≤ D + D ∧ (p' n * q n).totalDegree ≤ D + D := fun n =>
      ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp n) (hq' n)),
       (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp' n) (hq n))⟩
    have hdiff_deg : ∀ n, (p n * q' n - p' n * q n).totalDegree ≤ D + D := fun n =>
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (hcross n).1 (hcross n).2)
    have hzm : ∀ m : Fin 2 →₀ ℕ, {n : ℕ | (p n * q' n - p' n * q n).coeff m = 0} ∈ (𝒰 : Filter ℕ) :=
      fun m => 𝒰.sets_of_superset hae fun n hn => by
        have h0 : p n * q' n = p' n * q n := (ofFrac_eq_iff (hq0 n) (hq'0 n)).mp hn
        show (p n * q' n - p' n * q n).coeff m = 0
        rw [h0, sub_self, poly_coeff_zero]
    have hdiff_lift : liftPolySeq 𝒰 (D + D) (fun n => p n * q' n - p' n * q n) = 0 := by
      apply MvPolynomial.ext; intro m
      rw [liftPolySeq_coeff 𝒰 (D + D) _ m hdiff_deg, poly_coeff_zero]
      exact (UltraField.mk_eq_zero_iff (𝒰 := 𝒰)).mpr (hzm m)
    have hsub_eq : liftPolySeq 𝒰 D p * liftPolySeq 𝒰 D q' = liftPolySeq 𝒰 D p' * liftPolySeq 𝒰 D q := by
      have hl1 : liftPolySeq 𝒰 (D + D) (fun n => p n * q' n) = liftPolySeq 𝒰 D p * liftPolySeq 𝒰 D q' :=
        liftPolySeq_mul 𝒰 D D p q' hp hq'
      have hl2 : liftPolySeq 𝒰 (D + D) (fun n => p' n * q n) = liftPolySeq 𝒰 D p' * liftPolySeq 𝒰 D q :=
        liftPolySeq_mul 𝒰 D D p' q hp' hq
      have h0 : liftPolySeq 𝒰 (D + D) (fun n => p n * q' n) -
          liftPolySeq 𝒰 (D + D) (fun n => p' n * q n) = 0 := by
        apply MvPolynomial.ext; intro m
        rw [liftPolySeq_coeff_sub 𝒰 (D + D) (fun n => p n * q' n) (fun n => p' n * q n)
          (fun n => (hcross n).1) (fun n => (hcross n).2) m]
        exact (UltraField.mk_eq_zero_iff (𝒰 := 𝒰)).mpr (hzm m)
      rw [hl1, hl2, sub_eq_zero] at h0
      exact h0
    have hq_lift : toFunc (liftPolySeq 𝒰 D q) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D q hq hq0)
    have hq'_lift : toFunc (liftPolySeq 𝒰 D q') ≠ 0 :=
      toFunc_ne_zero_iff.mpr (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D q' hq' hq'0)
    rw [ofFrac, ofFrac, div_eq_div_iff hq_lift hq'_lift, ← toFunc_mul, ← toFunc_mul, hsub_eq]
  apply Prod.ext
  · exact hcoord _ _ _ _
      (fun n => choose_p1_deg (hf n)) (fun n => choose_q1_deg (hf n))
      (fun n => choose_p1_deg (hg n)) (fun n => choose_q1_deg (hg n))
      (fun n => choose_q1_ne_zero (hf n)) (fun n => choose_q1_ne_zero (hg n))
      (𝒰.sets_of_superset heq fun n hn => by
        change ofFrac _ _ = ofFrac _ _
        rw [← choose_f1 (hf n), ← choose_f1 (hg n)]; exact hn.1)
  · exact hcoord _ _ _ _
      (fun n => choose_p2_deg (hf n)) (fun n => choose_q2_deg (hf n))
      (fun n => choose_p2_deg (hg n)) (fun n => choose_q2_deg (hg n))
      (fun n => choose_q2_ne_zero (hf n)) (fun n => choose_q2_ne_zero (hg n))
      (𝒰.sets_of_superset heq fun n hn => by
        change ofFrac _ _ = ofFrac _ _
        rw [← choose_f2 (hf n), ← choose_f2 (hg n)]; exact hn.2)

lemma liftPolySeq_compPolyNum (𝒰 : Ultrafilter ℕ) (D₁ D₂ : ℕ)
    (P r₁ s₁ r₂ s₂ : ℕ → PlanePoly ℂ)
    (hP : ∀ n, (P n).totalDegree ≤ D₁)
    (hr₁ : ∀ n, (r₁ n).totalDegree ≤ D₂) (hs₁ : ∀ n, (s₁ n).totalDegree ≤ D₂)
    (hr₂ : ∀ n, (r₂ n).totalDegree ≤ D₂) (hs₂ : ∀ n, (s₂ n).totalDegree ≤ D₂) :
    liftPolySeq 𝒰 (2 * D₁ * D₂) (fun n => compPolyNum D₁ (P n) (r₁ n) (s₁ n) (r₂ n) (s₂ n)) =
      compPolyNum D₁ (liftPolySeq 𝒰 D₁ P) (liftPolySeq 𝒰 D₂ r₁) (liftPolySeq 𝒰 D₂ s₁)
        (liftPolySeq 𝒰 D₂ r₂) (liftPolySeq 𝒰 D₂ s₂) := by
  unfold compPolyNum
  have hterm_deg : ∀ i ∈ monomialsFin2 D₁, ∀ n,
      (MvPolynomial.C ((P n).coeff i) * (r₁ n) ^ i 0 * (r₂ n) ^ i 1 *
        (s₁ n) ^ (D₁ - i 0) * (s₂ n) ^ (D₁ - i 1)).totalDegree ≤ 2 * D₁ * D₂ := by
    intro i hi n
    have hi_deg : i 0 + i 1 ≤ D₁ := by have := (mem_monomialsFin2_iff).mp hi; rw [← sum_fin2]; exact this
    have t1 : ((MvPolynomial.C ((P n).coeff i) : PlanePoly ℂ)).totalDegree ≤ 0 := by simp
    have t2 : ((r₁ n) ^ i 0).totalDegree ≤ i 0 * D₂ := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hr₁ n))
    have t3 : ((r₂ n) ^ i 1).totalDegree ≤ i 1 * D₂ := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hr₂ n))
    have t4 : ((s₁ n) ^ (D₁ - i 0)).totalDegree ≤ (D₁ - i 0) * D₂ := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hs₁ n))
    have t5 : ((s₂ n) ^ (D₁ - i 1)).totalDegree ≤ (D₁ - i 1) * D₂ := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hs₂ n))
    calc (MvPolynomial.C ((P n).coeff i) * (r₁ n) ^ i 0 * (r₂ n) ^ i 1 *
            (s₁ n) ^ (D₁ - i 0) * (s₂ n) ^ (D₁ - i 1)).totalDegree
        ≤ (MvPolynomial.C ((P n).coeff i) * (r₁ n) ^ i 0 * (r₂ n) ^ i 1 *
            (s₁ n) ^ (D₁ - i 0)).totalDegree + ((s₂ n) ^ (D₁ - i 1)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ (MvPolynomial.C ((P n).coeff i) * (r₁ n) ^ i 0 * (r₂ n) ^ i 1).totalDegree +
            ((s₁ n) ^ (D₁ - i 0)).totalDegree + ((s₂ n) ^ (D₁ - i 1)).totalDegree :=
            Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ ≤ (MvPolynomial.C ((P n).coeff i) * (r₁ n) ^ i 0).totalDegree + ((r₂ n) ^ i 1).totalDegree +
            ((s₁ n) ^ (D₁ - i 0)).totalDegree + ((s₂ n) ^ (D₁ - i 1)).totalDegree :=
            Nat.add_le_add_right (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _) _
      _ ≤ ((MvPolynomial.C ((P n).coeff i) : PlanePoly ℂ)).totalDegree + ((r₁ n) ^ i 0).totalDegree +
            ((r₂ n) ^ i 1).totalDegree + ((s₁ n) ^ (D₁ - i 0)).totalDegree + ((s₂ n) ^ (D₁ - i 1)).totalDegree :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _) _) _
      _ ≤ (((0 + i 0 * D₂) + i 1 * D₂) + (D₁ - i 0) * D₂) + (D₁ - i 1) * D₂ := by omega
      _ = ((D₁ - i 0) + (D₁ - i 1) + i 0 + i 1) * D₂ := by ring
      _ = 2 * D₁ * D₂ := by rw [show (D₁ - i 0) + (D₁ - i 1) + i 0 + i 1 = 2 * D₁ by omega]
  have hsum := liftPolySeq_finset_sum 𝒰 (2 * D₁ * D₂) (monomialsFin2 D₁)
    (fun m n => MvPolynomial.C ((P n).coeff m) * (r₁ n) ^ m 0 * (r₂ n) ^ m 1 *
      (s₁ n) ^ (D₁ - m 0) * (s₂ n) ^ (D₁ - m 1)) hterm_deg
  change liftPolySeq 𝒰 (2 * D₁ * D₂)
    (fun n => ∑ m ∈ monomialsFin2 D₁, MvPolynomial.C ((P n).coeff m) * (r₁ n) ^ m 0 * (r₂ n) ^ m 1 *
      (s₁ n) ^ (D₁ - m 0) * (s₂ n) ^ (D₁ - m 1)) = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_deg : m 0 + m 1 ≤ D₁ := by have := (mem_monomialsFin2_iff).mp hm; rw [← sum_fin2]; exact this
  have hterm_eq : ∀ n, MvPolynomial.C ((P n).coeff m) * (r₁ n) ^ m 0 * (r₂ n) ^ m 1 *
      (s₁ n) ^ (D₁ - m 0) * (s₂ n) ^ (D₁ - m 1) =
      MvPolynomial.C ((P n).coeff m) * ((r₁ n) ^ m 0 * (r₂ n) ^ m 1 * (s₁ n) ^ (D₁ - m 0) * (s₂ n) ^ (D₁ - m 1)) := by
    intro n; ring
  simp_rw [hterm_eq]
  have hprod_deg : ∀ n, ((r₁ n) ^ m 0 * (r₂ n) ^ m 1 * (s₁ n) ^ (D₁ - m 0) * (s₂ n) ^ (D₁ - m 1)).totalDegree ≤ 2 * D₁ * D₂ := fun n => by
    have b1 := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m 0) (hr₁ n))
    have b2 := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m 1) (hr₂ n))
    have b3 := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (D₁ - m 0) (hs₁ n))
    have b4 := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (D₁ - m 1) (hs₂ n))
    calc ((r₁ n) ^ m 0 * (r₂ n) ^ m 1 * (s₁ n) ^ (D₁ - m 0) * (s₂ n) ^ (D₁ - m 1)).totalDegree
        ≤ ((r₁ n) ^ m 0 * (r₂ n) ^ m 1 * (s₁ n) ^ (D₁ - m 0)).totalDegree + ((s₂ n) ^ (D₁ - m 1)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ ((r₁ n) ^ m 0 * (r₂ n) ^ m 1).totalDegree + ((s₁ n) ^ (D₁ - m 0)).totalDegree + ((s₂ n) ^ (D₁ - m 1)).totalDegree :=
            Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ ≤ ((r₁ n) ^ m 0).totalDegree + ((r₂ n) ^ m 1).totalDegree + ((s₁ n) ^ (D₁ - m 0)).totalDegree + ((s₂ n) ^ (D₁ - m 1)).totalDegree :=
            Nat.add_le_add_right (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _) _
      _ ≤ ((m 0 * D₂ + m 1 * D₂) + (D₁ - m 0) * D₂) + (D₁ - m 1) * D₂ := by omega
      _ = ((D₁ - m 0) + (D₁ - m 1) + m 0 + m 1) * D₂ := by ring
      _ = 2 * D₁ * D₂ := by rw [show (D₁ - m 0) + (D₁ - m 1) + m 0 + m 1 = 2 * D₁ by omega]
  rw [liftPolySeq_C_mul 𝒰 (2 * D₁ * D₂) (fun n => (P n).coeff m)
    (fun n => (r₁ n) ^ m 0 * (r₂ n) ^ m 1 * (s₁ n) ^ (D₁ - m 0) * (s₂ n) ^ (D₁ - m 1)) hprod_deg]
  have hC_eq : (MvPolynomial.C (UltraField.mk 𝒰 (fun n => (P n).coeff m)) : PlanePoly (UltraField 𝒰)) =
      MvPolynomial.C ((liftPolySeq 𝒰 D₁ P).coeff m) := by
    rw [liftPolySeq_coeff 𝒰 D₁ P m hP]
  rw [hC_eq]
  have hR_assoc : (MvPolynomial.C ((liftPolySeq 𝒰 D₁ P).coeff m) : PlanePoly (UltraField 𝒰)) *
      (liftPolySeq 𝒰 D₂ r₁) ^ m 0 * (liftPolySeq 𝒰 D₂ r₂) ^ m 1 *
      (liftPolySeq 𝒰 D₂ s₁) ^ (D₁ - m 0) * (liftPolySeq 𝒰 D₂ s₂) ^ (D₁ - m 1) =
      MvPolynomial.C ((liftPolySeq 𝒰 D₁ P).coeff m) *
        ((liftPolySeq 𝒰 D₂ r₁) ^ m 0 * (liftPolySeq 𝒰 D₂ r₂) ^ m 1 *
          (liftPolySeq 𝒰 D₂ s₁) ^ (D₁ - m 0) * (liftPolySeq 𝒰 D₂ s₂) ^ (D₁ - m 1)) := by ring
  rw [hR_assoc]
  congr 1
  · have hdeg_eq : 2 * D₁ * D₂ = m 0 * D₂ + m 1 * D₂ + (D₁ - m 0) * D₂ + (D₁ - m 1) * D₂ := by
      rw [show 2 * D₁ = (D₁ - m 0) + (D₁ - m 1) + m 0 + m 1 by omega]; ring
    rw [hdeg_eq]
    rw [liftPolySeq_mul 𝒰 (m 0 * D₂ + m 1 * D₂ + (D₁ - m 0) * D₂) ((D₁ - m 1) * D₂)
        (fun n => (r₁ n) ^ m 0 * (r₂ n) ^ m 1 * (s₁ n) ^ (D₁ - m 0)) (fun n => (s₂ n) ^ (D₁ - m 1))
        (fun n => by
          have b1 := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m 0) (hr₁ n))
          have b2 := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m 1) (hr₂ n))
          have b3 := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (D₁ - m 0) (hs₁ n))
          calc ((r₁ n) ^ m 0 * (r₂ n) ^ m 1 * (s₁ n) ^ (D₁ - m 0)).totalDegree
              ≤ ((r₁ n) ^ m 0 * (r₂ n) ^ m 1).totalDegree + ((s₁ n) ^ (D₁ - m 0)).totalDegree := MvPolynomial.totalDegree_mul _ _
            _ ≤ ((r₁ n) ^ m 0).totalDegree + ((r₂ n) ^ m 1).totalDegree + ((s₁ n) ^ (D₁ - m 0)).totalDegree :=
                Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
            _ ≤ m 0 * D₂ + m 1 * D₂ + (D₁ - m 0) * D₂ := by omega)
        (fun n => (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hs₂ n)))]
    rw [liftPolySeq_mul 𝒰 (m 0 * D₂ + m 1 * D₂) ((D₁ - m 0) * D₂)
        (fun n => (r₁ n) ^ m 0 * (r₂ n) ^ m 1) (fun n => (s₁ n) ^ (D₁ - m 0))
        (fun n => by
          have b1 := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m 0) (hr₁ n))
          have b2 := (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m 1) (hr₂ n))
          exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add b1 b2))
        (fun n => (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hs₁ n)))]
    rw [liftPolySeq_mul 𝒰 (m 0 * D₂) (m 1 * D₂)
        (fun n => (r₁ n) ^ m 0) (fun n => (r₂ n) ^ m 1)
        (fun n => (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hr₁ n)))
        (fun n => (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hr₂ n)))]
    rw [liftPolySeq_pow 𝒰 D₂ r₁ hr₁ (m 0), liftPolySeq_pow 𝒰 D₂ r₂ hr₂ (m 1),
      liftPolySeq_pow 𝒰 D₂ s₁ hs₁ (D₁ - m 0), liftPolySeq_pow 𝒰 D₂ s₂ hs₂ (D₁ - m 1)]

lemma liftPolySeq_compPolyDen (𝒰 : Ultrafilter ℕ) (D₁ D₂ : ℕ) (s₁ s₂ : ℕ → PlanePoly ℂ)
    (hs₁ : ∀ n, (s₁ n).totalDegree ≤ D₂) (hs₂ : ∀ n, (s₂ n).totalDegree ≤ D₂) :
    liftPolySeq 𝒰 (2 * D₁ * D₂) (fun n => compPolyDen D₁ (s₁ n) (s₂ n)) =
      compPolyDen D₁ (liftPolySeq 𝒰 D₂ s₁) (liftPolySeq 𝒰 D₂ s₂) := by
  unfold compPolyDen
  have h2 : 2 * D₁ * D₂ = D₁ * D₂ + D₁ * D₂ := by ring
  rw [h2, liftPolySeq_mul 𝒰 (D₁ * D₂) (D₁ * D₂) (fun n => (s₁ n) ^ D₁) (fun n => (s₂ n) ^ D₁)
    (fun n => (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hs₁ n)))
    (fun n => (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hs₂ n))),
    liftPolySeq_pow 𝒰 D₂ s₁ hs₁ D₁, liftPolySeq_pow 𝒰 D₂ s₂ hs₂ D₁]

lemma liftPolySeq_aevalRat (𝒰 : Ultrafilter ℕ) (D₁ D₂ : ℕ)
    (P : ℕ → PlanePoly ℂ) (hP : ∀ n, (P n).totalDegree ≤ D₁)
    (g : ℕ → PlaneRatMap ℂ) (hg : ∀ n, HasRatDegLe ℂ D₂ (g n)) :
    aevalRat (liftRatMap 𝒰 D₂ g hg) (liftPolySeq 𝒰 D₁ P) =
      ofFrac
        (liftPolySeq 𝒰 (2 * D₁ * D₂) (fun n => compPolyNum D₁ (P n)
          (Classical.choose (hg n))
          (Classical.choose (Classical.choose_spec (hg n)))
          (Classical.choose (Classical.choose_spec (Classical.choose_spec (hg n))))
          (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hg n)))))))
        (liftPolySeq 𝒰 (2 * D₁ * D₂) (fun n => compPolyDen D₁
          (Classical.choose (Classical.choose_spec (hg n)))
          (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hg n))))))) := by
  let r₁ := fun n => Classical.choose (hg n)
  let s₁ := fun n => Classical.choose (Classical.choose_spec (hg n))
  let r₂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hg n)))
  let s₂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hg n))))
  have hs₁0 : ∀ n, s₁ n ≠ 0 := fun n => choose_q1_ne_zero (hg n)
  have hs₂0 : ∀ n, s₂ n ≠ 0 := fun n => choose_q2_ne_zero (hg n)
  have hr₁d : ∀ n, (r₁ n).totalDegree ≤ D₂ := fun n => choose_p1_deg (hg n)
  have hs₁d : ∀ n, (s₁ n).totalDegree ≤ D₂ := fun n => choose_q1_deg (hg n)
  have hr₂d : ∀ n, (r₂ n).totalDegree ≤ D₂ := fun n => choose_p2_deg (hg n)
  have hs₂d : ∀ n, (s₂ n).totalDegree ≤ D₂ := fun n => choose_q2_deg (hg n)
  have hden_ne_n : ∀ n, toFunc (compPolyDen D₁ (s₁ n) (s₂ n)) ≠ 0 := fun n =>
    toFunc_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero D₁ (hs₁0 n)) (pow_ne_zero D₁ (hs₂0 n)))
  have hP_eq : liftPolySeq 𝒰 D₁ P =
      ∑ m ∈ monomialsFin2 D₁, MvPolynomial.monomial m ((liftPolySeq 𝒰 D₁ P).coeff m) := by
    conv_lhs => rw [(liftPolySeq 𝒰 D₁ P).as_sum]
    apply Finset.sum_subset
    · intro m hm
      have hle := MvPolynomial.le_totalDegree hm
      exact (mem_monomialsFin2_iff).mpr (hle.trans (liftPolySeq_totalDegree_le 𝒰 D₁ P hP))
    · intro m _ hm
      exact MvPolynomial.monomial_eq_zero.mpr (MvPolynomial.notMem_support_iff.mp hm)
  have haeval : aevalRat (liftRatMap 𝒰 D₂ g hg) (liftPolySeq 𝒰 D₁ P) =
      ∑ m ∈ monomialsFin2 D₁,
        algebraMap (UltraField 𝒰) (PlaneFunc (UltraField 𝒰)) ((liftPolySeq 𝒰 D₁ P).coeff m) *
          (ofFrac (liftPolySeq 𝒰 D₂ r₁) (liftPolySeq 𝒰 D₂ s₁)) ^ m 0 *
          (ofFrac (liftPolySeq 𝒰 D₂ r₂) (liftPolySeq 𝒰 D₂ s₂)) ^ m 1 := by
    conv_lhs => rw [hP_eq]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [aevalRat, MvPolynomial.aeval_monomial, mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [ratTuple, liftRatMap, r₁, s₁, r₂, s₂]
  rw [haeval]
  have hs₁' : toFunc (liftPolySeq 𝒰 D₂ s₁) ≠ 0 :=
    toFunc_ne_zero_iff.mpr (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D₂ s₁ hs₁d hs₁0)
  have hs₂' : toFunc (liftPolySeq 𝒰 D₂ s₂) ≠ 0 :=
    toFunc_ne_zero_iff.mpr (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D₂ s₂ hs₂d hs₂0)
  rw [liftPolySeq_compPolyNum 𝒰 D₁ D₂ P r₁ s₁ r₂ s₂ hP hr₁d hs₁d hr₂d hs₂d,
    liftPolySeq_compPolyDen 𝒰 D₁ D₂ s₁ s₂ hs₁d hs₂d]
  unfold ofFrac compPolyNum compPolyDen
  rw [toFunc_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_deg : m 0 + m 1 ≤ D₁ := by have := (mem_monomialsFin2_iff).mp hm; rw [← sum_fin2]; exact this
  simp only [toFunc_mul, toFunc_pow]
  rw [div_pow, div_pow]
  have hs1m : toFunc (liftPolySeq 𝒰 D₂ s₁) ^ m 0 * toFunc (liftPolySeq 𝒰 D₂ s₁) ^ (D₁ - m 0) =
      toFunc (liftPolySeq 𝒰 D₂ s₁) ^ D₁ := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hs2m : toFunc (liftPolySeq 𝒰 D₂ s₂) ^ m 1 * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ (D₁ - m 1) =
      toFunc (liftPolySeq 𝒰 D₂ s₂) ^ D₁ := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hne_prod : toFunc (liftPolySeq 𝒰 D₂ s₁) ^ m 0 * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ m 1 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hs₁') (pow_ne_zero _ hs₂')
  have hne_rem : toFunc (liftPolySeq 𝒰 D₂ s₁) ^ (D₁ - m 0) * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ (D₁ - m 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hs₁') (pow_ne_zero _ hs₂')
  have hc_eq : algebraMap (UltraField 𝒰) (PlaneFunc (UltraField 𝒰)) ((liftPolySeq 𝒰 D₁ P).coeff m) =
      toFunc (MvPolynomial.C (UltraField.mk 𝒰 (fun n => (P n).coeff m))) := by
    rw [liftPolySeq_coeff 𝒰 D₁ P m hP]; rfl
  rw [hc_eq]
  calc toFunc (MvPolynomial.C (UltraField.mk 𝒰 (fun n => (P n).coeff m))) *
        (toFunc (liftPolySeq 𝒰 D₂ r₁) ^ m 0 / toFunc (liftPolySeq 𝒰 D₂ s₁) ^ m 0) *
        (toFunc (liftPolySeq 𝒰 D₂ r₂) ^ m 1 / toFunc (liftPolySeq 𝒰 D₂ s₂) ^ m 1)
      = (toFunc (MvPolynomial.C (UltraField.mk 𝒰 (fun n => (P n).coeff m))) *
          (toFunc (liftPolySeq 𝒰 D₂ r₁) ^ m 0 * toFunc (liftPolySeq 𝒰 D₂ r₂) ^ m 1)) /
          (toFunc (liftPolySeq 𝒰 D₂ s₁) ^ m 0 * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ m 1) := by
        field_simp [hne_prod]
    _ = (toFunc (MvPolynomial.C (UltraField.mk 𝒰 (fun n => (P n).coeff m))) *
          (toFunc (liftPolySeq 𝒰 D₂ r₁) ^ m 0 * toFunc (liftPolySeq 𝒰 D₂ r₂) ^ m 1) *
          (toFunc (liftPolySeq 𝒰 D₂ s₁) ^ (D₁ - m 0) * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ (D₁ - m 1))) /
          (toFunc (liftPolySeq 𝒰 D₂ s₁) ^ m 0 * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ m 1 *
            (toFunc (liftPolySeq 𝒰 D₂ s₁) ^ (D₁ - m 0) * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ (D₁ - m 1))) := by
        symm; exact mul_div_mul_right _ _ hne_rem
    _ = toFunc (MvPolynomial.C (UltraField.mk 𝒰 (fun n => (P n).coeff m)) *
          (liftPolySeq 𝒰 D₂ r₁) ^ m 0 * (liftPolySeq 𝒰 D₂ r₂) ^ m 1 *
          (liftPolySeq 𝒰 D₂ s₁) ^ (D₁ - m 0) * (liftPolySeq 𝒰 D₂ s₂) ^ (D₁ - m 1)) /
          (toFunc (liftPolySeq 𝒰 D₂ s₁) ^ D₁ * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ D₁) := by
        congr 1
        · rw [toFunc_mul, toFunc_mul, toFunc_mul, toFunc_mul, toFunc_pow, toFunc_pow, toFunc_pow, toFunc_pow, toFunc_C]; ring
        · have hd1 : toFunc (liftPolySeq 𝒰 D₂ s₁) ^ m 0 * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ m 1 *
              (toFunc (liftPolySeq 𝒰 D₂ s₁) ^ (D₁ - m 0) * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ (D₁ - m 1)) =
              toFunc (liftPolySeq 𝒰 D₂ s₁) ^ D₁ * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ D₁ := by
            calc toFunc (liftPolySeq 𝒰 D₂ s₁) ^ m 0 * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ m 1 *
                  (toFunc (liftPolySeq 𝒰 D₂ s₁) ^ (D₁ - m 0) * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ (D₁ - m 1))
                = (toFunc (liftPolySeq 𝒰 D₂ s₁) ^ m 0 * toFunc (liftPolySeq 𝒰 D₂ s₁) ^ (D₁ - m 0)) *
                  (toFunc (liftPolySeq 𝒰 D₂ s₂) ^ m 1 * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ (D₁ - m 1)) := by ring
              _ = toFunc (liftPolySeq 𝒰 D₂ s₁) ^ D₁ * toFunc (liftPolySeq 𝒰 D₂ s₂) ^ D₁ := by rw [hs1m, hs2m]
          rw [hd1]
  rw [show UltraField.mk 𝒰 (fun n => (P n).coeff m) = (liftPolySeq 𝒰 D₁ P).coeff m from (liftPolySeq_coeff 𝒰 D₁ P m hP).symm]
  simp only [toFunc_mul, toFunc_pow, mul_assoc]

theorem liftRatMap_ratComp (𝒰 : Ultrafilter ℕ) (D₁ D₂ : ℕ)
    (f g : ℕ → PlaneRatMap ℂ)
    (hf : ∀ n, HasRatDegLe ℂ D₁ (f n)) (hg : ∀ n, HasRatDegLe ℂ D₂ (g n))
    (hgJ : ∀ n, jacobian (g n) ≠ 0) :
    liftRatMap 𝒰 (2 * D₁ * D₂) (fun n => ratComp (f n) (g n) (hgJ n))
      (fun n => hasRatDegLe_ratComp (hf n) (hg n) (hgJ n)) =
    ratComp (liftRatMap 𝒰 D₁ f hf) (liftRatMap 𝒰 D₂ g hg)
      (liftRatMap_dom 𝒰 D₂ g hg hgJ) := by
  let p₁ := fun n => Classical.choose (hf n)
  let q₁ := fun n => Classical.choose (Classical.choose_spec (hf n))
  let p₂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf n)))
  let q₂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf n))))
  let r₁ := fun n => Classical.choose (hg n)
  let s₁ := fun n => Classical.choose (Classical.choose_spec (hg n))
  let r₂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hg n)))
  let s₂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hg n))))
  have hq₁0 : ∀ n, q₁ n ≠ 0 := fun n => choose_q1_ne_zero (hf n)
  have hq₂0 : ∀ n, q₂ n ≠ 0 := fun n => choose_q2_ne_zero (hf n)
  have hs₁0 : ∀ n, s₁ n ≠ 0 := fun n => choose_q1_ne_zero (hg n)
  have hs₂0 : ∀ n, s₂ n ≠ 0 := fun n => choose_q2_ne_zero (hg n)
  have hp₁d : ∀ n, (p₁ n).totalDegree ≤ D₁ := fun n => choose_p1_deg (hf n)
  have hq₁d : ∀ n, (q₁ n).totalDegree ≤ D₁ := fun n => choose_q1_deg (hf n)
  have hp₂d : ∀ n, (p₂ n).totalDegree ≤ D₁ := fun n => choose_p2_deg (hf n)
  have hq₂d : ∀ n, (q₂ n).totalDegree ≤ D₁ := fun n => choose_q2_deg (hf n)
  have hr₁d : ∀ n, (r₁ n).totalDegree ≤ D₂ := fun n => choose_p1_deg (hg n)
  have hs₁d : ∀ n, (s₁ n).totalDegree ≤ D₂ := fun n => choose_q1_deg (hg n)
  have hr₂d : ∀ n, (r₂ n).totalDegree ≤ D₂ := fun n => choose_p2_deg (hg n)
  have hs₂d : ∀ n, (s₂ n).totalDegree ≤ D₂ := fun n => choose_q2_deg (hg n)
  have hden_ne_n : ∀ n, toFunc (compPolyDen D₁ (s₁ n) (s₂ n)) ≠ 0 := fun n =>
    toFunc_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero D₁ (hs₁0 n)) (pow_ne_zero D₁ (hs₂0 n)))
  have hden_ne_lift : toFunc (compPolyDen D₁ (liftPolySeq 𝒰 D₂ s₁) (liftPolySeq 𝒰 D₂ s₂)) ≠ 0 :=
    toFunc_ne_zero_iff.mpr (mul_ne_zero
      (pow_ne_zero D₁ (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D₂ s₁ hs₁d hs₁0))
      (pow_ne_zero D₁ (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D₂ s₂ hs₂d hs₂0)))
  have hdiv_cancel_C : ∀ (n : ℕ) (A B : PlanePoly ℂ),
      ofFrac A (compPolyDen D₁ (s₁ n) (s₂ n)) / ofFrac B (compPolyDen D₁ (s₁ n) (s₂ n)) = ofFrac A B :=
    fun n A B => by unfold ofFrac; rw [div_div_eq_mul_div, div_mul_cancel₀ _ (hden_ne_n n)]
  have hdiv_cancel : ∀ (d : PlanePoly (UltraField 𝒰)), toFunc d ≠ 0 →
      ∀ (A B : PlanePoly (UltraField 𝒰)), ofFrac A d / ofFrac B d = ofFrac A B :=
    fun d hd A B => by unfold ofFrac; rw [div_div_eq_mul_div, div_mul_cancel₀ _ hd]
  have hgoal1 : (ratComp (liftRatMap 𝒰 D₁ f hf) (liftRatMap 𝒰 D₂ g hg) (liftRatMap_dom 𝒰 D₂ g hg hgJ)).1 =
      ofFrac (liftPolySeq 𝒰 (2 * D₁ * D₂) (fun n => compPolyNum D₁ (p₁ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n)))
        (liftPolySeq 𝒰 (2 * D₁ * D₂) (fun n => compPolyNum D₁ (q₁ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n))) := by
    change ratPullback (liftRatMap 𝒰 D₂ g hg) (liftRatMap_dom 𝒰 D₂ g hg hgJ)
      (ofFrac (liftPolySeq 𝒰 D₁ p₁) (liftPolySeq 𝒰 D₁ q₁)) = _
    rw [ratPullback_ofFrac _ _ _ _ (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D₁ q₁ hq₁d hq₁0)]
    rw [liftPolySeq_aevalRat 𝒰 D₁ D₂ p₁ hp₁d g hg,
      liftPolySeq_aevalRat 𝒰 D₁ D₂ q₁ hq₁d g hg]
    rw [liftPolySeq_compPolyDen 𝒰 D₁ D₂ s₁ s₂ hs₁d hs₂d]; exact hdiv_cancel _ hden_ne_lift _ _
  have hgoal2 : (ratComp (liftRatMap 𝒰 D₁ f hf) (liftRatMap 𝒰 D₂ g hg) (liftRatMap_dom 𝒰 D₂ g hg hgJ)).2 =
      ofFrac (liftPolySeq 𝒰 (2 * D₁ * D₂) (fun n => compPolyNum D₁ (p₂ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n)))
        (liftPolySeq 𝒰 (2 * D₁ * D₂) (fun n => compPolyNum D₁ (q₂ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n))) := by
    change ratPullback (liftRatMap 𝒰 D₂ g hg) (liftRatMap_dom 𝒰 D₂ g hg hgJ)
      (ofFrac (liftPolySeq 𝒰 D₁ p₂) (liftPolySeq 𝒰 D₁ q₂)) = _
    rw [ratPullback_ofFrac _ _ _ _ (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D₁ q₂ hq₂d hq₂0)]
    rw [liftPolySeq_aevalRat 𝒰 D₁ D₂ p₂ hp₂d g hg,
      liftPolySeq_aevalRat 𝒰 D₁ D₂ q₂ hq₂d g hg]
    rw [liftPolySeq_compPolyDen 𝒰 D₁ D₂ s₁ s₂ hs₁d hs₂d]; exact hdiv_cancel _ hden_ne_lift _ _
  have hf_rc : ∀ n, HasRatDegLe ℂ (2 * D₁ * D₂) (ratComp (f n) (g n) (hgJ n)) :=
    fun n => hasRatDegLe_ratComp (hf n) (hg n) (hgJ n)
  have hg_pair : ∀ n, g n = (ofFrac (r₁ n) (s₁ n), ofFrac (r₂ n) (s₂ n)) := fun n =>
    Prod.ext (choose_f1 (hg n)) (choose_f2 (hg n))
  have h1a : ∀ n, aevalRat (g n) (p₁ n) =
      ofFrac (compPolyNum D₁ (p₁ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n)) (compPolyDen D₁ (s₁ n) (s₂ n)) := fun n => by
    rw [hg_pair n]; exact aevalRat_ofFrac_eq_compPoly (D₁ := D₁) (P := p₁ n) (r₁ := r₁ n) (s₁ := s₁ n) (r₂ := r₂ n) (s₂ := s₂ n) (hp₁d n) (hs₁0 n) (hs₂0 n)
  have h1b : ∀ n, aevalRat (g n) (q₁ n) =
      ofFrac (compPolyNum D₁ (q₁ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n)) (compPolyDen D₁ (s₁ n) (s₂ n)) := fun n => by
    rw [hg_pair n]; exact aevalRat_ofFrac_eq_compPoly (D₁ := D₁) (P := q₁ n) (r₁ := r₁ n) (s₁ := s₁ n) (r₂ := r₂ n) (s₂ := s₂ n) (hq₁d n) (hs₁0 n) (hs₂0 n)
  have h2a : ∀ n, aevalRat (g n) (p₂ n) =
      ofFrac (compPolyNum D₁ (p₂ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n)) (compPolyDen D₁ (s₁ n) (s₂ n)) := fun n => by
    rw [hg_pair n]; exact aevalRat_ofFrac_eq_compPoly (D₁ := D₁) (P := p₂ n) (r₁ := r₁ n) (s₁ := s₁ n) (r₂ := r₂ n) (s₂ := s₂ n) (hp₂d n) (hs₁0 n) (hs₂0 n)
  have h2b : ∀ n, aevalRat (g n) (q₂ n) =
      ofFrac (compPolyNum D₁ (q₂ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n)) (compPolyDen D₁ (s₁ n) (s₂ n)) := fun n => by
    rw [hg_pair n]; exact aevalRat_ofFrac_eq_compPoly (D₁ := D₁) (P := q₂ n) (r₁ := r₁ n) (s₁ := s₁ n) (r₂ := r₂ n) (s₂ := s₂ n) (hq₂d n) (hs₁0 n) (hs₂0 n)
  have hq1ne : ∀ n, aevalRat (g n) (q₁ n) ≠ 0 := fun n => aevalRat_ne_zero_of_jacobian_ne_zero (hgJ n) (hq₁0 n)
  have hq2ne : ∀ n, aevalRat (g n) (q₂ n) ≠ 0 := fun n => aevalRat_ne_zero_of_jacobian_ne_zero (hgJ n) (hq₂0 n)
  -- Prove `liftRatMap` of a sequence of `ofFrac (A₁ n) (B₁ n)` equals `ofFrac (liftPolySeq A₁) (liftPolySeq B₁)`:
  have hlift_ofFrac : ∀ (A₁ B₁ A₂ B₂ : ℕ → PlanePoly ℂ) (D : ℕ)
      (hB₁0 : ∀ n, B₁ n ≠ 0) (hB₂0 : ∀ n, B₂ n ≠ 0)
      (hA₁d : ∀ n, (A₁ n).totalDegree ≤ D) (hB₁d : ∀ n, (B₁ n).totalDegree ≤ D)
      (hA₂d : ∀ n, (A₂ n).totalDegree ≤ D) (hB₂d : ∀ n, (B₂ n).totalDegree ≤ D)
      (hf_of : ∀ n, HasRatDegLe ℂ D (ofFrac (A₁ n) (B₁ n), ofFrac (A₂ n) (B₂ n))),
      liftRatMap 𝒰 D (fun n => (ofFrac (A₁ n) (B₁ n), ofFrac (A₂ n) (B₂ n))) hf_of =
        (ofFrac (liftPolySeq 𝒰 D A₁) (liftPolySeq 𝒰 D B₁),
         ofFrac (liftPolySeq 𝒰 D A₂) (liftPolySeq 𝒰 D B₂)) := by
    intro A₁ B₁ A₂ B₂ D hB₁0 hB₂0 hA₁d hB₁d hA₂d hB₂d hf_of
    have hcoord : ∀ (p q : ℕ → PlanePoly ℂ), (∀ n, (p n).totalDegree ≤ D) → (∀ n, (q n).totalDegree ≤ D) →
        (∀ n, q n ≠ 0) → (∀ n, ofFrac (p n) (q n) = ofFrac (p n) (q n)) →
        True := fun _ _ _ _ _ _ => trivial
    -- Directly compare each coordinate using `liftRatMap_planeId`-style cross-multiplication!
    have hcross_eq : ∀ (p q p' q' : ℕ → PlanePoly ℂ),
        (∀ n, (p n).totalDegree ≤ D) → (∀ n, (q n).totalDegree ≤ D) →
        (∀ n, (p' n).totalDegree ≤ D) → (∀ n, (q' n).totalDegree ≤ D) →
        (∀ n, q n ≠ 0) → (∀ n, q' n ≠ 0) →
        (∀ n, ofFrac (p n) (q n) = ofFrac (p' n) (q' n)) →
        ofFrac (liftPolySeq 𝒰 D p) (liftPolySeq 𝒰 D q) = ofFrac (liftPolySeq 𝒰 D p') (liftPolySeq 𝒰 D q') := by
      intro p q p' q' hp hq hp' hq' hq0 hq'0 heq
      have hcross : ∀ n, (p n * q' n).totalDegree ≤ D + D ∧ (p' n * q n).totalDegree ≤ D + D := fun n =>
        ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp n) (hq' n)),
         (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp' n) (hq n))⟩
      have hzm : ∀ m : Fin 2 →₀ ℕ, {n : ℕ | (p n * q' n - p' n * q n).coeff m = 0} ∈ (𝒰 : Filter ℕ) :=
        fun m => Filter.Eventually.of_forall fun n => by
          have h0 : p n * q' n = p' n * q n := (ofFrac_eq_iff (hq0 n) (hq'0 n)).mp (heq n)
          show (p n * q' n - p' n * q n).coeff m = 0
          rw [h0, sub_self, poly_coeff_zero]
      have hl1 : liftPolySeq 𝒰 (D + D) (fun n => p n * q' n) = liftPolySeq 𝒰 D p * liftPolySeq 𝒰 D q' :=
        liftPolySeq_mul 𝒰 D D p q' hp hq'
      have hl2 : liftPolySeq 𝒰 (D + D) (fun n => p' n * q n) = liftPolySeq 𝒰 D p' * liftPolySeq 𝒰 D q :=
        liftPolySeq_mul 𝒰 D D p' q hp' hq
      have hsub : liftPolySeq 𝒰 D p * liftPolySeq 𝒰 D q' = liftPolySeq 𝒰 D p' * liftPolySeq 𝒰 D q := by
        have h0 : liftPolySeq 𝒰 (D + D) (fun n => p n * q' n) -
            liftPolySeq 𝒰 (D + D) (fun n => p' n * q n) = 0 := by
          apply MvPolynomial.ext; intro m
          rw [liftPolySeq_coeff_sub 𝒰 (D + D) (fun n => p n * q' n) (fun n => p' n * q n)
            (fun n => (hcross n).1) (fun n => (hcross n).2) m]
          exact (UltraField.mk_eq_zero_iff (𝒰 := 𝒰)).mpr (hzm m)
        rw [hl1, hl2, sub_eq_zero] at h0; exact h0
      have hq_lift : toFunc (liftPolySeq 𝒰 D q) ≠ 0 :=
        toFunc_ne_zero_iff.mpr (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D q hq hq0)
      have hq'_lift : toFunc (liftPolySeq 𝒰 D q') ≠ 0 :=
        toFunc_ne_zero_iff.mpr (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D q' hq' hq'0)
      rw [ofFrac, ofFrac, div_eq_div_iff hq_lift hq'_lift, ← toFunc_mul, ← toFunc_mul, hsub]
    exact Prod.ext
      (hcross_eq _ _ _ _
        (fun n => choose_p1_deg (hf_of n)) (fun n => choose_q1_deg (hf_of n)) hA₁d hB₁d
        (fun n => choose_q1_ne_zero (hf_of n)) hB₁0
        (fun n => (choose_f1 (hf_of n)).symm))
      (hcross_eq _ _ _ _
        (fun n => choose_p2_deg (hf_of n)) (fun n => choose_q2_deg (hf_of n)) hA₂d hB₂d
        (fun n => choose_q2_ne_zero (hf_of n)) hB₂0
        (fun n => (choose_f2 (hf_of n)).symm))
  have hEq := liftRatMap_eq_of_ae_eq 𝒰 (2 * D₁ * D₂)
    (fun n => ratComp (f n) (g n) (hgJ n))
    (fun n => (ofFrac (compPolyNum D₁ (p₁ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n))
                      (compPolyNum D₁ (q₁ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n)),
               ofFrac (compPolyNum D₁ (p₂ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n))
                      (compPolyNum D₁ (q₂ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n))))
    hf_rc
    (fun n => ⟨compPolyNum D₁ (p₁ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n),
        compPolyNum D₁ (q₁ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n),
        compPolyNum D₁ (p₂ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n),
        compPolyNum D₁ (q₂ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n),
        by intro h0; apply hq1ne; rw [h1b n, h0, ofFrac, toFunc_zero, zero_div],
        by intro h0; apply hq2ne; rw [h2b n, h0, ofFrac, toFunc_zero, zero_div],
        compPolyNum_totalDegree_le (hr₁d n) (hs₁d n) (hr₂d n) (hs₂d n),
        compPolyNum_totalDegree_le (hr₁d n) (hs₁d n) (hr₂d n) (hs₂d n),
        compPolyNum_totalDegree_le (hr₁d n) (hs₁d n) (hr₂d n) (hs₂d n),
        compPolyNum_totalDegree_le (hr₁d n) (hs₁d n) (hr₂d n) (hs₂d n), rfl, rfl⟩)
    (by filter_upwards [(Filter.univ_mem : (Set.univ : Set ℕ) ∈ (𝒰 : Filter ℕ))] with n _
        refine ⟨?_, ?_⟩
        · change ratPullback (g n) (hgJ n) (f n).1 = _
          rw [choose_f1 (hf n), ratPullback_ofFrac (g n) (hgJ n) (p₁ n) (q₁ n) (hq₁0 n), h1a n, h1b n]
          exact hdiv_cancel_C n _ _
        · change ratPullback (g n) (hgJ n) (f n).2 = _
          rw [choose_f2 (hf n), ratPullback_ofFrac (g n) (hgJ n) (p₂ n) (q₂ n) (hq₂0 n), h2a n, h2b n]
          exact hdiv_cancel_C n _ _)
  refine (hEq.trans (hlift_ofFrac
    (fun n => compPolyNum D₁ (p₁ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n))
    (fun n => compPolyNum D₁ (q₁ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n))
    (fun n => compPolyNum D₁ (p₂ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n))
    (fun n => compPolyNum D₁ (q₂ n) (r₁ n) (s₁ n) (r₂ n) (s₂ n))
    (2 * D₁ * D₂)
    (fun n h0 => hq1ne n (by rw [h1b n, h0, ofFrac, toFunc_zero, zero_div]))
    (fun n h0 => hq2ne n (by rw [h2b n, h0, ofFrac, toFunc_zero, zero_div]))
    (fun n => compPolyNum_totalDegree_le (hr₁d n) (hs₁d n) (hr₂d n) (hs₂d n))
    (fun n => compPolyNum_totalDegree_le (hr₁d n) (hs₁d n) (hr₂d n) (hs₂d n))
    (fun n => compPolyNum_totalDegree_le (hr₁d n) (hs₁d n) (hr₂d n) (hs₂d n))
    (fun n => compPolyNum_totalDegree_le (hr₁d n) (hs₁d n) (hr₂d n) (hs₂d n))
    _)).trans ?_
  exact Prod.ext hgoal1.symm hgoal2.symm

private lemma liftPolySeq_const_one (𝒰 : Ultrafilter ℕ) (D : ℕ) :
    liftPolySeq 𝒰 D (fun _ : ℕ => (1 : PlanePoly ℂ)) = 1 := by
  have hdeg1 : ∀ n : ℕ, (MvPolynomial.C (1 : ℂ) : PlanePoly ℂ).totalDegree ≤ D := fun _ => by simp
  have h1eq : liftPolySeq 𝒰 D (fun _ : ℕ => (1 : PlanePoly ℂ)) = liftPolySeq 𝒰 D (fun _ : ℕ => MvPolynomial.C (1 : ℂ)) := by
    simp only [map_one]
  rw [h1eq]
  apply MvPolynomial.ext; intro m
  rw [liftPolySeq_coeff 𝒰 D (fun _ : ℕ => MvPolynomial.C (1 : ℂ)) m hdeg1, MvPolynomial.coeff_C, MvPolynomial.coeff_one]
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte]; rfl
  · simp only [Ne.symm hm, ↓reduceIte]
    show UltraField.mk 𝒰 (fun _ : ℕ => (0 : ℂ)) = 0; rfl

private lemma liftPolySeq_const_X (𝒰 : Ultrafilter ℕ) (D : ℕ) (hD : 1 ≤ D) (i : Fin 2) :
    liftPolySeq 𝒰 D (fun _ : ℕ => (MvPolynomial.X i : PlanePoly ℂ)) = MvPolynomial.X i := by
  apply MvPolynomial.ext; intro m
  rw [liftPolySeq_coeff 𝒰 D (fun _ : ℕ => (MvPolynomial.X i : PlanePoly ℂ)) m
    (fun _ => by simp [MvPolynomial.totalDegree_X]; exact hD)]
  have hXi : ∀ t : Fin 2 →₀ ℕ, (MvPolynomial.X i : PlanePoly ℂ).coeff t = if Finsupp.single i 1 = t then 1 else 0 := fun t => by
    show (MvPolynomial.monomial (Finsupp.single i 1) (1 : ℂ)).coeff t = _
    rw [MvPolynomial.coeff_monomial]
  have hXi_eq : (fun _ : ℕ => (MvPolynomial.X i : PlanePoly ℂ).coeff m) =
      (fun _ : ℕ => if Finsupp.single i 1 = m then (1 : ℂ) else (0 : ℂ)) := funext fun _ => hXi m
  change UltraField.mk 𝒰 (fun _ : ℕ => (MvPolynomial.X i : PlanePoly ℂ).coeff m) = _
  rw [hXi_eq, MvPolynomial.coeff_X]
  by_cases hm : m = Finsupp.single i 1
  · subst hm; simp only [↓reduceIte]; rfl
  · simp only [Ne.symm hm, ↓reduceIte]
    show UltraField.mk 𝒰 (fun _ : ℕ => (0 : ℂ)) = 0; rfl

private lemma liftPolySeq_ofFrac_const_eq {𝒰 : Ultrafilter ℕ} {D : ℕ} (hD : 1 ≤ D) (i : Fin 2)
    (p q : PlanePoly ℂ) (hq : q ≠ 0) (hpd : p.totalDegree ≤ D) (hqd : q.totalDegree ≤ D)
    (hfrac : ofFrac p q = toFunc (MvPolynomial.X i)) :
    ofFrac (liftPolySeq 𝒰 D (fun _ : ℕ => p)) (liftPolySeq 𝒰 D (fun _ : ℕ => q)) =
      toFunc (MvPolynomial.X i) := by
  have hmul : (fun _ : ℕ => p * (1 : PlanePoly ℂ)) = (fun _ : ℕ => MvPolynomial.X i * q) := by
    funext _; exact (ofFrac_eq_iff hq one_ne_zero).mp (hfrac.trans (ofFrac_div_one _).symm)
  have hcross : liftPolySeq 𝒰 (D + D) (fun _ : ℕ => p * 1) =
      liftPolySeq 𝒰 (D + D) (fun _ : ℕ => MvPolynomial.X i * q) := by
    congr 1
  have hL : liftPolySeq 𝒰 (D + D) (fun _ : ℕ => p * 1) = liftPolySeq 𝒰 D (fun _ : ℕ => p) := by
    rw [liftPolySeq_mul 𝒰 D D (fun _ => p) (fun _ => 1) (fun _ => hpd) (fun _ => by simp),
      liftPolySeq_const_one 𝒰 D, mul_one]
  have hR : liftPolySeq 𝒰 (D + D) (fun _ : ℕ => MvPolynomial.X i * q) =
      MvPolynomial.X i * liftPolySeq 𝒰 D (fun _ : ℕ => q) := by
    have hXd : ∀ _ : ℕ, (MvPolynomial.X i : PlanePoly ℂ).totalDegree ≤ D := fun _ => by
      simp [MvPolynomial.totalDegree_X]; exact hD
    rw [liftPolySeq_mul 𝒰 D D (fun _ => MvPolynomial.X i) (fun _ => q) hXd (fun _ => hqd),
      liftPolySeq_const_X 𝒰 D hD i]
  have hq_ne : toFunc (liftPolySeq 𝒰 D (fun _ : ℕ => q)) ≠ 0 :=
    toFunc_ne_zero_iff.mpr (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D (fun _ => q) (fun _ => hqd) (fun _ => hq))
  have hpq : liftPolySeq 𝒰 D (fun _ : ℕ => p) = MvPolynomial.X i * liftPolySeq 𝒰 D (fun _ : ℕ => q) := by
    rw [← hL, hcross, hR]
  unfold ofFrac
  rw [div_eq_iff hq_ne, hpq, toFunc_mul]


lemma liftRatMap_planeId (𝒰 : Ultrafilter ℕ) (D : ℕ) (hD : 1 ≤ D) :
    ∃ hid : ∀ _ : ℕ, HasRatDegLe ℂ D (planeId ℂ),
      liftRatMap 𝒰 D (fun _ => planeId ℂ) hid = planeId (UltraField 𝒰) := by
  have hid : ∀ _ : ℕ, HasRatDegLe ℂ D (planeId ℂ) := fun _ =>
    ⟨MvPolynomial.X 0, 1, MvPolynomial.X 1, 1, one_ne_zero, one_ne_zero,
      by simp [MvPolynomial.totalDegree_X]; exact hD, by simp,
      by simp [MvPolynomial.totalDegree_X]; exact hD, by simp,
      (ofFrac_div_one _).symm, (ofFrac_div_one _).symm⟩
  refine ⟨hid, ?_⟩
  apply Prod.ext
  · exact liftPolySeq_ofFrac_const_eq (𝒰 := 𝒰) (D := D) hD 0
      (Classical.choose (hid 0)) (Classical.choose (Classical.choose_spec (hid 0)))
      (choose_q1_ne_zero (hid 0)) (choose_p1_deg (hid 0)) (choose_q1_deg (hid 0))
      ((choose_f1 (hid 0)).symm.trans (rfl : (planeId ℂ).1 = toFunc (MvPolynomial.X (0 : Fin 2))))
  · exact liftPolySeq_ofFrac_const_eq (𝒰 := 𝒰) (D := D) hD 1
      (Classical.choose (Classical.choose_spec (Classical.choose_spec (hid 0))))
      (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hid 0)))))
      (choose_q2_ne_zero (hid 0)) (choose_p2_deg (hid 0)) (choose_q2_deg (hid 0))
      ((choose_f2 (hid 0)).symm.trans (rfl : (planeId ℂ).2 = toFunc (MvPolynomial.X (1 : Fin 2))))

/-! #### Part 3c: Degree-independence of `liftRatMap`, ultraproduct action, and abelian finite-index subgroup -/

lemma liftPolySeq_coeff_eq_mk (𝒰 : Ultrafilter ℕ) (D : ℕ) (P : ℕ → PlanePoly ℂ)
    (hP : ∀ n, (P n).totalDegree ≤ D) (m : Fin 2 →₀ ℕ) :
    (liftPolySeq 𝒰 D P).coeff m = UltraField.mk 𝒰 (fun n => (P n).coeff m) := by
  by_cases hm : m.sum (fun _ e => e) ≤ D
  · exact liftPolySeq_coeff 𝒰 D P m hP
  · rw [coeff_eq_zero_of_not_mem_monomialsFin2 (liftPolySeq_totalDegree_le 𝒰 D P hP)
      (by rw [mem_monomialsFin2_iff]; omega)]
    symm
    rw [UltraField.mk_eq_zero_iff]
    exact Filter.Eventually.of_forall fun n =>
      coeff_eq_zero_of_not_mem_monomialsFin2 (hP n) (by rw [mem_monomialsFin2_iff]; omega)

lemma liftRatMap_indep_deg (𝒰 : Ultrafilter ℕ) (D₁ D₂ : ℕ) (f : ℕ → PlaneRatMap ℂ)
    (hf₁ : ∀ n, HasRatDegLe ℂ D₁ (f n)) (hf₂ : ∀ n, HasRatDegLe ℂ D₂ (f n)) :
    liftRatMap 𝒰 D₁ f hf₁ = liftRatMap 𝒰 D₂ f hf₂ := by
  have hpoly : ∀ (p q p' q' : ℕ → PlanePoly ℂ),
      (∀ n, (p n).totalDegree ≤ D₁) → (∀ n, (q n).totalDegree ≤ D₁) →
      (∀ n, (p' n).totalDegree ≤ D₂) → (∀ n, (q' n).totalDegree ≤ D₂) →
      (∀ n, q n ≠ 0) → (∀ n, q' n ≠ 0) →
      (∀ n, ofFrac (p n) (q n) = ofFrac (p' n) (q' n)) →
      ofFrac (liftPolySeq 𝒰 D₁ p) (liftPolySeq 𝒰 D₁ q) =
        ofFrac (liftPolySeq 𝒰 D₂ p') (liftPolySeq 𝒰 D₂ q') := by
    intro p q p' q' hp hq hp' hq' hq0 hq'0 heq
    have hcross : ∀ n, (p n * q' n).totalDegree ≤ D₁ + D₂ ∧ (p' n * q n).totalDegree ≤ D₁ + D₂ := fun n =>
      ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp n) (hq' n)),
       (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add (hp' n) (hq n)).trans_eq (add_comm D₂ D₁))⟩
    have hzm : ∀ m : Fin 2 →₀ ℕ, {n : ℕ | (p n * q' n - p' n * q n).coeff m = 0} ∈ (𝒰 : Filter ℕ) :=
      fun m => Filter.Eventually.of_forall fun n => by
        have h0 : p n * q' n = p' n * q n := (ofFrac_eq_iff (hq0 n) (hq'0 n)).mp (heq n)
        show (p n * q' n - p' n * q n).coeff m = 0
        rw [h0, sub_self, poly_coeff_zero]
    have hl1 : liftPolySeq 𝒰 (D₁ + D₂) (fun n => p n * q' n) = liftPolySeq 𝒰 D₁ p * liftPolySeq 𝒰 D₂ q' :=
      liftPolySeq_mul 𝒰 D₁ D₂ p q' hp hq'
    have hl2 : liftPolySeq 𝒰 (D₁ + D₂) (fun n => p' n * q n) = liftPolySeq 𝒰 D₂ p' * liftPolySeq 𝒰 D₁ q := by
      rw [add_comm D₁ D₂]; exact liftPolySeq_mul 𝒰 D₂ D₁ p' q hp' hq
    have hsub : liftPolySeq 𝒰 D₁ p * liftPolySeq 𝒰 D₂ q' = liftPolySeq 𝒰 D₂ p' * liftPolySeq 𝒰 D₁ q := by
      have h0 : liftPolySeq 𝒰 (D₁ + D₂) (fun n => p n * q' n) -
          liftPolySeq 𝒰 (D₁ + D₂) (fun n => p' n * q n) = 0 := by
        apply MvPolynomial.ext; intro m
        rw [liftPolySeq_coeff_sub 𝒰 (D₁ + D₂) (fun n => p n * q' n) (fun n => p' n * q n)
          (fun n => (hcross n).1) (fun n => (hcross n).2) m]
        exact (UltraField.mk_eq_zero_iff (𝒰 := 𝒰)).mpr (hzm m)
      rw [hl1, hl2, sub_eq_zero] at h0; exact h0
    have hq_lift : toFunc (liftPolySeq 𝒰 D₁ q) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D₁ q hq hq0)
    have hq'_lift : toFunc (liftPolySeq 𝒰 D₂ q') ≠ 0 :=
      toFunc_ne_zero_iff.mpr (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D₂ q' hq' hq'0)
    rw [ofFrac, ofFrac, div_eq_div_iff hq_lift hq'_lift, ← toFunc_mul, ← toFunc_mul, hsub]
  unfold liftRatMap
  apply Prod.ext
  · exact hpoly _ _ _ _
      (fun n => choose_p1_deg (hf₁ n)) (fun n => choose_q1_deg (hf₁ n))
      (fun n => choose_p1_deg (hf₂ n)) (fun n => choose_q1_deg (hf₂ n))
      (fun n => choose_q1_ne_zero (hf₁ n)) (fun n => choose_q1_ne_zero (hf₂ n))
      (fun n => (choose_f1 (hf₁ n)).symm.trans (choose_f1 (hf₂ n)))
  · exact hpoly _ _ _ _
      (fun n => choose_p2_deg (hf₁ n)) (fun n => choose_q2_deg (hf₁ n))
      (fun n => choose_p2_deg (hf₂ n)) (fun n => choose_q2_deg (hf₂ n))
      (fun n => choose_q2_ne_zero (hf₁ n)) (fun n => choose_q2_ne_zero (hf₂ n))
      (fun n => (choose_f2 (hf₁ n)).symm.trans (choose_f2 (hf₂ n)))

/-- A sequence of finite groups `A_n` acting faithfully on `ℙ²_ℂ` with uniformly bounded degree `≤ D_g`,
together with dominant birational conjugates `h_n` of a fixed dominant map `h₀ : ℙ²_ℂ ⇢ ℙ²_ℂ`
satisfying `h_n ∘ γ = χ_n(γ) ∘ h_n` for homomorphisms `χ_n : A_n → A_n`.
The plane-model conjugacy maps `φ_n, ψ_n` may have unbounded degree; they are never ultraproducted. -/
structure BoundedFiniteActionSeq (D_h D_g : ℕ)
    {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)] where
  ρ : ∀ n, A n → PlaneRatMap ℂ
  hρ_deg : ∀ n a, @HasRatDegLe ℂ _ D_g (ρ n a)
  hρ_dom : ∀ n a, @jacobian ℂ _ (ρ n a) ≠ 0
  hρ_one : ∀ n, ρ n 1 = planeId ℂ
  hρ_mul : ∀ n a b, ratComp (ρ n a) (ρ n b) (hρ_dom n b) = ρ n (a * b)
  hρ_inj : ∀ n, Function.Injective (ρ n)
  h₀ : PlaneRatMap ℂ
  hh₀_dom : @jacobian ℂ _ h₀ ≠ 0
  φ : ℕ → PlaneRatMap ℂ
  ψ : ℕ → PlaneRatMap ℂ
  hφ_dom : ∀ n, @jacobian ℂ _ (φ n) ≠ 0
  hψ_dom : ∀ n, @jacobian ℂ _ (ψ n) ≠ 0
  hψφ : ∀ n, ratComp (ψ n) (φ n) (hφ_dom n) = planeId ℂ
  hφψ : ∀ n, ratComp (φ n) (ψ n) (hψ_dom n) = planeId ℂ
  h : ℕ → PlaneRatMap ℂ
  hconj : ∀ n, h n = ratComp (ratComp (ψ n) h₀ hh₀_dom) (φ n) (hφ_dom n)
  hh_deg : ∀ n, HasRatDegLe ℂ D_h (h n)
  hh_dom : ∀ n, @jacobian ℂ _ (h n) ≠ 0
  χ : ∀ n, A n → A n
  hχ_one : ∀ n, χ n 1 = 1
  hχ_mul : ∀ n a b, χ n (a * b) = χ n a * χ n b
  hequiv : ∀ n a, ratComp (h n) (ρ n a) (hρ_dom n a) =
    ratComp (ρ n (χ n a)) (h n) (hh_dom n)

lemma BoundedFiniteActionSeq.hh_dom_proof {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (n : ℕ) : jacobian (S.h n) ≠ 0 := by
  rw [S.hconj n]
  exact jacobian_ratComp_ne_zero (S.hφ_dom n) (jacobian_ratComp_ne_zero S.hh₀_dom (S.hψ_dom n))

private lemma one_le_of_planeId {D : ℕ} {f : PlaneRatMap ℂ} (hf : HasRatDegLe ℂ D f)
    (heq : f.1 = toFunc (MvPolynomial.X (0 : Fin 2))) : 1 ≤ D := by
  obtain ⟨p₁, q₁, p₂, q₂, hq₁, _, hp₁d, _, _, _, hf1, _⟩ := hf
  by_contra hlt
  have h0 : p₁.totalDegree = 0 := by omega
  have hc0 : p₁ = MvPolynomial.C (p₁.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hof : ofFrac p₁ q₁ = ofFrac (MvPolynomial.X (0 : Fin 2)) 1 := by
    rw [← hf1, heq, ofFrac_div_one]
  have hmul : MvPolynomial.X (0 : Fin 2) * q₁ = MvPolynomial.C (p₁.coeff 0) := by
    have hcross := (ofFrac_eq_iff hq₁ one_ne_zero).mp hof
    rw [mul_one, hc0] at hcross
    exact hcross.symm
  have hq0 : q₁ = 0 := by
    have hcross' : MvPolynomial.C (p₁.coeff 0) = MvPolynomial.X (0 : Fin 2) * q₁ := by
      rw [← hc0]; simpa [mul_one] using (ofFrac_eq_iff hq₁ one_ne_zero).mp hof
    have hc0' : p₁.coeff 0 = 0 := by
      have h0 := congr_arg (MvPolynomial.eval (0 : Fin 2 → ℂ)) hcross'
      simp only [MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, Pi.zero_apply, zero_mul] at h0
      exact h0
    rw [hc0', map_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (MvPolynomial.X_ne_zero (0 : Fin 2))
  exact hq₁ hq0

lemma BoundedFiniteActionSeq.one_le_D_g {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) : 1 ≤ D_g :=
  one_le_of_planeId (S.hρ_deg 0 1) (by rw [S.hρ_one 0]; rfl)

/-- Ultraproduct limit `h_∞ : ℙ²_K ⇢ ℙ²_K` over `K = UltraField 𝒰`. -/
def ultraH {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) :
    PlaneRatMap (UltraField 𝒰) :=
  liftRatMap 𝒰 D_h S.h S.hh_deg

theorem ultraH_dom {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) :
    jacobian (ultraH (𝒰 := 𝒰) S) ≠ 0 :=
  liftRatMap_dom 𝒰 D_h S.h S.hh_deg S.hh_dom_proof

/-- Ultraproduct of a sequence of group elements `a : ∀ n, A n` as a dominant plane rational map. -/
def ultraElem {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (a : ∀ n, A n) : PlaneRatMap (UltraField 𝒰) :=
  liftRatMap 𝒰 D_g (fun n => S.ρ n (a n)) (fun n => S.hρ_deg n (a n))

lemma ultraElem_dom {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (a : ∀ n, A n) :
    jacobian (ultraElem (𝒰 := 𝒰) S a) ≠ 0 :=
  liftRatMap_dom 𝒰 D_g _ _ (fun n => S.hρ_dom n (a n))

lemma ultraElem_one {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) :
    ultraElem (𝒰 := 𝒰) S (fun n => (1 : A n)) = planeId (UltraField 𝒰) := by
  obtain ⟨hid, hEq⟩ := liftRatMap_planeId 𝒰 D_g S.one_le_D_g
  have h1 : ultraElem (𝒰 := 𝒰) S (fun n => (1 : A n)) =
      liftRatMap 𝒰 D_g (fun _ => planeId ℂ) hid := by
    apply liftRatMap_eq_of_ae_eq 𝒰 D_g _ _ _ hid
    exact Filter.Eventually.of_forall fun n => by
      have hone := S.hρ_one n
      exact ⟨congr_arg Prod.fst hone, congr_arg Prod.snd hone⟩
  rw [h1, hEq]

lemma ultraElem_mul {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (a b : ∀ n, A n) :
    ratComp (ultraElem (𝒰 := 𝒰) S a) (ultraElem (𝒰 := 𝒰) S b) (ultraElem_dom S b) =
      ultraElem (𝒰 := 𝒰) S (fun n => a n * b n) := by
  unfold ultraElem
  rw [← liftRatMap_ratComp 𝒰 D_g D_g (fun n => S.ρ n (a n)) (fun n => S.ρ n (b n))
    (fun n => S.hρ_deg n (a n)) (fun n => S.hρ_deg n (b n)) (fun n => S.hρ_dom n (b n))]
  refine (liftRatMap_indep_deg 𝒰 (2 * D_g * D_g) D_g
    (fun n => ratComp (S.ρ n (a n)) (S.ρ n (b n)) (S.hρ_dom n (b n)))
    (fun n => hasRatDegLe_ratComp (S.hρ_deg n (a n)) (S.hρ_deg n (b n)) (S.hρ_dom n (b n)))
    (fun n => by rw [S.hρ_mul n (a n) (b n)]; exact S.hρ_deg n (a n * b n))).trans ?_
  apply liftRatMap_eq_of_ae_eq 𝒰 D_g
  exact Filter.Eventually.of_forall fun n => by
    have hm := S.hρ_mul n (a n) (b n)
    exact ⟨congr_arg Prod.fst hm, congr_arg Prod.snd hm⟩

/-- Helper: if `liftPolySeq 𝒰 D p₁ = MvPolynomial.X i * liftPolySeq 𝒰 D q₁`, then `p₁ n = X i * q₁ n`
for `𝒰`-almost all `n`. -/
private lemma liftPolySeq_eq_X_mul_ae {𝒰 : Ultrafilter ℕ} {D : ℕ} (i : Fin 2)
    (p₁ q₁ : ℕ → PlanePoly ℂ) (hp₁d : ∀ n, (p₁ n).totalDegree ≤ D)
    (hq₁d : ∀ n, (q₁ n).totalDegree ≤ D) (hD : 1 ≤ D)
    (heq : liftPolySeq 𝒰 D p₁ = MvPolynomial.X i * liftPolySeq 𝒰 D q₁) :
    {n : ℕ | p₁ n = MvPolynomial.X i * q₁ n} ∈ (𝒰 : Filter ℕ) := by
  have h1_lift : liftPolySeq 𝒰 D (fun _ : ℕ => (1 : PlanePoly ℂ)) = 1 := by
    have hdeg1 : ∀ n : ℕ, (MvPolynomial.C (1 : ℂ) : PlanePoly ℂ).totalDegree ≤ D := fun _ => by simp
    have h1eq : (fun _ : ℕ => (1 : PlanePoly ℂ)) = (fun _ : ℕ => MvPolynomial.C (1 : ℂ)) :=
      funext fun _ => (map_one MvPolynomial.C).symm
    rw [h1eq]; apply MvPolynomial.ext; intro m
    rw [liftPolySeq_coeff_eq_mk 𝒰 D _ hdeg1 m, MvPolynomial.coeff_C, MvPolynomial.coeff_one]
    by_cases hm : m = 0
    · subst hm; simp only [↓reduceIte]; rfl
    · simp only [Ne.symm hm, ↓reduceIte]; show UltraField.mk 𝒰 (fun _ : ℕ => (0 : ℂ)) = 0; rfl
  have hXi_lift : liftPolySeq 𝒰 D (fun _ : ℕ => (MvPolynomial.X i : PlanePoly ℂ)) = MvPolynomial.X i := by
    apply MvPolynomial.ext; intro m
    rw [liftPolySeq_coeff_eq_mk 𝒰 D _ (fun _ => by simp [MvPolynomial.totalDegree_X]; exact hD) m]
    have hXi : ∀ t : Fin 2 →₀ ℕ, (MvPolynomial.X i : PlanePoly ℂ).coeff t =
        if Finsupp.single i 1 = t then 1 else 0 := fun t => by
      show (MvPolynomial.monomial (Finsupp.single i 1) (1 : ℂ)).coeff t = _
      rw [MvPolynomial.coeff_monomial]
    have hXi_eq : (fun _ : ℕ => (MvPolynomial.X i : PlanePoly ℂ).coeff m) =
        (fun _ : ℕ => if Finsupp.single i 1 = m then (1 : ℂ) else (0 : ℂ)) := funext fun _ => hXi m
    change UltraField.mk 𝒰 _ = _; rw [hXi_eq, MvPolynomial.coeff_X]
    by_cases hm : m = Finsupp.single i 1
    · subst hm; simp only [↓reduceIte]; rfl
    · simp only [Ne.symm hm, ↓reduceIte]; show UltraField.mk 𝒰 (fun _ : ℕ => (0 : ℂ)) = 0; rfl
  have hp_d : ∀ n, (p₁ n * 1).totalDegree ≤ D + D := fun n =>
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_one, add_zero]; exact (hp₁d n).trans (Nat.le_add_right _ _))
  have hq_d : ∀ n, (MvPolynomial.X i * q₁ n).totalDegree ≤ D + D := fun n =>
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X]; have := hq₁d n; omega)
  have hzm : ∀ m : Fin 2 →₀ ℕ, {n : ℕ | (p₁ n * 1 - MvPolynomial.X i * q₁ n).coeff m = 0} ∈ (𝒰 : Filter ℕ) := by
    intro m
    have hL : (liftPolySeq 𝒰 D p₁).coeff m = (liftPolySeq 𝒰 (D + D) (fun n => p₁ n * 1)).coeff m := by
      rw [liftPolySeq_mul 𝒰 D D p₁ (fun _ => 1) hp₁d (fun _ => by simp), h1_lift, mul_one]
    have hR : (MvPolynomial.X i * liftPolySeq 𝒰 D q₁).coeff m =
        (liftPolySeq 𝒰 (D + D) (fun n => MvPolynomial.X i * q₁ n)).coeff m := by
      rw [liftPolySeq_mul 𝒰 D D (fun _ => MvPolynomial.X i) q₁
        (fun _ => by simp [MvPolynomial.totalDegree_X]; exact hD) hq₁d, hXi_lift]
    have hc := congr_arg (fun R : PlanePoly (UltraField 𝒰) => R.coeff m) heq
    rw [hL, hR] at hc
    have hfn : (fun n => (p₁ n * 1 - MvPolynomial.X i * q₁ n).coeff m) =
        (fun n => (p₁ n * 1).coeff m - (MvPolynomial.X i * q₁ n).coeff m) := by
      funext n; simp
    have hset : {n : ℕ | (p₁ n * 1 - MvPolynomial.X i * q₁ n).coeff m = 0} =
        {n : ℕ | (p₁ n * 1).coeff m - (MvPolynomial.X i * q₁ n).coeff m = 0} := by
      ext n; simp
    change {n : ℕ | (p₁ n * 1 - MvPolynomial.X i * q₁ n).coeff m = 0} ∈ (𝒰 : Filter ℕ)
    rw [hset]
    have hc' : UltraField.mk 𝒰 (fun n => (p₁ n * 1).coeff m) =
        UltraField.mk 𝒰 (fun n => (MvPolynomial.X i * q₁ n).coeff m) := by
      rw [← liftPolySeq_coeff_eq_mk 𝒰 (D + D) (fun n => p₁ n * 1) hp_d m,
          ← liftPolySeq_coeff_eq_mk 𝒰 (D + D) (fun n => MvPolynomial.X i * q₁ n) hq_d m]
      exact hc
    have h0 : UltraField.mk 𝒰 (fun n => (p₁ n * 1).coeff m - (MvPolynomial.X i * q₁ n).coeff m) = 0 := by
      have hsub : UltraField.mk 𝒰 (fun n => (p₁ n * 1).coeff m - (MvPolynomial.X i * q₁ n).coeff m) =
          UltraField.mk 𝒰 (fun n => (p₁ n * 1).coeff m) -
          UltraField.mk 𝒰 (fun n => (MvPolynomial.X i * q₁ n).coeff m) :=
        (UltraField.mk_sub (𝒰 := 𝒰) (fun n => (p₁ n * 1).coeff m) (fun n => (MvPolynomial.X i * q₁ n).coeff m)).symm
      rw [hsub]; exact sub_eq_zero.mpr hc'
    exact (UltraField.mk_eq_zero_iff (𝒰 := 𝒰)).mp h0
  have hdiff : liftPolySeq 𝒰 (D + D) (fun n => p₁ n * 1 - MvPolynomial.X i * q₁ n) = 0 := by
    apply MvPolynomial.ext; intro m
    rw [liftPolySeq_coeff_eq_mk 𝒰 (D + D) _ (fun n => (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (hp_d n) (hq_d n))) m, poly_coeff_zero]
    exact (UltraField.mk_eq_zero_iff (𝒰 := 𝒰)).mpr (hzm m)
  have hbi : (⋂ m ∈ monomialsFin2 (D + D), {n : ℕ | (p₁ n - MvPolynomial.X i * q₁ n).coeff m = 0}) ∈ (𝒰 : Filter ℕ) :=
    UltraField.biInter_finset_mem_ultra (monomialsFin2 (D + D)) _ fun m _ => by
      have hset : {n : ℕ | (p₁ n - MvPolynomial.X i * q₁ n).coeff m = 0} =
          {n : ℕ | (p₁ n * 1 - MvPolynomial.X i * q₁ n).coeff m = 0} := by
        ext n; simp
      change {n : ℕ | (p₁ n - MvPolynomial.X i * q₁ n).coeff m = 0} ∈ (𝒰 : Filter ℕ)
      rw [hset]; exact hzm m
  exact 𝒰.sets_of_superset hbi fun n hn => by
    apply MvPolynomial.ext; intro m
    rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
    by_cases hm : m ∈ monomialsFin2 (D + D)
    · exact (Set.mem_iInter₂.mp hn) m hm
    · have hL0 : (p₁ n).coeff m = 0 := coeff_eq_zero_of_not_mem_monomialsFin2 ((hp₁d n).trans (Nat.le_add_right _ _)) hm
      have hR0 : (MvPolynomial.X i * q₁ n).coeff m = 0 := coeff_eq_zero_of_not_mem_monomialsFin2
        ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X]; have := hq₁d n; omega)) hm
      rw [MvPolynomial.coeff_sub, hL0, hR0, sub_self]

private lemma liftPolySeq_eq_of_ae {𝒰 : Ultrafilter ℕ} {D : ℕ}
    (p₁ p₂ : ℕ → PlanePoly ℂ) (hp₁d : ∀ n, (p₁ n).totalDegree ≤ D)
    (hp₂d : ∀ n, (p₂ n).totalDegree ≤ D)
    (heq : liftPolySeq 𝒰 D p₁ = liftPolySeq 𝒰 D p₂) :
    {n : ℕ | p₁ n = p₂ n} ∈ (𝒰 : Filter ℕ) := by
  have hzm : ∀ m : Fin 2 →₀ ℕ, {n : ℕ | (p₁ n).coeff m = (p₂ n).coeff m} ∈ (𝒰 : Filter ℕ) := by
    intro m
    have hc : UltraField.mk 𝒰 (fun n => (p₁ n).coeff m) = UltraField.mk 𝒰 (fun n => (p₂ n).coeff m) := by
      have := congr_arg (fun R : PlanePoly (UltraField 𝒰) => R.coeff m) heq
      rw [liftPolySeq_coeff_eq_mk 𝒰 D p₁ hp₁d m, liftPolySeq_coeff_eq_mk 𝒰 D p₂ hp₂d m] at this
      exact this
    have h0 : UltraField.mk 𝒰 (fun n => (p₁ n).coeff m - (p₂ n).coeff m) = 0 := by
      have hsub : UltraField.mk 𝒰 (fun n => (p₁ n).coeff m - (p₂ n).coeff m) =
          UltraField.mk 𝒰 (fun n => (p₁ n).coeff m) - UltraField.mk 𝒰 (fun n => (p₂ n).coeff m) :=
        (UltraField.mk_sub (𝒰 := 𝒰) (fun n => (p₁ n).coeff m) (fun n => (p₂ n).coeff m)).symm
      rw [hsub]; exact sub_eq_zero.mpr hc
    have hset : {n : ℕ | (p₁ n).coeff m - (p₂ n).coeff m = 0} = {n : ℕ | (p₁ n).coeff m = (p₂ n).coeff m} := by
      ext n; simp [sub_eq_zero]
    exact hset ▸ (UltraField.mk_eq_zero_iff (𝒰 := 𝒰)).mp h0
  have hbi : (⋂ m ∈ monomialsFin2 D, {n : ℕ | (p₁ n).coeff m = (p₂ n).coeff m}) ∈ (𝒰 : Filter ℕ) :=
    UltraField.biInter_finset_mem_ultra (monomialsFin2 D) _ fun m _ => hzm m
  exact 𝒰.sets_of_superset hbi fun n hn => by
    apply MvPolynomial.ext; intro m
    by_cases hm : m ∈ monomialsFin2 D
    · exact (Set.mem_iInter₂.mp hn) m hm
    · rw [coeff_eq_zero_of_not_mem_monomialsFin2 (hp₁d n) hm,
          coeff_eq_zero_of_not_mem_monomialsFin2 (hp₂d n) hm]

private lemma liftRatMap_eq_ae {𝒰 : Ultrafilter ℕ} {D : ℕ}
    (f₁ f₂ : ℕ → PlaneRatMap ℂ) (hf₁ : ∀ n, HasRatDegLe ℂ D (f₁ n))
    (hf₂ : ∀ n, HasRatDegLe ℂ D (f₂ n))
    (heq : liftRatMap 𝒰 D f₁ hf₁ = liftRatMap 𝒰 D f₂ hf₂) :
    {n : ℕ | f₁ n = f₂ n} ∈ (𝒰 : Filter ℕ) := by
  have hcoord : ∀ (c : PlaneRatMap ℂ → PlaneFunc ℂ),
      (∀ f, c f = (f.1)) ∨ (∀ f, c f = (f.2)) → True := fun _ _ => trivial
  have h1_ae : {n : ℕ | Classical.choose (hf₁ n) * Classical.choose (Classical.choose_spec (hf₂ n)) =
      Classical.choose (hf₂ n) * Classical.choose (Classical.choose_spec (hf₁ n))} ∈ (𝒰 : Filter ℕ) := by
    have hq₁ : liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (hf₁ n))) ≠ 0 :=
      liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D _ (fun n => choose_q1_deg (hf₁ n)) (fun n => choose_q1_ne_zero (hf₁ n))
    have hq₂ : liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (hf₂ n))) ≠ 0 :=
      liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D _ (fun n => choose_q1_deg (hf₂ n)) (fun n => choose_q1_ne_zero (hf₂ n))
    have hof : ofFrac (liftPolySeq 𝒰 D (fun n => Classical.choose (hf₁ n)))
        (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (hf₁ n)))) =
        ofFrac (liftPolySeq 𝒰 D (fun n => Classical.choose (hf₂ n)))
        (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (hf₂ n)))) :=
      congr_arg Prod.fst heq
    have hc := (ofFrac_eq_iff hq₁ hq₂).mp hof
    have hpoly : liftPolySeq 𝒰 (D + D)
        (fun n => Classical.choose (hf₁ n) * Classical.choose (Classical.choose_spec (hf₂ n))) =
        liftPolySeq 𝒰 (D + D)
        (fun n => Classical.choose (hf₂ n) * Classical.choose (Classical.choose_spec (hf₁ n))) :=
      (liftPolySeq_mul 𝒰 D D _ _ (fun n => choose_p1_deg (hf₁ n)) (fun n => choose_q1_deg (hf₂ n))).trans
        (hc.trans (liftPolySeq_mul 𝒰 D D _ _ (fun n => choose_p1_deg (hf₂ n)) (fun n => choose_q1_deg (hf₁ n))).symm)
    exact liftPolySeq_eq_of_ae (𝒰 := 𝒰) (D := D + D) _ _
      (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (choose_p1_deg (hf₁ n)) (choose_q1_deg (hf₂ n))))
      (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (choose_p1_deg (hf₂ n)) (choose_q1_deg (hf₁ n)))) hpoly
  have h2_ae : {n : ℕ | Classical.choose (Classical.choose_spec (Classical.choose_spec (hf₁ n))) *
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf₂ n)))) =
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hf₂ n))) *
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf₁ n))))} ∈ (𝒰 : Filter ℕ) := by
    have hq₁ : liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf₁ n))))) ≠ 0 :=
      liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D _ (fun n => choose_q2_deg (hf₁ n)) (fun n => choose_q2_ne_zero (hf₁ n))
    have hq₂ : liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf₂ n))))) ≠ 0 :=
      liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D _ (fun n => choose_q2_deg (hf₂ n)) (fun n => choose_q2_ne_zero (hf₂ n))
    have hof : ofFrac (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf₁ n)))))
        (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf₁ n)))))) =
        ofFrac (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf₂ n)))))
        (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf₂ n)))))) :=
      congr_arg Prod.snd heq
    have hc := (ofFrac_eq_iff hq₁ hq₂).mp hof
    have hpoly : liftPolySeq 𝒰 (D + D)
        (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf₁ n))) *
          Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf₂ n))))) =
        liftPolySeq 𝒰 (D + D)
        (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf₂ n))) *
          Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf₁ n))))) :=
      (liftPolySeq_mul 𝒰 D D _ _ (fun n => choose_p2_deg (hf₁ n)) (fun n => choose_q2_deg (hf₂ n))).trans
        (hc.trans (liftPolySeq_mul 𝒰 D D _ _ (fun n => choose_p2_deg (hf₂ n)) (fun n => choose_q2_deg (hf₁ n))).symm)
    exact liftPolySeq_eq_of_ae (𝒰 := 𝒰) (D := D + D) _ _
      (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (choose_p2_deg (hf₁ n)) (choose_q2_deg (hf₂ n))))
      (fun n => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (choose_p2_deg (hf₂ n)) (choose_q2_deg (hf₁ n)))) hpoly
  have hinter := 𝒰.inter_mem h1_ae h2_ae
  exact 𝒰.sets_of_superset hinter fun n ⟨h1n, h2n⟩ =>
    Prod.ext ((choose_f1 (hf₁ n)).trans (((ofFrac_eq_iff (choose_q1_ne_zero (hf₁ n)) (choose_q1_ne_zero (hf₂ n))).mpr h1n).trans (choose_f1 (hf₂ n)).symm))
      ((choose_f2 (hf₁ n)).trans (((ofFrac_eq_iff (choose_q2_ne_zero (hf₁ n)) (choose_q2_ne_zero (hf₂ n))).mpr h2n).trans (choose_f2 (hf₂ n)).symm))

/-- Faithfulness of the ultraproduct representation: if `ultraElem S a = planeId K`, then `a n = 1`
for `𝒰`-almost all `n`. -/
lemma ultraElem_eq_planeId_ae {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (a : ∀ n, A n)
    (heq : ultraElem (𝒰 := 𝒰) S a = planeId (UltraField 𝒰)) :
    {n : ℕ | a n = 1} ∈ (𝒰 : Filter ℕ) := by
  let p₁ := fun n => Classical.choose (S.hρ_deg n (a n))
  let q₁ := fun n => Classical.choose (Classical.choose_spec (S.hρ_deg n (a n)))
  let p₂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (S.hρ_deg n (a n))))
  let q₂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (S.hρ_deg n (a n)))))
  have hp₁d : ∀ n, (p₁ n).totalDegree ≤ D_g := fun n => choose_p1_deg (S.hρ_deg n (a n))
  have hq₁d : ∀ n, (q₁ n).totalDegree ≤ D_g := fun n => choose_q1_deg (S.hρ_deg n (a n))
  have hp₂d : ∀ n, (p₂ n).totalDegree ≤ D_g := fun n => choose_p2_deg (S.hρ_deg n (a n))
  have hq₂d : ∀ n, (q₂ n).totalDegree ≤ D_g := fun n => choose_q2_deg (S.hρ_deg n (a n))
  have hq₁0 : ∀ n, q₁ n ≠ 0 := fun n => choose_q1_ne_zero (S.hρ_deg n (a n))
  have hq₂0 : ∀ n, q₂ n ≠ 0 := fun n => choose_q2_ne_zero (S.hρ_deg n (a n))
  have hf1 : ∀ n, (S.ρ n (a n)).1 = ofFrac (p₁ n) (q₁ n) := fun n => choose_f1 (S.hρ_deg n (a n))
  have hf2 : ∀ n, (S.ρ n (a n)).2 = ofFrac (p₂ n) (q₂ n) := fun n => choose_f2 (S.hρ_deg n (a n))
  have heq1 : liftPolySeq 𝒰 D_g p₁ = MvPolynomial.X 0 * liftPolySeq 𝒰 D_g q₁ := by
    have hfst := congr_arg Prod.fst heq
    change ofFrac (liftPolySeq 𝒰 D_g p₁) (liftPolySeq 𝒰 D_g q₁) = toFunc (MvPolynomial.X (0 : Fin 2)) at hfst
    have hq_ne : toFunc (liftPolySeq 𝒰 D_g q₁) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D_g q₁ hq₁d hq₁0)
    unfold ofFrac at hfst; rw [div_eq_iff hq_ne] at hfst
    apply toFunc_injective; rw [toFunc_mul]; exact hfst
  have heq2 : liftPolySeq 𝒰 D_g p₂ = MvPolynomial.X 1 * liftPolySeq 𝒰 D_g q₂ := by
    have hsnd := congr_arg Prod.snd heq
    change ofFrac (liftPolySeq 𝒰 D_g p₂) (liftPolySeq 𝒰 D_g q₂) = toFunc (MvPolynomial.X (1 : Fin 2)) at hsnd
    have hq_ne : toFunc (liftPolySeq 𝒰 D_g q₂) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D_g q₂ hq₂d hq₂0)
    unfold ofFrac at hsnd; rw [div_eq_iff hq_ne] at hsnd
    apply toFunc_injective; rw [toFunc_mul]; exact hsnd
  have hae1 := liftPolySeq_eq_X_mul_ae (𝒰 := 𝒰) 0 p₁ q₁ hp₁d hq₁d S.one_le_D_g heq1
  have hae2 := liftPolySeq_eq_X_mul_ae (𝒰 := 𝒰) 1 p₂ q₂ hp₂d hq₂d S.one_le_D_g heq2
  exact 𝒰.sets_of_superset (𝒰.inter_mem hae1 hae2) fun n ⟨h1, h2⟩ => by
    apply S.hρ_inj n
    have hone := S.hρ_one n
    rw [hone]
    apply Prod.ext
    · change (S.ρ n (a n)).1 = toFunc (MvPolynomial.X (0 : Fin 2))
      rw [hf1 n]; change toFunc (p₁ n) / toFunc (q₁ n) = _; rw [h1, toFunc_mul, mul_div_cancel_right₀ _ (toFunc_ne_zero_iff.mpr (hq₁0 n))]
    · change (S.ρ n (a n)).2 = toFunc (MvPolynomial.X (1 : Fin 2))
      rw [hf2 n]; change toFunc (p₂ n) / toFunc (q₂ n) = _; rw [h2, toFunc_mul, mul_div_cancel_right₀ _ (toFunc_ne_zero_iff.mpr (hq₂0 n))]

/-- The ultraproduct subgroup `A_∞ ≤ Bir(ℙ²_K)`. -/
def ultraA {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) :
    Set (PlaneRatMap (UltraField 𝒰)) :=
  { g | ∃ a : ∀ n, A n, g = ultraElem (𝒰 := 𝒰) S a }

lemma planeId_mem_ultraA {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) :
    planeId (UltraField 𝒰) ∈ ultraA (𝒰 := 𝒰) S :=
  ⟨fun _ => 1, (ultraElem_one S).symm⟩

lemma ultraA_dom {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A))
    {g : PlaneRatMap (UltraField 𝒰)} (hg : g ∈ ultraA (𝒰 := 𝒰) S) : jacobian g ≠ 0 := by
  obtain ⟨a, rfl⟩ := hg; exact ultraElem_dom S a

lemma ultraA_mul {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A))
    {g₁ g₂ : PlaneRatMap (UltraField 𝒰)} (hg₁ : g₁ ∈ ultraA (𝒰 := 𝒰) S) (hg₂ : g₂ ∈ ultraA (𝒰 := 𝒰) S) :
    ratComp g₁ g₂ (ultraA_dom S hg₂) ∈ ultraA (𝒰 := 𝒰) S := by
  obtain ⟨a₁, rfl⟩ := hg₁
  obtain ⟨a₂, rfl⟩ := hg₂
  exact ⟨fun n => a₁ n * a₂ n, ultraElem_mul S a₁ a₂⟩

lemma ultraA_inv {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A))
    {g : PlaneRatMap (UltraField 𝒰)} (hg : g ∈ ultraA (𝒰 := 𝒰) S) :
    ∃ g_inv ∈ ultraA (𝒰 := 𝒰) S, ∃ h1 : jacobian g ≠ 0, ∃ h2 : jacobian g_inv ≠ 0,
      ratComp g g_inv h2 = planeId (UltraField 𝒰) ∧
      ratComp g_inv g h1 = planeId (UltraField 𝒰) := by
  obtain ⟨a, rfl⟩ := hg
  refine ⟨ultraElem S (fun n => (a n)⁻¹), ⟨fun n => (a n)⁻¹, rfl⟩, ultraElem_dom S a,
    ultraElem_dom S (fun n => (a n)⁻¹), ?_, ?_⟩
  · rw [ultraElem_mul S a (fun n => (a n)⁻¹)]
    have h1 : ultraElem (𝒰 := 𝒰) S (fun n => a n * (a n)⁻¹) = ultraElem (𝒰 := 𝒰) S (fun _ => 1) := by
      apply liftRatMap_eq_of_ae_eq 𝒰 D_g
      exact Filter.Eventually.of_forall fun n => by
        have hm : a n * (a n)⁻¹ = 1 := mul_inv_cancel (a n)
        exact ⟨congr_arg (fun x => (S.ρ n x).1) hm, congr_arg (fun x => (S.ρ n x).2) hm⟩
    rw [h1, ultraElem_one S]
  · rw [ultraElem_mul S (fun n => (a n)⁻¹) a]
    have h1 : ultraElem (𝒰 := 𝒰) S (fun n => (a n)⁻¹ * a n) = ultraElem (𝒰 := 𝒰) S (fun _ => 1) := by
      apply liftRatMap_eq_of_ae_eq 𝒰 D_g
      exact Filter.Eventually.of_forall fun n => by
        have hm : (a n)⁻¹ * a n = 1 := inv_mul_cancel (a n)
        exact ⟨congr_arg (fun x => (S.ρ n x).1) hm, congr_arg (fun x => (S.ρ n x).2) hm⟩
    rw [h1, ultraElem_one S]

/-- Well-defined ultraproduct homomorphism `χ_∞ : A_∞ → A_∞` satisfying `h_∞ ∘ g = χ_∞(g) ∘ h_∞`. -/
noncomputable def ultraX {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A))
    (g : PlaneRatMap (UltraField 𝒰)) : PlaneRatMap (UltraField 𝒰) :=
  letI := Classical.dec
  if hg : g ∈ ultraA (𝒰 := 𝒰) S then
    ultraElem (𝒰 := 𝒰) S (fun n => S.χ n (Classical.choose hg n))
  else planeId (UltraField 𝒰)

lemma ultraX_mem {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A))
    {g : PlaneRatMap (UltraField 𝒰)} (hg : g ∈ ultraA (𝒰 := 𝒰) S) :
    ultraX (𝒰 := 𝒰) S g ∈ ultraA (𝒰 := 𝒰) S := by
  unfold ultraX; simp only [hg, ↓reduceDIte]; exact ⟨_, rfl⟩

lemma ultraX_eq_of_ae {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A))
    {a b : ∀ n, A n} (hab : {n : ℕ | a n = b n} ∈ (𝒰 : Filter ℕ)) :
    ultraElem (𝒰 := 𝒰) S a = ultraElem (𝒰 := 𝒰) S b := by
  apply liftRatMap_eq_of_ae_eq 𝒰 D_g
  exact 𝒰.sets_of_superset hab fun n hn => by
    change (S.ρ n (a n)).1 = (S.ρ n (b n)).1 ∧ (S.ρ n (a n)).2 = (S.ρ n (b n)).2
    rw [hn]; exact ⟨rfl, rfl⟩

lemma ultraX_eq_ultraElem {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (a : ∀ n, A n) :
    ultraX (𝒰 := 𝒰) S (ultraElem (𝒰 := 𝒰) S a) = ultraElem (𝒰 := 𝒰) S (fun n => S.χ n (a n)) := by
  have hg : ultraElem (𝒰 := 𝒰) S a ∈ ultraA (𝒰 := 𝒰) S := ⟨a, rfl⟩
  unfold ultraX; simp only [hg, ↓reduceDIte]
  have hρeq := liftRatMap_eq_ae (𝒰 := 𝒰) (D := D_g) _ _
    (fun n => S.hρ_deg n (Classical.choose hg n)) (fun n => S.hρ_deg n (a n)) (Classical.choose_spec hg).symm
  have hae : {n : ℕ | Classical.choose hg n = a n} ∈ (𝒰 : Filter ℕ) :=
    𝒰.sets_of_superset hρeq fun n hn => S.hρ_inj n hn
  exact ultraX_eq_of_ae S (𝒰.sets_of_superset hae fun n hn => congr_arg (S.χ n) hn)

lemma ultraX_one {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) :
    ultraX (𝒰 := 𝒰) S (planeId (UltraField 𝒰)) = planeId (UltraField 𝒰) := by
  rw [← ultraElem_one S, ultraX_eq_ultraElem S]
  have h1 : ultraElem (𝒰 := 𝒰) S (fun n => S.χ n 1) = ultraElem (𝒰 := 𝒰) S (fun _ => 1) := by
    apply liftRatMap_eq_of_ae_eq 𝒰 D_g
    exact Filter.Eventually.of_forall fun n => by
      have hχ1 : S.ρ n (S.χ n 1) = S.ρ n 1 := by rw [S.hχ_one n]
      exact ⟨congr_arg Prod.fst hχ1, congr_arg Prod.snd hχ1⟩
  rw [h1, ultraElem_one S]

lemma ultraX_mul {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A))
    {g₁ g₂ : PlaneRatMap (UltraField 𝒰)} (hg₁ : g₁ ∈ ultraA (𝒰 := 𝒰) S) (hg₂ : g₂ ∈ ultraA (𝒰 := 𝒰) S) :
    ultraX (𝒰 := 𝒰) S (ratComp g₁ g₂ (ultraA_dom S hg₂)) =
      ratComp (ultraX (𝒰 := 𝒰) S g₁) (ultraX (𝒰 := 𝒰) S g₂)
        (ultraA_dom S (ultraX_mem S hg₂)) := by
  obtain ⟨a₁, rfl⟩ := hg₁
  obtain ⟨a₂, rfl⟩ := hg₂
  have h1 : ultraX (𝒰 := 𝒰) S (ultraElem (𝒰 := 𝒰) S a₁) = ultraElem (𝒰 := 𝒰) S (fun n => S.χ n (a₁ n)) :=
    ultraX_eq_ultraElem S a₁
  have h2 : ultraX (𝒰 := 𝒰) S (ultraElem (𝒰 := 𝒰) S a₂) = ultraElem (𝒰 := 𝒰) S (fun n => S.χ n (a₂ n)) :=
    ultraX_eq_ultraElem S a₂
  have h12 : ratComp (ultraX (𝒰 := 𝒰) S (ultraElem (𝒰 := 𝒰) S a₁))
      (ultraX (𝒰 := 𝒰) S (ultraElem (𝒰 := 𝒰) S a₂))
      (ultraA_dom S (ultraX_mem S ⟨a₂, rfl⟩)) =
      ultraElem (𝒰 := 𝒰) S (fun n => S.χ n (a₁ n) * S.χ n (a₂ n)) := by
    have hstep1 : ratComp (ultraX (𝒰 := 𝒰) S (ultraElem (𝒰 := 𝒰) S a₁))
        (ultraX (𝒰 := 𝒰) S (ultraElem (𝒰 := 𝒰) S a₂))
        (ultraA_dom S (ultraX_mem S ⟨a₂, rfl⟩)) =
        ratComp (ultraX (𝒰 := 𝒰) S (ultraElem (𝒰 := 𝒰) S a₁))
          (ultraElem (𝒰 := 𝒰) S (fun n => S.χ n (a₂ n)))
          (ultraElem_dom S (fun n => S.χ n (a₂ n))) :=
      ratComp_congr_right (ultraA_dom S (ultraX_mem S ⟨a₂, rfl⟩))
        (ultraElem_dom S (fun n => S.χ n (a₂ n))) h2
    rw [hstep1]
    have hstep2 : ratComp (ultraX (𝒰 := 𝒰) S (ultraElem (𝒰 := 𝒰) S a₁))
          (ultraElem (𝒰 := 𝒰) S (fun n => S.χ n (a₂ n)))
          (ultraElem_dom S (fun n => S.χ n (a₂ n))) =
        ratComp (ultraElem (𝒰 := 𝒰) S (fun n => S.χ n (a₁ n)))
          (ultraElem (𝒰 := 𝒰) S (fun n => S.χ n (a₂ n)))
          (ultraElem_dom S (fun n => S.χ n (a₂ n))) :=
      ratComp_congr_left (ultraElem_dom S (fun n => S.χ n (a₂ n))) h1
    rw [hstep2]
    exact ultraElem_mul S (fun n => S.χ n (a₁ n)) (fun n => S.χ n (a₂ n))
  rw [h12, ultraElem_mul S a₁ a₂, ultraX_eq_ultraElem S]
  apply liftRatMap_eq_of_ae_eq 𝒰 D_g
  exact Filter.Eventually.of_forall fun n => by
    have hm : S.ρ n (S.χ n (a₁ n * a₂ n)) = S.ρ n (S.χ n (a₁ n) * S.χ n (a₂ n)) := by rw [S.hχ_mul n]
    exact ⟨congr_arg Prod.fst hm, congr_arg Prod.snd hm⟩

lemma ultraH_equiv {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A))
    {g : PlaneRatMap (UltraField 𝒰)} (hg : g ∈ ultraA (𝒰 := 𝒰) S) :
    ratComp (ultraH (𝒰 := 𝒰) S) g (ultraA_dom S hg) =
      ratComp (ultraX (𝒰 := 𝒰) S g) (ultraH (𝒰 := 𝒰) S) (ultraH_dom S) := by
  obtain ⟨a, rfl⟩ := hg
  have hL : ratComp (ultraH (𝒰 := 𝒰) S) (ultraElem (𝒰 := 𝒰) S a) (ultraElem_dom S a) =
      liftRatMap 𝒰 (2 * D_h * D_g) (fun n => ratComp (S.h n) (S.ρ n (a n)) (S.hρ_dom n (a n)))
        (fun n => hasRatDegLe_ratComp (S.hh_deg n) (S.hρ_deg n (a n)) (S.hρ_dom n (a n))) :=
    (liftRatMap_ratComp 𝒰 D_h D_g S.h (fun n => S.ρ n (a n)) S.hh_deg (fun n => S.hρ_deg n (a n))
      (fun n => S.hρ_dom n (a n))).symm
  have hR : ratComp (ultraX (𝒰 := 𝒰) S (ultraElem (𝒰 := 𝒰) S a)) (ultraH (𝒰 := 𝒰) S) (ultraH_dom S) =
      liftRatMap 𝒰 (2 * D_g * D_h) (fun n => ratComp (S.ρ n (S.χ n (a n))) (S.h n) (S.hh_dom_proof n))
        (fun n => hasRatDegLe_ratComp (S.hρ_deg n (S.χ n (a n))) (S.hh_deg n) (S.hh_dom_proof n)) := by
    rw [ultraX_eq_ultraElem S a]
    exact (liftRatMap_ratComp 𝒰 D_g D_h (fun n => S.ρ n (S.χ n (a n))) S.h
      (fun n => S.hρ_deg n (S.χ n (a n))) S.hh_deg S.hh_dom_proof).symm
  rw [hL, hR]
  refine (liftRatMap_indep_deg 𝒰 (2 * D_h * D_g) (2 * D_g * D_h)
    (fun n => ratComp (S.h n) (S.ρ n (a n)) (S.hρ_dom n (a n)))
    (fun n => hasRatDegLe_ratComp (S.hh_deg n) (S.hρ_deg n (a n)) (S.hρ_dom n (a n)))
    (fun n => by rw [S.hequiv n (a n)]; exact hasRatDegLe_ratComp (S.hρ_deg n (S.χ n (a n))) (S.hh_deg n) (S.hh_dom_proof n))).trans ?_
  apply liftRatMap_eq_of_ae_eq 𝒰 (2 * D_g * D_h)
  exact Filter.Eventually.of_forall fun n => by
    have he := S.hequiv n (a n)
    exact ⟨congr_arg Prod.fst he, congr_arg Prod.snd he⟩

/-- Abelian finite-index subgroup `B_∞ ≤ A_∞` obtained as the ultraproduct of abelian finite-index
subgroups `B_n ≤ A_n` of uniformly bounded index `≤ J` (`[SerreCr]`). -/
theorem exists_abelian_finite_index {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ}
    {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (J : ℕ)
    (B : ∀ n, Set (A n))
    (hB_one : ∀ n, (1 : A n) ∈ B n)
    (_hB_mul : ∀ n a b, a ∈ B n → b ∈ B n → a * b ∈ B n)
    (hB_comm : ∀ n a b, a ∈ B n → b ∈ B n → a * b = b * a)
    (hB_cofin : ∀ n, ∃ c : Fin J → A n, ∀ a : A n, ∃ j : Fin J, ∃ b ∈ B n, a = b * c j) :
    ∃ (c_inf : Fin J → PlaneRatMap (UltraField 𝒰)) (hc_dom : ∀ j, jacobian (c_inf j) ≠ 0),
      (∀ j, c_inf j ∈ ultraA (𝒰 := 𝒰) S) ∧
      (∀ g ∈ ultraA (𝒰 := 𝒰) S, ∃ j : Fin J, ∃ (a_b : ∀ n, A n),
        (∀ m, a_b m ∈ B m) ∧
        g = ratComp (ultraElem (𝒰 := 𝒰) S a_b) (c_inf j) (hc_dom j)) ∧
      (∀ (a₁ a₂ : ∀ n, A n), (∀ m, a₁ m ∈ B m) → (∀ m, a₂ m ∈ B m) →
        ratComp (ultraElem (𝒰 := 𝒰) S a₁) (ultraElem (𝒰 := 𝒰) S a₂) (ultraElem_dom S a₂) =
        ratComp (ultraElem (𝒰 := 𝒰) S a₂) (ultraElem (𝒰 := 𝒰) S a₁) (ultraElem_dom S a₁)) := by
  choose c hc using hB_cofin
  let c_inf : Fin J → PlaneRatMap (UltraField 𝒰) := fun j => ultraElem (𝒰 := 𝒰) S (fun n => c n j)
  refine ⟨c_inf, fun j => ultraElem_dom S (fun n => c n j), fun j => ⟨fun n => c n j, rfl⟩, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, rfl⟩ := hg
    have hcov : (⋃ j : Fin J, {n : ℕ | ∃ b ∈ B n, a n = b * c n j}) = Set.univ := by
      ext n; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨j, b, hb, heq⟩ := hc n (a n)
      exact ⟨j, b, hb, heq⟩
    have huniv : (⋃ j : Fin J, {n : ℕ | ∃ b ∈ B n, a n = b * c n j}) ∈ (𝒰 : Filter ℕ) := by
      rw [hcov]; exact 𝒰.univ_mem
    have hex_fin : ∀ (S : Finset (Fin J)), (⋃ j ∈ S, {n : ℕ | ∃ b ∈ B n, a n = b * c n j}) ∈ (𝒰 : Filter ℕ) →
        ∃ j ∈ S, {n : ℕ | ∃ b ∈ B n, a n = b * c n j} ∈ (𝒰 : Filter ℕ) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro h; simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at h; exact False.elim (𝒰.empty_notMem h)
      | @insert j₀ S hj₀ ih =>
        intro h
        have hunion : ({n : ℕ | ∃ b ∈ B n, a n = b * c n j₀} ∪ ⋃ j ∈ S, {n : ℕ | ∃ b ∈ B n, a n = b * c n j}) ∈ (𝒰 : Filter ℕ) := by
          convert h using 1; ext n; simp
        rcases (Ultrafilter.union_mem_iff (f := 𝒰)).mp hunion with h1 | h2
        · exact ⟨j₀, Finset.mem_insert_self j₀ S, h1⟩
        · obtain ⟨j, hjS, hjmem⟩ := ih h2
          exact ⟨j, Finset.mem_insert_of_mem hjS, hjmem⟩
    obtain ⟨j, _, hj_mem⟩ := hex_fin Finset.univ (by simpa using huniv)
    have hchoose : ∀ n, ∃ b : A n, b ∈ B n ∧ (n ∈ {m : ℕ | ∃ b ∈ B m, a m = b * c m j} → a n = b * c n j) := by
      intro n
      by_cases hn : n ∈ {m : ℕ | ∃ b ∈ B m, a m = b * c m j}
      · obtain ⟨b, hb, heq⟩ := hn; exact ⟨b, hb, fun _ => heq⟩
      · exact ⟨1, hB_one n, fun h => absurd h hn⟩
    choose a_b ha_b_mem ha_b_eq using hchoose
    refine ⟨j, a_b, ha_b_mem, ?_⟩
    unfold c_inf
    exact ((ultraElem_mul (𝒰 := 𝒰) S a_b (fun n => c n j)).trans
      (ultraX_eq_of_ae S (𝒰.sets_of_superset hj_mem fun n hn => (ha_b_eq n hn).symm))).symm
  · intro a₁ a₂ ha₁ ha₂
    rw [ultraElem_mul S a₁ a₂, ultraElem_mul S a₂ a₁]
    apply liftRatMap_eq_of_ae_eq 𝒰 D_g
    exact Filter.Eventually.of_forall fun n => by
      have hm : S.ρ n (a₁ n * a₂ n) = S.ρ n (a₂ n * a₁ n) := by rw [hB_comm n (a₁ n) (a₂ n) (ha₁ n) (ha₂ n)]
      exact ⟨congr_arg Prod.fst hm, congr_arg Prod.snd hm⟩

end UltraGroup




/-! ### Part 4: Two-dimensional connected commutative linear algebraic groups
(`G_a²`, `G_a × G_m`, `G_m²`), translations, and surjective endomorphisms -/

section CommLinAlgGroup2

/-- The three isomorphism classes of two-dimensional connected commutative linear algebraic groups
over an algebraically closed field of characteristic zero (`[Borel]`): `G_a²`, `G_a × G_m`, `G_m²`. -/
inductive Group2Type
  | Ga2
  | GaGm
  | Gm2
  deriving DecidableEq

/-- Integer power `P ^ z` in `PlaneFunc k` for a polynomial `P : PlanePoly k`. -/
def intPowFunc {k : Type*} [Field k] (P : PlanePoly k) (z : ℤ) : PlaneFunc k :=
  toFunc P ^ z

lemma intPowFunc_zero {k : Type*} [Field k] (P : PlanePoly k) :
    intPowFunc P 0 = 1 := by
  unfold intPowFunc; exact zpow_zero _

lemma intPowFunc_one {k : Type*} [Field k] (P : PlanePoly k) :
    intPowFunc P 1 = toFunc P := by
  unfold intPowFunc; exact zpow_one _

lemma intPowFunc_ofNat {k : Type*} [Field k] (P : PlanePoly k) (n : ℕ) :
    intPowFunc P (n : ℤ) = toFunc (P ^ n) := by
  unfold intPowFunc; rw [zpow_natCast]; unfold toFunc; exact (map_pow _ P n).symm

lemma intPowFunc_neg_ofNat {k : Type*} [Field k] (P : PlanePoly k) (n : ℕ) :
    intPowFunc P (-(n : ℤ)) = (toFunc (P ^ n))⁻¹ := by
  unfold intPowFunc; rw [zpow_neg, zpow_natCast]; unfold toFunc; exact (congr_arg Inv.inv (map_pow _ P n)).symm

lemma intPowFunc_ne_zero {k : Type*} [Field k] {P : PlanePoly k} (hP : P ≠ 0) (z : ℤ) :
    intPowFunc P z ≠ 0 := by
  unfold intPowFunc; exact zpow_ne_zero z (toFunc_ne_zero_iff.mpr hP)

lemma intPowFunc_add {k : Type*} [Field k] {P : PlanePoly k} (hP : P ≠ 0) (a b : ℤ) :
    intPowFunc P (a + b) = intPowFunc P a * intPowFunc P b := by
  unfold intPowFunc; exact zpow_add₀ (toFunc_ne_zero_iff.mpr hP) a b

lemma intPowFunc_neg {k : Type*} [Field k] {P : PlanePoly k} (a : ℤ) :
    intPowFunc P (-a) = (intPowFunc P a)⁻¹ := by
  unfold intPowFunc; exact zpow_neg _ a

lemma intPowFunc_sub {k : Type*} [Field k] {P : PlanePoly k} (hP : P ≠ 0) (a b : ℤ) :
    intPowFunc P (a - b) = intPowFunc P a * (intPowFunc P b)⁻¹ := by
  rw [sub_eq_add_neg, intPowFunc_add hP, intPowFunc_neg]

lemma pderivFunc_intPowFunc_X {k : Type*} [Field k] (i j : Fin 2) (z : ℤ) :
    pderivFunc i (intPowFunc (MvPolynomial.X j) z) =
      if i = j then (z : PlaneFunc k) * intPowFunc (MvPolynomial.X j) (z - 1) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    induction z using Int.induction_on with
    | zero => simp [intPowFunc_zero, pderivFunc_one]
    | succ n ih =>
      have h1 : intPowFunc (k := k) (MvPolynomial.X i) ((n : ℤ) + 1) =
          intPowFunc (k := k) (MvPolynomial.X i) n * toFunc (MvPolynomial.X i) := by
        rw [← intPowFunc_one (MvPolynomial.X i), ← intPowFunc_add (k := k) (P := MvPolynomial.X i) (MvPolynomial.X_ne_zero i)]
      have h2 : intPowFunc (k := k) (MvPolynomial.X i) (n : ℤ) =
          intPowFunc (k := k) (MvPolynomial.X i) ((n : ℤ) - 1) * toFunc (MvPolynomial.X i) := by
        rw [← intPowFunc_one (MvPolynomial.X i), ← intPowFunc_add (k := k) (P := MvPolynomial.X i) (MvPolynomial.X_ne_zero i)]
        congr 1; omega
      have h3 : intPowFunc (k := k) (MvPolynomial.X i) ((n : ℤ) - 1) * toFunc (MvPolynomial.X i) =
          intPowFunc (k := k) (MvPolynomial.X i) ((n : ℤ) + 1 - 1) := by
        rw [← intPowFunc_one (MvPolynomial.X i), ← intPowFunc_add (k := k) (P := MvPolynomial.X i) (MvPolynomial.X_ne_zero i)]
        exact congr_arg (intPowFunc (k := k) (MvPolynomial.X i)) (by ring)
      rw [h1, pderivFunc_mul, pderivFunc_X]; simp only [↓reduceIte, mul_one, ih]
      rw [mul_assoc, h2, h3]; push_cast; ring
    | pred n ih =>
      have hXne : toFunc (MvPolynomial.X i : PlanePoly k) ≠ 0 :=
        toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero i)
      have h1 : intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) * toFunc (MvPolynomial.X i) =
          intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ)) := by
        rw [← intPowFunc_one (MvPolynomial.X i), ← intPowFunc_add (k := k) (P := MvPolynomial.X i) (MvPolynomial.X_ne_zero i)]
        exact congr_arg (intPowFunc (k := k) (MvPolynomial.X i)) (by ring)
      have hd := congr_arg (pderivFunc i) h1
      rw [pderivFunc_mul, pderivFunc_X] at hd; simp only [↓reduceIte, mul_one] at hd
      have hne1 : intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) ≠ 0 :=
        intPowFunc_ne_zero (MvPolynomial.X_ne_zero i) _
      have hne2 : intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1 - 1) ≠ 0 :=
        intPowFunc_ne_zero (MvPolynomial.X_ne_zero i) _
      have hsub : intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ)) =
          intPowFunc (MvPolynomial.X i) (-(n : ℤ) - 1) * toFunc (MvPolynomial.X i) := h1.symm
      have hih := ih
      rw [hsub] at hih
      have hmul : pderivFunc i (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1)) *
          (toFunc (MvPolynomial.X i) * toFunc (MvPolynomial.X i)) =
          ((-(n : ℤ) - 1 : ℤ) : PlaneFunc k) * intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) *
          toFunc (MvPolynomial.X i) := by
        have h5 : pderivFunc i (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1)) *
            (toFunc (MvPolynomial.X i) * toFunc (MvPolynomial.X i)) +
            intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) * toFunc (MvPolynomial.X i) =
            -(n : PlaneFunc k) * (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) * toFunc (MvPolynomial.X i)) := by
          have hL : pderivFunc i (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1)) *
              (toFunc (MvPolynomial.X i) * toFunc (MvPolynomial.X i)) +
              intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) * toFunc (MvPolynomial.X i) =
              pderivFunc i (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ))) * toFunc (MvPolynomial.X i) :=
            calc pderivFunc i (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1)) *
                    (toFunc (MvPolynomial.X i) * toFunc (MvPolynomial.X i)) +
                    intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) * toFunc (MvPolynomial.X i)
                = (pderivFunc i (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1)) * toFunc (MvPolynomial.X i) +
                    intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1)) * toFunc (MvPolynomial.X i) := by ring
              _ = pderivFunc i (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ))) * toFunc (MvPolynomial.X i) := by rw [hd]
          rw [hL, ih]
          field_simp [hXne]; push_cast; ring
        have hcast : ((-(n : ℤ) - 1 : ℤ) : PlaneFunc k) = -(n : PlaneFunc k) - 1 := by push_cast; ring
        rw [hcast]
        calc pderivFunc i (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1)) *
                (toFunc (MvPolynomial.X i) * toFunc (MvPolynomial.X i))
            = (pderivFunc i (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1)) *
                (toFunc (MvPolynomial.X i) * toFunc (MvPolynomial.X i)) +
                intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) * toFunc (MvPolynomial.X i)) -
                intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) * toFunc (MvPolynomial.X i) := by ring
          _ = -(n : PlaneFunc k) * (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) * toFunc (MvPolynomial.X i)) -
                intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) * toFunc (MvPolynomial.X i) := by rw [h5]
          _ = (-(n : PlaneFunc k) - 1) * intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) *
                toFunc (MvPolynomial.X i) := by ring
      have h1' : intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) =
          intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1 - 1) * toFunc (MvPolynomial.X i) := by
        have hadd := intPowFunc_add (k := k) (MvPolynomial.X_ne_zero i) (-(n : ℤ) - 1 - 1) 1
        rw [intPowFunc_one, show -(n : ℤ) - 1 - 1 + 1 = -(n : ℤ) - 1 by ring] at hadd
        exact hadd
      apply mul_right_cancel₀ hXne
      calc pderivFunc i (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1)) * toFunc (MvPolynomial.X i)
          = pderivFunc i (intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1)) *
              (toFunc (MvPolynomial.X i) * toFunc (MvPolynomial.X i)) * (toFunc (MvPolynomial.X i))⁻¹ := by
            field_simp [hXne]
        _ = ((-(n : ℤ) - 1 : ℤ) : PlaneFunc k) * intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1) := by
            rw [hmul]; field_simp [hXne]
        _ = ((-(n : ℤ) - 1 : ℤ) : PlaneFunc k) * intPowFunc (k := k) (MvPolynomial.X i) (-(n : ℤ) - 1 - 1) *
              toFunc (MvPolynomial.X i) := by rw [h1']; ring
  · simp only [hij, ↓reduceIte]
    have hbase : ∀ n : ℕ, pderivFunc i (intPowFunc (k := k) (MvPolynomial.X j) (n : ℤ)) = 0 := by
      intro n
      have hdp : ∀ m : ℕ, (MvPolynomial.pderiv i) ((MvPolynomial.X j : PlanePoly k) ^ m) = 0 := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, Derivation.leibniz, smul_eq_mul, ih, smul_zero, add_zero, MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
      rw [intPowFunc_ofNat, pderivFunc_toFunc, hdp n, toFunc_zero]
    induction z using Int.induction_on with
    | zero => simp [intPowFunc_zero, pderivFunc_one]
    | succ n ih => simpa [intPowFunc_ofNat] using hbase (n + 1)
    | pred n ih =>
      have hXne : toFunc (MvPolynomial.X j : PlanePoly k) ≠ 0 :=
        toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero j)
      have h1 : intPowFunc (k := k) (MvPolynomial.X j) (-(n : ℤ) - 1) * toFunc (MvPolynomial.X j) =
          intPowFunc (k := k) (MvPolynomial.X j) (-(n : ℤ)) := by
        rw [← intPowFunc_one (MvPolynomial.X j), ← intPowFunc_add (k := k) (P := MvPolynomial.X j) (MvPolynomial.X_ne_zero j)]; congr 1; omega
      have hd := congr_arg (pderivFunc i) h1
      rw [pderivFunc_mul, pderivFunc_X] at hd; simp only [hij, ↓reduceIte, mul_zero, add_zero, ih] at hd
      exact (mul_eq_zero.mp hd).resolve_right hXne

/-- Group translation `τ : T ⇢ T` on `G_a²`, `G_a × G_m`, or `G_m²`. -/
def IsGroupTranslate {k : Type*} [Field k] : Group2Type → PlaneRatMap k → Prop
  | .Ga2, τ => ∃ c₀ c₁ : k, τ = (toFunc (MvPolynomial.X 0 + MvPolynomial.C c₀),
                                toFunc (MvPolynomial.X 1 + MvPolynomial.C c₁))
  | .GaGm, τ => ∃ c₀ c₁ : k, c₁ ≠ 0 ∧
      τ = (toFunc (MvPolynomial.X 0 + MvPolynomial.C c₀),
           toFunc (MvPolynomial.C c₁ * MvPolynomial.X 1))
  | .Gm2, τ => ∃ c₀ c₁ : k, c₀ ≠ 0 ∧ c₁ ≠ 0 ∧
      τ = (toFunc (MvPolynomial.C c₀ * MvPolynomial.X 0),
           toFunc (MvPolynomial.C c₁ * MvPolynomial.X 1))

lemma pderivFunc_X_add_C {k : Type*} [Field k] (i j : Fin 2) (c : k) :
    pderivFunc i (toFunc (MvPolynomial.X j + MvPolynomial.C c)) = if i = j then 1 else 0 := by
  rw [pderivFunc_toFunc, map_add, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, add_zero,
      Pi.single_apply, eq_comm]
  by_cases h : i = j
  · subst h; simp [toFunc_one]
  · simp [h, Ne.symm h, toFunc_zero]

lemma pderivFunc_C_mul_X {k : Type*} [Field k] (i j : Fin 2) (c : k) :
    pderivFunc i (toFunc (MvPolynomial.C c * MvPolynomial.X j)) =
      if i = j then toFunc (MvPolynomial.C c) else 0 := by
  rw [pderivFunc_toFunc, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
      MvPolynomial.pderiv_X, Pi.single_apply, toFunc_mul]
  by_cases h : i = j
  · subst h; simp [toFunc_one]
  · simp [h, Ne.symm h, toFunc_zero]

lemma isGroupTranslate_dom {k : Type*} [Field k] {ty : Group2Type} {τ : PlaneRatMap k}
    (hτ : IsGroupTranslate ty τ) : jacobian τ ≠ 0 := by
  cases ty with
  | Ga2 =>
    obtain ⟨c₀, c₁, rfl⟩ := hτ
    unfold jacobian
    rw [pderivFunc_X_add_C, pderivFunc_X_add_C, pderivFunc_X_add_C, pderivFunc_X_add_C]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      mul_one, mul_zero, sub_zero]
    exact one_ne_zero
  | GaGm =>
    obtain ⟨c₀, c₁, hc₁, rfl⟩ := hτ
    unfold jacobian
    rw [pderivFunc_X_add_C, pderivFunc_X_add_C, pderivFunc_C_mul_X, pderivFunc_C_mul_X]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      one_mul, mul_zero, sub_zero]
    exact toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hc₁)
  | Gm2 =>
    obtain ⟨c₀, c₁, hc₀, hc₁, rfl⟩ := hτ
    unfold jacobian
    rw [pderivFunc_C_mul_X, pderivFunc_C_mul_X, pderivFunc_C_mul_X, pderivFunc_C_mul_X]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      mul_zero, sub_zero]
    exact mul_ne_zero (toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hc₀))
      (toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hc₁))

lemma isGroupTranslate_hasRatDegLe {k : Type*} [Field k] {ty : Group2Type} {τ : PlaneRatMap k}
    (hτ : IsGroupTranslate ty τ) : HasRatDegLe k 1 τ := by
  have h1 : (1 : PlanePoly k) ≠ 0 := one_ne_zero
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : PlanePoly k).totalDegree ≤ 1 := fun i => by
    rw [MvPolynomial.totalDegree_X]
  have hXC : ∀ (i : Fin 2) (c : k), (MvPolynomial.X i + MvPolynomial.C c : PlanePoly k).totalDegree ≤ 1 :=
    fun i c => (MvPolynomial.totalDegree_add _ _).trans (max_le (hX i) (by simp))
  have hCX : ∀ (i : Fin 2) (c : k), (MvPolynomial.C c * MvPolynomial.X i : PlanePoly k).totalDegree ≤ 1 :=
    fun i c => (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX i)
  cases ty with
  | Ga2 =>
    obtain ⟨c₀, c₁, rfl⟩ := hτ
    exact ⟨_, _, _, _, one_ne_zero, one_ne_zero, hXC 0 c₀, by simp, hXC 1 c₁, by simp,
      (ofFrac_div_one _).symm, (ofFrac_div_one _).symm⟩
  | GaGm =>
    obtain ⟨c₀, c₁, _, rfl⟩ := hτ
    exact ⟨_, _, _, _, one_ne_zero, one_ne_zero, hXC 0 c₀, by simp, hCX 1 c₁, by simp,
      (ofFrac_div_one _).symm, (ofFrac_div_one _).symm⟩
  | Gm2 =>
    obtain ⟨c₀, c₁, _, _, rfl⟩ := hτ
    exact ⟨_, _, _, _, one_ne_zero, one_ne_zero, hCX 0 c₀, by simp, hCX 1 c₁, by simp,
      (ofFrac_div_one _).symm, (ofFrac_div_one _).symm⟩

lemma isGroupTranslate_id {k : Type*} [Field k] (ty : Group2Type) :
    IsGroupTranslate ty (planeId k) := by
  cases ty with
  | Ga2 => exact ⟨0, 0, by unfold planeId; simp⟩
  | GaGm => exact ⟨0, 1, one_ne_zero, by unfold planeId; simp⟩
  | Gm2 => exact ⟨1, 1, one_ne_zero, one_ne_zero, by unfold planeId; simp⟩

/-- Pullback along a pure polynomial pair `(toFunc P₀, toFunc P₁)` agrees with `MvPolynomial.aeval`. -/
lemma aevalRat_poly_pair {k : Type*} [Field k] (P₀ P₁ Q : PlanePoly k) :
    aevalRat (toFunc P₀, toFunc P₁) Q =
      toFunc (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then P₀ else P₁) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [toFunc_C]
  | add p q ihp ihq =>
    rw [map_add, map_add, ihp, ihq, toFunc_add]
  | mul_X p i ih =>
    rw [map_mul, map_mul, ih, toFunc_mul]
    congr 1
    fin_cases i
    · simp [aevalRat_X0]
    · simp [aevalRat_X1]

lemma ratPullback_poly_pair {k : Type*} [Field k] [CharZero k] (P₀ P₁ : PlanePoly k)
    (hd : jacobian (toFunc P₀, toFunc P₁) ≠ 0) (Q : PlanePoly k) :
    ratPullback (toFunc P₀, toFunc P₁) hd (toFunc Q) =
      toFunc (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then P₀ else P₁) Q) := by
  rw [ratPullback_toFunc]
  exact aevalRat_poly_pair P₀ P₁ Q

/-- Composition of two group translations on `G_a²`, `G_a × G_m`, or `G_m²`. -/
@[simp] lemma aeval_C_plane {k : Type*} [Field k] (f : Fin 2 → PlanePoly k) (c : k) :
    MvPolynomial.aeval f (MvPolynomial.C c : PlanePoly k) = MvPolynomial.C c := by
  rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

@[simp] lemma aeval_X_plane {k : Type*} [Field k] (f : Fin 2 → PlanePoly k) (i : Fin 2) :
    MvPolynomial.aeval f (MvPolynomial.X i : PlanePoly k) = f i :=
  MvPolynomial.aeval_X f i

lemma isGroupTranslate_mul {k : Type*} [Field k] [CharZero k] {ty : Group2Type} {τ₁ τ₂ : PlaneRatMap k}
    (h₁ : IsGroupTranslate ty τ₁) (h₂ : IsGroupTranslate ty τ₂) :
    ∃ τ₃ : PlaneRatMap k, IsGroupTranslate ty τ₃ ∧
      ratComp τ₁ τ₂ (isGroupTranslate_dom h₂) = τ₃ := by
  cases ty with
  | Ga2 =>
    obtain ⟨a₀, a₁, rfl⟩ := h₁
    obtain ⟨b₀, b₁, rfl⟩ := h₂
    refine ⟨_, ⟨a₀ + b₀, a₁ + b₁, rfl⟩, ?_⟩
    unfold ratComp; apply Prod.ext <;> dsimp only
    · rw [ratPullback_poly_pair, map_add, aeval_X_plane, aeval_C_plane]
      simp only [↓reduceIte, map_add]; rw [add_assoc, add_comm (MvPolynomial.C b₀)]
    · rw [ratPullback_poly_pair, map_add, aeval_X_plane, aeval_C_plane]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, map_add]; rw [add_assoc, add_comm (MvPolynomial.C b₁)]
  | GaGm =>
    obtain ⟨a₀, a₁, _, rfl⟩ := h₁
    obtain ⟨b₀, b₁, _, rfl⟩ := h₂
    refine ⟨_, ⟨a₀ + b₀, a₁ * b₁, mul_ne_zero ‹_› ‹_›, rfl⟩, ?_⟩
    unfold ratComp; apply Prod.ext <;> dsimp only
    · rw [ratPullback_poly_pair, map_add, aeval_X_plane, aeval_C_plane]
      simp only [↓reduceIte, map_add]; rw [add_assoc, add_comm (MvPolynomial.C b₀)]
    · rw [ratPullback_poly_pair, map_mul, aeval_C_plane, aeval_X_plane]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; rw [← mul_assoc, ← map_mul]
  | Gm2 =>
    obtain ⟨a₀, a₁, _, _, rfl⟩ := h₁
    obtain ⟨b₀, b₁, _, _, rfl⟩ := h₂
    refine ⟨_, ⟨a₀ * b₀, a₁ * b₁, mul_ne_zero ‹_› ‹_›, mul_ne_zero ‹_› ‹_›, rfl⟩, ?_⟩
    unfold ratComp; apply Prod.ext <;> dsimp only
    · rw [ratPullback_poly_pair, map_mul, aeval_C_plane, aeval_X_plane]
      simp only [↓reduceIte]; rw [← mul_assoc, ← map_mul]
    · rw [ratPullback_poly_pair, map_mul, aeval_C_plane, aeval_X_plane]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; rw [← mul_assoc, ← map_mul]

lemma isGroupTranslate_inv {k : Type*} [Field k] [CharZero k] {ty : Group2Type} {τ : PlaneRatMap k}
    (hτ : IsGroupTranslate ty τ) :
    ∃ (τ_inv : PlaneRatMap k) (hτ_inv : IsGroupTranslate ty τ_inv),
      ratComp τ τ_inv (isGroupTranslate_dom hτ_inv) = planeId k ∧
      ratComp τ_inv τ (isGroupTranslate_dom hτ) = planeId k := by
  cases ty with
  | Ga2 =>
    obtain ⟨c₀, c₁, rfl⟩ := hτ
    have hinv : IsGroupTranslate .Ga2 (toFunc (MvPolynomial.X 0 + MvPolynomial.C (-c₀)),
        toFunc (MvPolynomial.X 1 + MvPolynomial.C (-c₁))) := ⟨-c₀, -c₁, rfl⟩
    refine ⟨_, hinv, ?_, ?_⟩
    · unfold ratComp planeId; apply Prod.ext <;> dsimp only
      · rw [ratPullback_poly_pair, map_add, aeval_X_plane, aeval_C_plane]
        simp only [↓reduceIte]; rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
      · rw [ratPullback_poly_pair, map_add, aeval_X_plane, aeval_C_plane]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
    · unfold ratComp planeId; apply Prod.ext <;> dsimp only
      · rw [ratPullback_poly_pair, map_add, aeval_X_plane, aeval_C_plane]
        simp only [↓reduceIte]; rw [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
      · rw [ratPullback_poly_pair, map_add, aeval_X_plane, aeval_C_plane]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rw [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
  | GaGm =>
    obtain ⟨c₀, c₁, hc₁, rfl⟩ := hτ
    have hinv : IsGroupTranslate .GaGm (toFunc (MvPolynomial.X 0 + MvPolynomial.C (-c₀)),
        toFunc (MvPolynomial.C c₁⁻¹ * MvPolynomial.X 1)) := ⟨-c₀, c₁⁻¹, inv_ne_zero hc₁, rfl⟩
    refine ⟨_, hinv, ?_, ?_⟩
    · unfold ratComp planeId; apply Prod.ext <;> dsimp only
      · rw [ratPullback_poly_pair, map_add, aeval_X_plane, aeval_C_plane]
        simp only [↓reduceIte]; rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
      · rw [ratPullback_poly_pair, map_mul, aeval_C_plane, aeval_X_plane]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₁, map_one, one_mul]
    · unfold ratComp planeId; apply Prod.ext <;> dsimp only
      · rw [ratPullback_poly_pair, map_add, aeval_X_plane, aeval_C_plane]
        simp only [↓reduceIte]; rw [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
      · rw [ratPullback_poly_pair, map_mul, aeval_C_plane, aeval_X_plane]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₁, map_one, one_mul]
  | Gm2 =>
    obtain ⟨c₀, c₁, hc₀, hc₁, rfl⟩ := hτ
    have hinv : IsGroupTranslate .Gm2 (toFunc (MvPolynomial.C c₀⁻¹ * MvPolynomial.X 0),
        toFunc (MvPolynomial.C c₁⁻¹ * MvPolynomial.X 1)) := ⟨c₀⁻¹, c₁⁻¹, inv_ne_zero hc₀, inv_ne_zero hc₁, rfl⟩
    refine ⟨_, hinv, ?_, ?_⟩
    · unfold ratComp planeId; apply Prod.ext <;> dsimp only
      · rw [ratPullback_poly_pair, map_mul, aeval_C_plane, aeval_X_plane]
        simp only [↓reduceIte]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul]
      · rw [ratPullback_poly_pair, map_mul, aeval_C_plane, aeval_X_plane]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₁, map_one, one_mul]
    · unfold ratComp planeId; apply Prod.ext <;> dsimp only
      · rw [ratPullback_poly_pair, map_mul, aeval_C_plane, aeval_X_plane]
        simp only [↓reduceIte]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]
      · rw [ratPullback_poly_pair, map_mul, aeval_C_plane, aeval_X_plane]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₁, map_one, one_mul]

/-- Surjective algebraic group endomorphism of a 2D connected commutative linear algebraic group
(`G_a²`, `G_a × G_m`, or `G_m²`). -/
inductive Group2Endo (k : Type*) [Field k] : Type _
  | ga2 (a b c d : k) (hdet : a * d - b * c ≠ 0)
  | gagm (a c₁ : k) (m : ℤ) (ha : a ≠ 0) (hc₁ : c₁ ≠ 0) (hm : m ≠ 0)
  | gm2 (c₀ c₁ : k) (m n p q : ℤ) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hdet : m * q - n * p ≠ 0)

def Group2Endo.ty {k : Type*} [Field k] : Group2Endo k → Group2Type
  | .ga2 .. => .Ga2
  | .gagm .. => .GaGm
  | .gm2 .. => .Gm2

def Group2Endo.toRatMap {k : Type*} [Field k] : Group2Endo k → PlaneRatMap k
  | .ga2 a b c d _ =>
      (toFunc (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1),
       toFunc (MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1))
  | .gagm a c₁ m _ _ _ =>
      (toFunc (MvPolynomial.C a * MvPolynomial.X 0),
       toFunc (MvPolynomial.C c₁) * intPowFunc (MvPolynomial.X 1) m)
  | .gm2 c₀ c₁ m n p q _ _ _ =>
      (toFunc (MvPolynomial.C c₀) * intPowFunc (MvPolynomial.X 0) m * intPowFunc (MvPolynomial.X 1) n,
       toFunc (MvPolynomial.C c₁) * intPowFunc (MvPolynomial.X 0) p * intPowFunc (MvPolynomial.X 1) q)

lemma pderivFunc_lin2 {k : Type*} [Field k] (i : Fin 2) (u v : k) :
    pderivFunc i (toFunc (MvPolynomial.C u * MvPolynomial.X 0 + MvPolynomial.C v * MvPolynomial.X 1)) =
      if i = 0 then toFunc (MvPolynomial.C u) else toFunc (MvPolynomial.C v) := by
  rw [pderivFunc_toFunc, map_add, Derivation.leibniz, Derivation.leibniz,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, smul_zero, smul_zero, add_zero, add_zero,
      smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
      Pi.single_apply, Pi.single_apply, toFunc_add, toFunc_mul, toFunc_mul]
  by_cases hi : i = 0
  · subst hi; simp [toFunc_one, toFunc_zero]
  · have hi1 : i = 1 := fin2_cases (fun r => r ≠ 0 → r = 1) (by decide) (by decide) i hi
    subst hi1; simp [toFunc_one, toFunc_zero]

/-- Every surjective endomorphism of `G_a²`, `G_a × G_m`, or `G_m²` in characteristic zero is étale
(has nonzero Jacobian determinant). -/
theorem Group2Endo.jacobian_ne_zero {k : Type*} [Field k] [CharZero k] (E : Group2Endo k) :
    jacobian E.toRatMap ≠ 0 := by
  cases E with
  | ga2 a b c d hdet =>
    unfold Group2Endo.toRatMap jacobian
    rw [pderivFunc_lin2, pderivFunc_lin2, pderivFunc_lin2, pderivFunc_lin2]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    have hval : toFunc (MvPolynomial.C a) * toFunc (MvPolynomial.C d) -
        toFunc (MvPolynomial.C b) * toFunc (MvPolynomial.C c) =
        toFunc (MvPolynomial.C (a * d - b * c)) := by
      rw [← toFunc_mul, ← toFunc_mul, ← toFunc_sub, ← map_mul, ← map_mul, ← map_sub]
    rw [hval]
    exact toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hdet)
  | gagm a c₁ m ha hc₁ hm =>
    unfold Group2Endo.toRatMap jacobian
    simp only [pderivFunc_C_mul_X, pderivFunc_mul, pderivFunc_const, pderivFunc_intPowFunc_X]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      zero_mul, mul_zero, sub_zero, zero_add]
    have hne : (m : PlaneFunc k) ≠ 0 := by exact_mod_cast hm
    exact mul_ne_zero
      (toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr ha))
      (mul_ne_zero
        (toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hc₁))
        (mul_ne_zero hne (intPowFunc_ne_zero (MvPolynomial.X_ne_zero 1) (m - 1))))
  | gm2 c₀ c₁ m n p q hc₀ hc₁ hdet =>
    unfold Group2Endo.toRatMap jacobian
    simp only [pderivFunc_mul, pderivFunc_const, pderivFunc_intPowFunc_X,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
    have hX0m : intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) (m - 1) * toFunc (MvPolynomial.X (0 : Fin 2)) =
        intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) m := by
      have hm : intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) ((m - 1) + 1) =
          intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) (m - 1) * intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) 1 :=
        intPowFunc_add (MvPolynomial.X_ne_zero 0) (m - 1) 1
      rw [intPowFunc_one, sub_add_cancel] at hm
      exact hm.symm
    have hX0p : intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) (p - 1) * toFunc (MvPolynomial.X (0 : Fin 2)) =
        intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) p := by
      have hp : intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) ((p - 1) + 1) =
          intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) (p - 1) * intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) 1 :=
        intPowFunc_add (MvPolynomial.X_ne_zero 0) (p - 1) 1
      rw [intPowFunc_one, sub_add_cancel] at hp
      exact hp.symm
    have hX1n : intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) (n - 1) * toFunc (MvPolynomial.X (1 : Fin 2)) =
        intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) n := by
      have hn : intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) ((n - 1) + 1) =
          intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) (n - 1) * intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) 1 :=
        intPowFunc_add (MvPolynomial.X_ne_zero 1) (n - 1) 1
      rw [intPowFunc_one, sub_add_cancel] at hn
      exact hn.symm
    have hX1q : intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) (q - 1) * toFunc (MvPolynomial.X (1 : Fin 2)) =
        intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) q := by
      have hq : intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) ((q - 1) + 1) =
          intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) (q - 1) * intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) 1 :=
        intPowFunc_add (MvPolynomial.X_ne_zero 1) (q - 1) 1
      rw [intPowFunc_one, sub_add_cancel] at hq
      exact hq.symm
    have hX0m1 : intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) (m - 1) ≠ 0 := intPowFunc_ne_zero (MvPolynomial.X_ne_zero 0) _
    have hX0p1 : intPowFunc (k := k) (MvPolynomial.X (0 : Fin 2)) (p - 1) ≠ 0 := intPowFunc_ne_zero (MvPolynomial.X_ne_zero 0) _
    have h1ne : intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) n ≠ 0 := intPowFunc_ne_zero (MvPolynomial.X_ne_zero 1) _
    have hX1q1 : intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) (q - 1) ≠ 0 := intPowFunc_ne_zero (MvPolynomial.X_ne_zero 1) _
    have hc₀ne : toFunc (MvPolynomial.C c₀) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hc₀)
    have hc₁ne : toFunc (MvPolynomial.C c₁) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hc₁)
    have hcast : ((m * q - n * p : ℤ) : PlaneFunc k) ≠ 0 := by exact_mod_cast hdet
    have hne_prod : toFunc (MvPolynomial.C c₀) * toFunc (MvPolynomial.C c₁) *
        ((m * q - n * p : ℤ) : PlaneFunc k) *
        (intPowFunc (MvPolynomial.X 0) (m - 1) * intPowFunc (MvPolynomial.X 0) (p - 1) *
         intPowFunc (MvPolynomial.X 1) n * intPowFunc (MvPolynomial.X 1) (q - 1)) *
        toFunc (MvPolynomial.X 0) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₀ne hc₁ne) hcast)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hX0m1 hX0p1) h1ne) hX1q1))
        (toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero 0))
    have hcast_sub : ((m : PlaneFunc k) * (q : PlaneFunc k) - (n : PlaneFunc k) * (p : PlaneFunc k)) =
        ((m * q - n * p : ℤ) : PlaneFunc k) := by push_cast; ring
    rw [← hX0m, ← hX0p, ← hX1n, ← hX1q]
    have hEq : toFunc (MvPolynomial.C c₀) * ((m : ℤ) : PlaneFunc k) * intPowFunc (MvPolynomial.X 0) (m - 1) *
            (intPowFunc (MvPolynomial.X 1) (n - 1) * toFunc (MvPolynomial.X 1)) *
            toFunc (MvPolynomial.C c₁) *
            (intPowFunc (MvPolynomial.X 0) (p - 1) * toFunc (MvPolynomial.X 0)) *
            ((q : ℤ) : PlaneFunc k) * intPowFunc (MvPolynomial.X 1) (q - 1) -
          toFunc (MvPolynomial.C c₀) *
            (intPowFunc (MvPolynomial.X 0) (m - 1) * toFunc (MvPolynomial.X 0)) *
            toFunc (MvPolynomial.C c₁) * intPowFunc (MvPolynomial.X 0) (p - 1) *
            intPowFunc (MvPolynomial.X 1) (q - 1) * ((n : ℤ) : PlaneFunc k) *
            intPowFunc (MvPolynomial.X 1) (n - 1) * ((p : ℤ) : PlaneFunc k) *
            toFunc (MvPolynomial.X 1) =
        toFunc (MvPolynomial.C c₀) * toFunc (MvPolynomial.C c₁) *
          ((m * q - n * p : ℤ) : PlaneFunc k) *
          (intPowFunc (MvPolynomial.X 0) (m - 1) * intPowFunc (MvPolynomial.X 0) (p - 1) *
           intPowFunc (MvPolynomial.X 1) n *
           intPowFunc (MvPolynomial.X 1) (q - 1)) *
          toFunc (MvPolynomial.X 0) := by
      have hcast' : ((m * q - n * p : ℤ) : PlaneFunc k) =
          ((m : ℤ) : PlaneFunc k) * ((q : ℤ) : PlaneFunc k) -
          ((n : ℤ) : PlaneFunc k) * ((p : ℤ) : PlaneFunc k) := by push_cast; ring
      rw [hcast', ← hX1n]; ring
    by_contra h
    exact hne_prod (hEq.symm.trans (by rw [← h]; ring))

/-- A rational self-map `ψ : A² ⇢ A²` is a surjective endomorphism of a commutative linear
algebraic group `T ∈ {G_a², G_a × G_m, G_m²}` if there is a birational map `Φ : A² ⇢ T`
(`Ψ = Φ⁻¹`) conjugating `ψ` to a surjective group endomorphism `E : T → T`. -/
def IsSurjEndo {k : Type*} [Field k] [CharZero k] (ψ : PlaneRatMap k) : Prop :=
  ∃ (E : Group2Endo k) (Φ Ψ : PlaneRatMap k)
    (hΦ : jacobian Φ ≠ 0) (_hΨ : jacobian Ψ ≠ 0) (hψ : jacobian ψ ≠ 0),
    IsBirationalInv Φ Ψ ∧
    ratComp Φ ψ hψ = ratComp E.toRatMap Φ hΦ

/-- A rational self-map `h : A² ⇢ A²` is a group-translate endomorphism of `T` if `h = Φ⁻¹ ∘ τ ∘ E ∘ Φ`
for a surjective endomorphism `E : T → T` and a translation `τ ∈ T`. -/
def IsGroupTranslateEndo {k : Type*} [Field k] [CharZero k] (h : PlaneRatMap k) : Prop :=
  ∃ (E : Group2Endo k) (τ Φ Ψ : PlaneRatMap k)
    (_hτ : IsGroupTranslate (k := k) E.ty τ) (hΦ : jacobian Φ ≠ 0) (_hΨ : jacobian Ψ ≠ 0)
    (hh : jacobian h ≠ 0),
    IsBirationalInv Φ Ψ ∧
    ratComp Φ h hh = ratComp (ratComp τ E.toRatMap E.jacobian_ne_zero) Φ hΦ

lemma isSurjEndo_etale {k : Type*} [Field k] [CharZero k] {ψ : PlaneRatMap k}
    (h : IsSurjEndo ψ) : jacobian ψ ≠ 0 := by
  obtain ⟨_, _, _, _, _, hψ, _⟩ := h
  exact hψ

lemma isGroupTranslateEndo_dom {k : Type*} [Field k] [CharZero k] {h : PlaneRatMap k}
    (hg : IsGroupTranslateEndo h) : jacobian h ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, hh, _⟩ := hg
  exact hh

lemma isBirationalInv_comp {k : Type*} [Field k] [CharZero k] {Φ Ψ φ α : PlaneRatMap k}
    (hΦ : jacobian Φ ≠ 0) (hΨ : jacobian Ψ ≠ 0) (hΦΨ : IsBirationalInv Φ Ψ)
    (hφ : jacobian φ ≠ 0) (hα : jacobian α ≠ 0) (hφα : IsBirationalInv φ α) :
    IsBirationalInv (ratComp Φ φ hφ) (ratComp α Ψ hΨ) := by
  obtain ⟨_, _, hΨΦ, hΦΨ'⟩ := hΦΨ
  obtain ⟨_, _, hαφ, hφα'⟩ := hφα
  have hΦ' : jacobian (ratComp Φ φ hφ) ≠ 0 := jacobian_ratComp_ne_zero hφ hΦ
  have hΨ' : jacobian (ratComp α Ψ hΨ) ≠ 0 := jacobian_ratComp_ne_zero hΨ hα
  refine ⟨hΦ', hΨ', ?_, ?_⟩
  · calc ratComp (ratComp α Ψ hΨ) (ratComp Φ φ hφ) hΦ'
        = ratComp α (ratComp Ψ (ratComp Φ φ hφ) hΦ') (jacobian_ratComp_ne_zero hΦ' hΨ) :=
          ratComp_assoc α Ψ (ratComp Φ φ hφ) hΨ hΦ'
      _ = ratComp α (ratComp (ratComp Ψ Φ hΦ) φ hφ) (jacobian_ratComp_ne_zero hφ (jacobian_ratComp_ne_zero hΦ hΨ)) :=
          ratComp_congr_right (jacobian_ratComp_ne_zero hΦ' hΨ)
            (jacobian_ratComp_ne_zero hφ (jacobian_ratComp_ne_zero hΦ hΨ))
            (ratComp_assoc Ψ Φ φ hΦ hφ).symm
      _ = ratComp α (ratComp (planeId k) φ hφ) (jacobian_ratComp_ne_zero hφ (jacobian_planeId_ne_zero k)) :=
          ratComp_congr_right (jacobian_ratComp_ne_zero hφ (jacobian_ratComp_ne_zero hΦ hΨ))
            (jacobian_ratComp_ne_zero hφ (jacobian_planeId_ne_zero k)) (by rw [hΨΦ])
      _ = ratComp α φ hφ :=
          ratComp_congr_right (jacobian_ratComp_ne_zero hφ (jacobian_planeId_ne_zero k)) hφ
            (ratComp_planeId_right φ hφ)
      _ = planeId k := hαφ
  · calc ratComp (ratComp Φ φ hφ) (ratComp α Ψ hΨ) hΨ'
        = ratComp Φ (ratComp φ (ratComp α Ψ hΨ) hΨ') (jacobian_ratComp_ne_zero hΨ' hφ) :=
          ratComp_assoc Φ φ (ratComp α Ψ hΨ) hφ hΨ'
      _ = ratComp Φ (ratComp (ratComp φ α hα) Ψ hΨ) (jacobian_ratComp_ne_zero hΨ (jacobian_ratComp_ne_zero hα hφ)) :=
          ratComp_congr_right (jacobian_ratComp_ne_zero hΨ' hφ)
            (jacobian_ratComp_ne_zero hΨ (jacobian_ratComp_ne_zero hα hφ))
            (ratComp_assoc φ α Ψ hα hΨ).symm
      _ = ratComp Φ (ratComp (planeId k) Ψ hΨ) (jacobian_ratComp_ne_zero hΨ (jacobian_planeId_ne_zero k)) :=
          ratComp_congr_right (jacobian_ratComp_ne_zero hΨ (jacobian_ratComp_ne_zero hα hφ))
            (jacobian_ratComp_ne_zero hΨ (jacobian_planeId_ne_zero k)) (by rw [hφα'])
      _ = ratComp Φ Ψ hΨ :=
          ratComp_congr_right (jacobian_ratComp_ne_zero hΨ (jacobian_planeId_ne_zero k)) hΨ
            (ratComp_planeId_right Ψ hΨ)
      _ = planeId k := hΦΨ'

/-- Birational conjugacy preserves `IsSurjEndo`. -/
theorem isSurjEndo_of_birat_conj {k : Type*} [Field k] [CharZero k] {ψ₁ ψ₂ φ α : PlaneRatMap k}
    (hφ : jacobian φ ≠ 0) (hα : jacobian α ≠ 0) (hinv : IsBirationalInv φ α)
    (hψ₂ : jacobian ψ₂ ≠ 0) (hconj : ψ₁ = ratComp (ratComp α ψ₂ hψ₂) φ hφ)
    (hsurj : IsSurjEndo ψ₂) : IsSurjEndo ψ₁ := by
  obtain ⟨E, Φ, Ψ, hΦ, hΨ, _, hΦΨ, hEconj⟩ := hsurj
  have hψ₁ : jacobian ψ₁ ≠ 0 := by
    rw [hconj]; exact jacobian_ratComp_ne_zero hφ (jacobian_ratComp_ne_zero hψ₂ hα)
  have hΦ' : jacobian (ratComp Φ φ hφ) ≠ 0 := jacobian_ratComp_ne_zero hφ hΦ
  have hΨ' : jacobian (ratComp α Ψ hΨ) ≠ 0 := jacobian_ratComp_ne_zero hΨ hα
  refine ⟨E, ratComp Φ φ hφ, ratComp α Ψ hΨ, hΦ', hΨ', hψ₁,
    isBirationalInv_comp hΦ hΨ hΦΨ hφ hα hinv, ?_⟩
  have hφα_dom : jacobian (ratComp φ α hα) ≠ 0 := jacobian_ratComp_ne_zero hα hφ
  have hαψ₂_dom : jacobian (ratComp α (ratComp ψ₂ φ hφ) (jacobian_ratComp_ne_zero hφ hψ₂)) ≠ 0 :=
    jacobian_ratComp_ne_zero (jacobian_ratComp_ne_zero hφ hψ₂) hα
  have hψ₂φ_dom : jacobian (ratComp ψ₂ φ hφ) ≠ 0 := jacobian_ratComp_ne_zero hφ hψ₂
  obtain ⟨_, _, _, hφα⟩ := hinv
  have h1 : ratComp E.toRatMap (ratComp Φ φ hφ) hΦ' =
        ratComp (ratComp E.toRatMap Φ hΦ) φ hφ :=
      (ratComp_assoc E.toRatMap Φ φ hΦ hφ).symm
  have h2 : ratComp (ratComp E.toRatMap Φ hΦ) φ hφ =
        ratComp (ratComp Φ ψ₂ hψ₂) φ hφ :=
      ratComp_congr_left hφ hEconj.symm
  have h3 : ratComp (ratComp Φ ψ₂ hψ₂) φ hφ =
        ratComp Φ (ratComp ψ₂ φ hφ) hψ₂φ_dom :=
      ratComp_assoc Φ ψ₂ φ hψ₂ hφ
  have hψ₂φ_eq : ratComp ψ₂ φ hφ = ratComp (ratComp φ α hα) (ratComp ψ₂ φ hφ) hψ₂φ_dom :=
    (ratComp_planeId_right (ratComp ψ₂ φ hφ) hψ₂φ_dom).symm.trans
      (ratComp_congr_left hψ₂φ_dom hφα.symm)
  have h4 : ratComp Φ (ratComp ψ₂ φ hφ) hψ₂φ_dom =
        ratComp Φ (ratComp (ratComp φ α hα) (ratComp ψ₂ φ hφ) hψ₂φ_dom)
          (jacobian_ratComp_ne_zero hψ₂φ_dom hφα_dom) :=
      ratComp_congr_right hψ₂φ_dom (jacobian_ratComp_ne_zero hψ₂φ_dom hφα_dom) hψ₂φ_eq
  have h5 : ratComp Φ (ratComp (ratComp φ α hα) (ratComp ψ₂ φ hφ) hψ₂φ_dom)
          (jacobian_ratComp_ne_zero hψ₂φ_dom hφα_dom) =
        ratComp (ratComp (ratComp Φ φ hφ) α hα) (ratComp ψ₂ φ hφ) hψ₂φ_dom :=
    calc ratComp Φ (ratComp (ratComp φ α hα) (ratComp ψ₂ φ hφ) hψ₂φ_dom)
            (jacobian_ratComp_ne_zero hψ₂φ_dom hφα_dom)
        = ratComp (ratComp Φ (ratComp φ α hα) hφα_dom) (ratComp ψ₂ φ hφ) hψ₂φ_dom :=
          (ratComp_assoc Φ (ratComp φ α hα) (ratComp ψ₂ φ hφ) hφα_dom hψ₂φ_dom).symm
      _ = ratComp (ratComp (ratComp Φ φ hφ) α hα) (ratComp ψ₂ φ hφ) hψ₂φ_dom :=
          ratComp_congr_left hψ₂φ_dom (ratComp_assoc Φ φ α hφ hα).symm
  have h6 : ratComp (ratComp (ratComp Φ φ hφ) α hα) (ratComp ψ₂ φ hφ) hψ₂φ_dom =
        ratComp (ratComp Φ φ hφ) (ratComp α (ratComp ψ₂ φ hφ) hψ₂φ_dom) hαψ₂_dom :=
      ratComp_assoc (ratComp Φ φ hφ) α (ratComp ψ₂ φ hφ) hα hψ₂φ_dom
  have h7 : ratComp (ratComp Φ φ hφ) (ratComp α (ratComp ψ₂ φ hφ) hψ₂φ_dom) hαψ₂_dom =
        ratComp (ratComp Φ φ hφ) ψ₁ hψ₁ :=
      ratComp_congr_right hαψ₂_dom hψ₁ ((ratComp_assoc α ψ₂ φ hψ₂ hφ).symm.trans hconj.symm)
  exact (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))).symm

/-- Birational conjugacy preserves `IsGroupTranslateEndo`. -/
theorem isGroupTranslateEndo_of_birat_conj {k : Type*} [Field k] [CharZero k]
    {h₁ h₂ φ α : PlaneRatMap k}
    (hφ : jacobian φ ≠ 0) (hα : jacobian α ≠ 0) (hinv : IsBirationalInv φ α)
    (hh₂ : jacobian h₂ ≠ 0) (hconj : h₁ = ratComp (ratComp α h₂ hh₂) φ hφ)
    (hg₂ : IsGroupTranslateEndo h₂) : IsGroupTranslateEndo h₁ := by
  obtain ⟨E, τ, Φ, Ψ, hτ, hΦ, hΨ, _, hΦΨ, hEconj⟩ := hg₂
  have hE : jacobian E.toRatMap ≠ 0 := E.jacobian_ne_zero
  have hτE : jacobian (ratComp τ E.toRatMap hE) ≠ 0 :=
    jacobian_ratComp_ne_zero hE (isGroupTranslate_dom hτ)
  have hΦ' : jacobian (ratComp Φ φ hφ) ≠ 0 := jacobian_ratComp_ne_zero hφ hΦ
  have hΨ' : jacobian (ratComp α Ψ hΨ) ≠ 0 := jacobian_ratComp_ne_zero hΨ hα
  have hinv' : IsBirationalInv (ratComp Φ φ hφ) (ratComp α Ψ hΨ) :=
    isBirationalInv_comp hΦ hΨ hΦΨ hφ hα hinv
  have hh₁ : jacobian h₁ ≠ 0 := by
    rw [hconj]; exact jacobian_ratComp_ne_zero hφ (jacobian_ratComp_ne_zero hh₂ hα)
  refine ⟨E, τ, ratComp Φ φ hφ, ratComp α Ψ hΨ, hτ, hΦ', hΨ', hh₁, hinv', ?_⟩
  have hφα_dom : jacobian (ratComp φ α hα) ≠ 0 := jacobian_ratComp_ne_zero hα hφ
  have hh₂φ_dom : jacobian (ratComp h₂ φ hφ) ≠ 0 := jacobian_ratComp_ne_zero hφ hh₂
  have hαh₂ : jacobian (ratComp α h₂ hh₂) ≠ 0 := jacobian_ratComp_ne_zero hh₂ hα
  have hφα_h₂φ_dom : jacobian (ratComp (ratComp φ α hα) (ratComp h₂ φ hφ) hh₂φ_dom) ≠ 0 :=
    jacobian_ratComp_ne_zero hh₂φ_dom hφα_dom
  obtain ⟨_, _, _, hφα⟩ := hinv
  have hφh₁ : ratComp φ h₁ hh₁ = ratComp (ratComp φ α hα) (ratComp h₂ φ hφ) hh₂φ_dom := by
    have hA : ratComp φ h₁ hh₁ =
          ratComp φ (ratComp (ratComp α h₂ hh₂) φ hφ) (jacobian_ratComp_ne_zero hφ hαh₂) :=
      ratComp_congr_right hh₁ (jacobian_ratComp_ne_zero hφ hαh₂) hconj
    have hB : ratComp φ (ratComp (ratComp α h₂ hh₂) φ hφ) (jacobian_ratComp_ne_zero hφ hαh₂) =
          ratComp φ (ratComp α (ratComp h₂ φ hφ) hh₂φ_dom) (jacobian_ratComp_ne_zero hh₂φ_dom hα) :=
      ratComp_congr_right (jacobian_ratComp_ne_zero hφ hαh₂) (jacobian_ratComp_ne_zero hh₂φ_dom hα)
        (ratComp_assoc α h₂ φ hh₂ hφ)
    have hC : ratComp φ (ratComp α (ratComp h₂ φ hφ) hh₂φ_dom) (jacobian_ratComp_ne_zero hh₂φ_dom hα) =
          ratComp (ratComp φ α hα) (ratComp h₂ φ hφ) hh₂φ_dom :=
      (ratComp_assoc φ α (ratComp h₂ φ hφ) hα hh₂φ_dom).symm
    exact hA.trans (hB.trans hC)
  have h0 : ratComp (ratComp Φ φ hφ) h₁ hh₁ = ratComp Φ (ratComp h₂ φ hφ) hh₂φ_dom := by
    have ha : ratComp (ratComp Φ φ hφ) h₁ hh₁ =
          ratComp Φ (ratComp φ h₁ hh₁) (jacobian_ratComp_ne_zero hh₁ hφ) :=
      ratComp_assoc Φ φ h₁ hφ hh₁
    have hb : ratComp Φ (ratComp φ h₁ hh₁) (jacobian_ratComp_ne_zero hh₁ hφ) =
          ratComp Φ (ratComp (ratComp φ α hα) (ratComp h₂ φ hφ) hh₂φ_dom) hφα_h₂φ_dom :=
      ratComp_congr_right (jacobian_ratComp_ne_zero hh₁ hφ) hφα_h₂φ_dom hφh₁
    have hc : ratComp Φ (ratComp (ratComp φ α hα) (ratComp h₂ φ hφ) hh₂φ_dom) hφα_h₂φ_dom =
          ratComp Φ (ratComp h₂ φ hφ) hh₂φ_dom :=
      ratComp_congr_right hφα_h₂φ_dom hh₂φ_dom
        ((ratComp_congr_left hh₂φ_dom hφα).trans (ratComp_planeId_right (ratComp h₂ φ hφ) hh₂φ_dom))
    exact ha.trans (hb.trans hc)
  have h1 : ratComp Φ (ratComp h₂ φ hφ) hh₂φ_dom = ratComp (ratComp Φ h₂ hh₂) φ hφ :=
    (ratComp_assoc Φ h₂ φ hh₂ hφ).symm
  have h2 : ratComp (ratComp Φ h₂ hh₂) φ hφ =
        ratComp (ratComp (ratComp τ E.toRatMap E.jacobian_ne_zero) Φ hΦ) φ hφ :=
    ratComp_congr_left hφ hEconj
  have h3 : ratComp (ratComp (ratComp τ E.toRatMap E.jacobian_ne_zero) Φ hΦ) φ hφ =
        ratComp (ratComp τ E.toRatMap E.jacobian_ne_zero) (ratComp Φ φ hφ) hΦ' :=
    ratComp_assoc (ratComp τ E.toRatMap E.jacobian_ne_zero) Φ φ hΦ hφ
  exact h0.trans (h1.trans (h2.trans h3))


section RatHomClassify

/-- A univariate polynomial over a char-0 field vanishing everywhere is zero. -/
lemma poly_eq_zero_of_eval_eq_zero {k : Type*} [Field k] [CharZero k] (p : Polynomial k)
    (h : ∀ x : k, Polynomial.eval x p = 0) : p = 0 := by
  rw [← Polynomial.funext (p := p) (q := 0)]
  intro x; rw [h x, Polynomial.eval_zero]

/-- Evaluating `finSuccEquiv k n F` mapped by `eval v` at `x` equals `eval (Fin.cons x v) F`. -/
lemma eval_finSuccEquiv_map {k : Type*} [CommSemiring k] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) k) (x : k) (v : Fin n → k) :
    Polynomial.eval x ((MvPolynomial.finSuccEquiv k n F).map (MvPolynomial.eval v)) =
      MvPolynomial.eval (Fin.cons x v) F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hcons : (Fin.cons (α := fun _ => k) x v) i =
        Polynomial.eval x (Polynomial.map (MvPolynomial.eval v)
          ((MvPolynomial.finSuccEquiv k n) (MvPolynomial.X i))) := by
      refine Fin.cases ?_ ?_ i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · intro j; simp [MvPolynomial.finSuccEquiv_X_succ]
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X, hcons]

/-- A multivariate polynomial in `Fin n` variables over a char-0 field vanishing everywhere is zero. -/
lemma mvPoly_eq_zero_of_eval_eq_zero {k : Type*} [Field k] [CharZero k] :
    ∀ {n : ℕ} (F : MvPolynomial (Fin n) k), (∀ v : Fin n → k, MvPolynomial.eval v F = 0) → F = 0
  | 0, F, h => by
    have hF : F = MvPolynomial.C (F.coeff 0) := by
      by_cases h0 : F = 0
      · subst h0; simp
      · have hsupp : F.support = {0} := by
          ext m
          simp only [MvPolynomial.mem_support_iff, Finset.mem_singleton]
          constructor
          · intro _; ext i; exact Fin.elim0 i
          · intro hm hc
            have hm' : (0 : Fin 0 →₀ ℕ) = m := by ext i; exact Fin.elim0 i
            rw [← hm'] at hc
            have hc0 : F.coeff 0 = 0 := hc
            apply h0; ext m'
            have h0' : m' = 0 := by ext i; exact Fin.elim0 i
            rw [h0', hc0]; rfl
        conv_lhs => rw [MvPolynomial.as_sum F, hsupp, Finset.sum_singleton, MvPolynomial.monomial_zero']
    have h0 := h Fin.elim0
    rw [hF, MvPolynomial.eval_C] at h0
    rw [hF, h0, map_zero]
  | n + 1, F, h => by
    let P : Polynomial (MvPolynomial (Fin n) k) := MvPolynomial.finSuccEquiv k n F
    have hP : P = 0 := by
      apply Polynomial.ext
      intro j
      rw [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_eq_zero (n := n)
      intro v
      have hmap0 : P.map (MvPolynomial.eval v) = 0 := by
        apply poly_eq_zero_of_eval_eq_zero
        intro x
        rw [eval_finSuccEquiv_map, h (Fin.cons x v)]
      have hc := congr_arg (fun q => Polynomial.coeff q j) hmap0
      simpa [Polynomial.coeff_map, Polynomial.coeff_zero] using hc
    exact (MvPolynomial.finSuccEquiv k n).injective (by simpa [P] using hP)

/-- If `G ≠ 0` and `F` vanishes wherever `G` does not vanish, then `F = 0`. -/
lemma mvPoly2_eq_zero_of_ne_zero_eval {k : Type*} [Field k] [CharZero k]
    (F G : PlanePoly k) (hG : G ≠ 0)
    (h : ∀ v : Fin 2 → k, MvPolynomial.eval v G ≠ 0 → MvPolynomial.eval v F = 0) : F = 0 := by
  have hFG : F * G = 0 := by
    apply mvPoly_eq_zero_of_eval_eq_zero
    intro v
    rw [map_mul]
    by_cases hv : MvPolynomial.eval v G = 0
    · rw [hv, mul_zero]
    · rw [h v hv, zero_mul]
  exact (mul_eq_zero.mp hFG).resolve_right hG

/-- For `PlanePoly k` over a field, `totalDegree` of a product of nonzero polynomials is additive. -/
lemma mvPoly2_totalDegree_mul {k : Type*} [Field k]
    {p q : PlanePoly k} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  apply le_antisymm (MvPolynomial.totalDegree_mul p q)
  have hps : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  have hqs : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  obtain ⟨m₁, hm₁, hdm₁⟩ := Finset.exists_mem_eq_sup p.support hps (fun m => m.sum fun _ e => e)
  obtain ⟨n₁, hn₁, hdn₁⟩ := Finset.exists_mem_eq_sup q.support hqs (fun n => n.sum fun _ e => e)
  have hp_deg : p.totalDegree = p.support.sup (fun m => m.sum fun _ e => e) := rfl
  have hq_deg : q.totalDegree = q.support.sup (fun n => n.sum fun _ e => e) := rfl
  have hex_p : ∃ m₀ ∈ p.support, (m₀.sum fun _ e => e) = p.totalDegree ∧
      ∀ m ∈ p.support, (m.sum fun _ e => e) = p.totalDegree → m₀ 0 ≤ m 0 := by
    have hne : (p.support.filter (fun m => (m.sum fun _ e => e) = p.totalDegree)).Nonempty :=
      ⟨m₁, Finset.mem_filter.mpr ⟨hm₁, hdm₁.symm.trans hp_deg.symm⟩⟩
    obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image _ (fun m => m 0) hne
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hm₀
    exact ⟨m₀, hs, hd, fun m hm hdm => hmin m (Finset.mem_filter.mpr ⟨hm, hdm⟩)⟩
  have hex_q : ∃ n₀ ∈ q.support, (n₀.sum fun _ e => e) = q.totalDegree ∧
      ∀ n ∈ q.support, (n.sum fun _ e => e) = q.totalDegree → n₀ 0 ≤ n 0 := by
    have hne : (q.support.filter (fun n => (n.sum fun _ e => e) = q.totalDegree)).Nonempty :=
      ⟨n₁, Finset.mem_filter.mpr ⟨hn₁, hdn₁.symm.trans hq_deg.symm⟩⟩
    obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_min_image _ (fun n => n 0) hne
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hn₀
    exact ⟨n₀, hs, hd, fun n hn hdn => hmin n (Finset.mem_filter.mpr ⟨hn, hdn⟩)⟩
  obtain ⟨m₀, hm₀sup, hm₀deg, hm₀_min⟩ := hex_p
  obtain ⟨n₀, hn₀sup, hn₀deg, hn₀_min⟩ := hex_q
  have hpm₀ : p.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀sup
  have hqn₀ : q.coeff n₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hn₀sup
  have hsum_add : (m₀ + n₀).sum (fun _ e => e) = p.totalDegree + q.totalDegree := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hm₀deg, hn₀deg]
  have hprod_ne : (p * q).coeff (m₀ + n₀) ≠ 0 := by
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (m₀, n₀)]
    · exact mul_ne_zero hpm₀ hqn₀
    · intro x hx hne
      by_contra hnz
      have hanti : x.1 + x.2 = m₀ + n₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hpx : p.coeff x.1 ≠ 0 := fun h0 => hnz (by rw [h0, zero_mul])
      have hqx : q.coeff x.2 ≠ 0 := fun h0 => hnz (by rw [h0, mul_zero])
      have hx1_sup : x.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr hpx
      have hx2_sup : x.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr hqx
      have hx1_le : (x.1.sum fun _ e => e) ≤ p.totalDegree := by
        rw [hp_deg]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hx1_sup
      have hx2_le : (x.2.sum fun _ e => e) ≤ q.totalDegree := by
        rw [hq_deg]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hx2_sup
      have hsum_eq : (x.1.sum fun _ e => e) + (x.2.sum fun _ e => e) =
          p.totalDegree + q.totalDegree := by
        rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hanti, hsum_add]
      have hx1_deg : (x.1.sum fun _ e => e) = p.totalDegree := by omega
      have hx2_deg : (x.2.sum fun _ e => e) = q.totalDegree := by omega
      have hx1_0 : m₀ 0 ≤ x.1 0 := hm₀_min x.1 hx1_sup hx1_deg
      have hx2_0 : n₀ 0 ≤ x.2 0 := hn₀_min x.2 hx2_sup hx2_deg
      have h0_sum : x.1 0 + x.2 0 = m₀ 0 + n₀ 0 := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hanti; simpa using this
      have h1_sum : x.1 1 + x.2 1 = m₀ 1 + n₀ 1 := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hanti; simpa using this
      have hm₀_0 : m₀ 0 + m₀ 1 = p.totalDegree := by
        rw [← hm₀deg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have hn₀_0 : n₀ 0 + n₀ 1 = q.totalDegree := by
        rw [← hn₀deg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have hx1_0' : x.1 0 + x.1 1 = p.totalDegree := by
        rw [← hx1_deg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have hx2_0' : x.2 0 + x.2 1 = q.totalDegree := by
        rw [← hx2_deg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have hx10 : x.1 0 = m₀ 0 := by omega
      have hx11 : x.1 1 = m₀ 1 := by omega
      have hx20 : x.2 0 = n₀ 0 := by omega
      have hx21 : x.2 1 = n₀ 1 := by omega
      have hx1_eq : x.1 = m₀ := by ext i; fin_cases i; exact hx10; exact hx11
      have hx2_eq : x.2 = n₀ := by ext i; fin_cases i; exact hx20; exact hx21
      exact hne (Prod.ext hx1_eq hx2_eq)
    · intro hnot; exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : m₀ + n₀ = m₀ + n₀)))
  have hmem : m₀ + n₀ ∈ (p * q).support := MvPolynomial.mem_support_iff.mpr hprod_ne
  have hle : (m₀ + n₀).sum (fun _ e => e) ≤ (p * q).totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
  exact le_trans (le_of_eq hsum_add.symm) hle

/-- Over a field, dividing a nonzero polynomial by a nonzero divisor does not increase `totalDegree`. -/
lemma mvPoly2_totalDegree_le_of_dvd {k : Type*} [Field k]
    {d p : PlanePoly k} (hd : d ∣ p) (hp : p ≠ 0) :
    d.totalDegree ≤ p.totalDegree := by
  obtain ⟨q, rfl⟩ := hd
  have hd0 : d ≠ 0 := fun h0 => hp (by simp [h0])
  have hq0 : q ≠ 0 := fun h0 => hp (by simp [h0])
  rw [mvPoly2_totalDegree_mul hd0 hq0]
  omega

/-- Every rational function `f : PlaneFunc k` admits a reduced fraction `P / Q` (`IsRelPrime P Q`). -/
lemma exists_relPrime_frac {k : Type*} [Field k] (f : PlaneFunc k) :
    ∃ P Q : PlanePoly k, Q ≠ 0 ∧ f = toFunc P / toFunc Q ∧
      (∀ d : PlanePoly k, d ∣ P → d ∣ Q → IsUnit d) := by
  classical
  have hdiv : ∀ g : PlaneFunc k, ∃ P Q : PlanePoly k, Q ≠ 0 ∧ g = toFunc P / toFunc Q := by
    intro g
    obtain ⟨⟨P, Q⟩, hmk⟩ := IsLocalization.surj (nonZeroDivisors (PlanePoly k)) g
    have hQ0 : (Q : PlanePoly k) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp Q.2
    have hQF : toFunc (Q : PlanePoly k) ≠ 0 := toFunc_ne_zero_iff.mpr hQ0
    exact ⟨P, (Q : PlanePoly k), hQ0, eq_div_of_mul_eq hQF hmk⟩
  obtain ⟨P₀, Q₀, hQ₀, hf₀⟩ := hdiv f
  by_cases hP₀ : P₀ = 0
  · refine ⟨0, 1, one_ne_zero, ?_, fun d _ hd1 => isUnit_of_dvd_one hd1⟩
    rw [hf₀, hP₀, toFunc_zero, toFunc_one, div_one, zero_div]
  · have hstep : ∀ N : ℕ, ∀ P Q : PlanePoly k, P ≠ 0 → Q ≠ 0 → P.totalDegree + Q.totalDegree ≤ N →
        ∃ P' Q' : PlanePoly k, Q' ≠ 0 ∧ toFunc P / toFunc Q = toFunc P' / toFunc Q' ∧
          (∀ d : PlanePoly k, d ∣ P' → d ∣ Q' → IsUnit d) := by
      intro N
      induction N with
      | zero =>
        intro P Q hP hQ hdeg
        refine ⟨P, Q, hQ, rfl, ?_⟩
        intro d hPd _
        have hd0 : d ≠ 0 := fun h0 => by rw [h0] at hPd; exact hP (zero_dvd_iff.mp hPd)
        have hle := mvPoly2_totalDegree_le_of_dvd hPd hP
        have hd_deg : d.totalDegree = 0 := by omega
        have hdC : d = MvPolynomial.C (d.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd_deg
        have hc0 : d.coeff 0 ≠ 0 := fun hc => hd0 (by rw [hdC, hc, map_zero])
        rw [hdC]
        have hinv : (MvPolynomial.C (d.coeff 0) : PlanePoly k) * MvPolynomial.C ((d.coeff 0)⁻¹) = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
        have hinv' : (MvPolynomial.C ((d.coeff 0)⁻¹) : PlanePoly k) * MvPolynomial.C (d.coeff 0) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
        exact ⟨⟨(MvPolynomial.C (d.coeff 0) : PlanePoly k), MvPolynomial.C ((d.coeff 0)⁻¹), hinv, hinv'⟩, rfl⟩
      | succ N ih =>
        intro P Q hP hQ hdeg
        by_cases hred : ∀ d : PlanePoly k, d ∣ P → d ∣ Q → IsUnit d
        · exact ⟨P, Q, hQ, rfl, hred⟩
        · push Not at hred
          obtain ⟨d, hPd, hQd, hdu⟩ := hred
          obtain ⟨P₁, rfl⟩ := hPd
          obtain ⟨Q₁, rfl⟩ := hQd
          have hd0 : d ≠ 0 := fun h0 => hQ (by simp [h0])
          have hP₁ : P₁ ≠ 0 := fun h0 => hP (by simp [h0])
          have hQ₁ : Q₁ ≠ 0 := fun h0 => hQ (by simp [h0])
          have hd_deg : 1 ≤ d.totalDegree := by
            by_contra hlt
            have h0 : d.totalDegree = 0 := by omega
            have hdC : d = MvPolynomial.C (d.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
            have hc0 : d.coeff 0 ≠ 0 := fun hc => hd0 (by rw [hdC, hc, map_zero])
            have hinv : d * MvPolynomial.C ((d.coeff 0)⁻¹) = 1 := calc
              d * MvPolynomial.C ((d.coeff 0)⁻¹) = MvPolynomial.C (d.coeff 0) * MvPolynomial.C ((d.coeff 0)⁻¹) := congr_arg (· * _) hdC
              _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
            have hinv' : MvPolynomial.C ((d.coeff 0)⁻¹) * d = 1 := calc
              MvPolynomial.C ((d.coeff 0)⁻¹) * d = MvPolynomial.C ((d.coeff 0)⁻¹) * MvPolynomial.C (d.coeff 0) := congr_arg (_ * ·) hdC
              _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
            exact hdu ⟨⟨d, MvPolynomial.C ((d.coeff 0)⁻¹), hinv, hinv'⟩, rfl⟩
          have hmulP := mvPoly2_totalDegree_mul hd0 hP₁
          have hmulQ := mvPoly2_totalDegree_mul hd0 hQ₁
          obtain ⟨P', Q', hQ', heq', hrel'⟩ := ih P₁ Q₁ hP₁ hQ₁ (by omega)
          refine ⟨P', Q', hQ', ?_, hrel'⟩
          rw [← heq']
          have hdF : toFunc d ≠ 0 := toFunc_ne_zero_iff.mpr hd0
          rw [toFunc_mul, toFunc_mul]
          field_simp [hdF]
    obtain ⟨P', Q', hQ', heq', hrel'⟩ := hstep (P₀.totalDegree + Q₀.totalDegree) P₀ Q₀ hP₀ hQ₀ le_rfl
    exact ⟨P', Q', hQ', hf₀.trans heq', hrel'⟩

/-- If both partial derivatives of a `PlanePoly` vanish (in char 0), the polynomial is constant. -/
lemma mvPoly_pderiv_both_zero_eq_C {k : Type*} [Field k] [CharZero k] (P : PlanePoly k)
    (h0 : MvPolynomial.pderiv (0 : Fin 2) P = 0) (h1 : MvPolynomial.pderiv (1 : Fin 2) P = 0) :
    ∃ c : k, P = MvPolynomial.C c := by
  refine ⟨MvPolynomial.eval (fun _ => 0) P, ?_⟩
  conv_lhs => rw [MvPolynomial.as_sum P]
  conv_rhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm0 : m 0 = 0 := by
    by_contra hne
    have hc := congr_arg (fun p => p.coeff (m - Finsupp.single 0 1)) h0
    rw [MvPolynomial.coeff_pderiv] at hc
    have hsub : m - Finsupp.single 0 1 + Finsupp.single 0 1 = m := by
      ext j; by_cases hj : j = 0
      · subst hj; simp; omega
      · simp [Finsupp.single_eq_of_ne hj]
    have h1k : (((m - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 : ℕ) : k) + 1 = (m 0 : k) := by
      have h1' : (m - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 + 1 = m 0 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      exact_mod_cast h1'
    rw [h1k, hsub] at hc
    have hP0 : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hm0k : (m 0 : k) ≠ 0 := Nat.cast_ne_zero.mpr hne
    exact mul_ne_zero hP0 hm0k hc
  have hm1 : m 1 = 0 := by
    by_contra hne
    have hc := congr_arg (fun p => p.coeff (m - Finsupp.single 1 1)) h1
    rw [MvPolynomial.coeff_pderiv] at hc
    have hsub : m - Finsupp.single 1 1 + Finsupp.single 1 1 = m := by
      ext j; by_cases hj : j = 1
      · subst hj; simp; omega
      · simp [Finsupp.single_eq_of_ne hj]
    have h1k : (((m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 : ℕ) : k) + 1 = (m 1 : k) := by
      have h1' : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 + 1 = m 1 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      exact_mod_cast h1'
    rw [h1k, hsub] at hc
    have hP0 : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hm1k : (m 1 : k) ≠ 0 := Nat.cast_ne_zero.mpr hne
    exact mul_ne_zero hP0 hm1k hc
  have hm_eq : m = 0 := by ext j; fin_cases j <;> simp [hm0, hm1]
  rw [hm_eq, MvPolynomial.monomial_zero', MvPolynomial.eval_C]

/-- If both partial derivatives of a `PlaneFunc` vanish (in char 0), it is constant. -/
lemma planeFunc_pderiv_both_zero_eq_C {k : Type*} [Field k] [CharZero k] (f : PlaneFunc k)
    (h0 : pderivFunc 0 f = 0) (h1 : pderivFunc 1 f = 0) :
    ∃ c : k, f = toFunc (MvPolynomial.C c) := by
  obtain ⟨P, Q, hQ, hf, hrel⟩ := exists_relPrime_frac f
  by_cases hP : P = 0
  · exact ⟨0, by rw [hf, hP, toFunc_zero, zero_div, map_zero, toFunc_zero]⟩
  · have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
    have hPF : toFunc P ≠ 0 := toFunc_ne_zero_iff.mpr hP
    have hnum_eq : ∀ i : Fin 2, pderivFunc i f = 0 →
        MvPolynomial.pderiv i P * Q = P * MvPolynomial.pderiv i Q := by
      intro i hi
      have hd := congr_arg (pderivFunc i) hf
      rw [hi, pderivFunc_div i (toFunc P) (toFunc Q) hQF] at hd
      have hnum : pderivFunc i (toFunc P) * toFunc Q - toFunc P * pderivFunc i (toFunc Q) = 0 := by
        rw [eq_div_iff (pow_ne_zero 2 hQF), zero_mul] at hd; exact hd.symm
      rw [pderivFunc_toFunc, pderivFunc_toFunc, ← toFunc_mul, ← toFunc_mul, ← toFunc_sub] at hnum
      exact sub_eq_zero.mp (toFunc_injective (hnum.trans toFunc_zero.symm))
    have hP' : ∀ i : Fin 2, MvPolynomial.pderiv i P = 0 := by
      intro i
      have hi : pderivFunc i f = 0 := by fin_cases i <;> assumption
      have hpoly := hnum_eq i hi
      have hdvd : P ∣ MvPolynomial.pderiv i P * Q := ⟨MvPolynomial.pderiv i Q, hpoly⟩
      have hPd : P ∣ MvPolynomial.pderiv i P :=
        IsRelPrime.dvd_of_dvd_mul_right hrel hdvd
      by_contra hne
      have hle := mvPoly2_totalDegree_le_of_dvd hPd hne
      have hdeg_pos : 0 < P.totalDegree := by
        by_contra h0'
        have hz : P.totalDegree = 0 := by omega
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
        rw [hC, MvPolynomial.pderiv_C] at hne
        exact hne rfl
      have hle1 : (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
        rw [MvPolynomial.as_sum (MvPolynomial.pderiv i P)]
        refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun m hm => ?_)
        have hc : (MvPolynomial.pderiv i P).coeff m = P.coeff (m + Finsupp.single i 1) * ((m i : k) + 1) :=
          MvPolynomial.coeff_pderiv P m
        by_cases hm0 : (MvPolynomial.pderiv i P).coeff m = 0
        · rw [hm0, MvPolynomial.monomial_zero, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
        · have hm' : m + Finsupp.single i 1 ∈ P.support :=
            MvPolynomial.mem_support_iff.mpr (fun hz => hm0 (by rw [hc, hz, zero_mul]))
          have hle_m : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree := by
            have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm'
            have heq : P.totalDegree = P.support.sup (fun s => s.sum fun _ e => e) := rfl
            omega
          have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
          have hm_le : (MvPolynomial.monomial m ((MvPolynomial.pderiv i P).coeff m)).totalDegree ≤ m.sum (fun _ e => e) := by
            rw [MvPolynomial.totalDegree_monomial]; exact hm0
          exact le_trans hm_le (by omega)
      omega
    have hQ' : ∀ i : Fin 2, MvPolynomial.pderiv i Q = 0 := by
      intro i
      have hi : pderivFunc i f = 0 := by fin_cases i <;> assumption
      have hpoly := hnum_eq i hi
      rw [hP' i, zero_mul] at hpoly
      have hmul0 : toFunc P * toFunc (MvPolynomial.pderiv i Q) = 0 := by
        rw [← toFunc_mul, ← hpoly, toFunc_zero]
      exact toFunc_injective (((mul_eq_zero.mp hmul0).resolve_left hPF).trans toFunc_zero.symm)
    obtain ⟨cP, hcP⟩ := mvPoly_pderiv_both_zero_eq_C P (hP' 0) (hP' 1)
    obtain ⟨cQ, hcQ⟩ := mvPoly_pderiv_both_zero_eq_C Q (hQ' 0) (hQ' 1)
    refine ⟨cP / cQ, ?_⟩
    have hcQ0 : cQ ≠ 0 := fun h0 => hQ (by rw [hcQ, h0, map_zero])
    have hQF' : toFunc (MvPolynomial.C cQ) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hcQ0)
    rw [hf, hcP, hcQ, div_eq_iff hQF', ← toFunc_mul, ← map_mul, div_mul_cancel₀ cP hcQ0]


/-- Evaluating `MvPolynomial.aeval σ P` at `v` equals evaluating `P` at `eval v ∘ σ`. -/
lemma eval_aeval_plane2 {k : Type*} [Field k] {m : ℕ} (P : PlanePoly k)
    (σ : Fin 2 → MvPolynomial (Fin m) k) (v : Fin m → k) :
    MvPolynomial.eval v (MvPolynomial.aeval σ P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (σ i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

/-- For any finite set of nonzero polynomials in `Fin n` variables, there is a point where all
evaluate to nonzero. -/
lemma mvPoly_exists_ne_zero_finset {k : Type*} [Field k] [CharZero k] :
    ∀ {n : ℕ} (S : Finset (MvPolynomial (Fin n) k)), (∀ G ∈ S, G ≠ 0) →
      ∃ v : Fin n → k, ∀ G ∈ S, MvPolynomial.eval v G ≠ 0
  | 0, S, hS => by
    classical
    refine ⟨Fin.elim0, fun G hG h0 => hS G hG ?_⟩
    have hC : G = MvPolynomial.C (G.coeff 0) := by
      have hsupp : G.support = {0} := by
        ext m; simp only [MvPolynomial.mem_support_iff, Finset.mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · intro hm hc
          have hm' : (0 : Fin 0 →₀ ℕ) = m := by ext i; exact Fin.elim0 i
          rw [← hm'] at hc; apply hS G hG; ext m'
          have h0' : m' = 0 := by ext i; exact Fin.elim0 i
          rw [h0']; exact hc
      conv_lhs => rw [MvPolynomial.as_sum G, hsupp, Finset.sum_singleton, MvPolynomial.monomial_zero']
    rw [hC, MvPolynomial.eval_C] at h0
    rw [hC, h0, map_zero]
  | n + 1, S, hS => by
    classical
    let c : MvPolynomial (Fin (n + 1)) k → MvPolynomial (Fin n) k := fun G =>
      let Q := MvPolynomial.finSuccEquiv k n G
      if hQ : Q = 0 then 0 else Q.coeff (Q.support.min' (Polynomial.support_nonempty.mpr hQ))
    have hc_ne : ∀ G ∈ S, c G ≠ 0 := by
      intro G hG
      have hQ0 : MvPolynomial.finSuccEquiv k n G ≠ 0 :=
        fun h0 => hS G hG ((MvPolynomial.finSuccEquiv k n).injective (by simpa using h0))
      simp only [c, hQ0, ↓reduceDIte]
      exact Polynomial.mem_support_iff.mp
        (Finset.min'_mem _ (Polynomial.support_nonempty.mpr hQ0))
    obtain ⟨v, hv⟩ := mvPoly_exists_ne_zero_finset (n := n) (S.image c) (by
      intro H hH
      obtain ⟨G, hGS, rfl⟩ := Finset.mem_image.mp hH
      exact hc_ne G hGS)
    have hQmap_ne : ∀ G ∈ S, (MvPolynomial.finSuccEquiv k n G).map (MvPolynomial.eval v) ≠ 0 := by
      intro G hG h0
      have hQ0 : MvPolynomial.finSuccEquiv k n G ≠ 0 :=
        fun hz => hS G hG ((MvPolynomial.finSuccEquiv k n).injective (by simpa using hz))
      have hne := Polynomial.support_nonempty.mpr hQ0
      have hc := congr_arg (fun q => Polynomial.coeff q ((MvPolynomial.finSuccEquiv k n G).support.min' hne)) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      have hc' : MvPolynomial.eval v (c G) = 0 := by
        simpa only [c, hQ0, ↓reduceDIte] using hc
      exact hv (c G) (Finset.mem_image_of_mem c hG) hc'
    have hprod_ne : (∏ G ∈ S, (MvPolynomial.finSuccEquiv k n G).map (MvPolynomial.eval v)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hQmap_ne
    obtain ⟨x, hx⟩ : ∃ x : k,
        Polynomial.eval x (∏ G ∈ S, (MvPolynomial.finSuccEquiv k n G).map (MvPolynomial.eval v)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hprod_ne (poly_eq_zero_of_eval_eq_zero _ hall)
    refine ⟨Fin.cons x v, fun G hG hG0 => ?_⟩
    rw [Polynomial.eval_prod] at hx
    have hGx : Polynomial.eval x ((MvPolynomial.finSuccEquiv k n G).map (MvPolynomial.eval v)) = 0 := by
      rw [eval_finSuccEquiv_map]; exact hG0
    exact hx (Finset.prod_eq_zero hG hGx)

/-- Finite-set Zariski density in `Fin n` variables: if `F` vanishes whenever every `G ∈ S`
evaluates to nonzero (`∀ G ∈ S, G ≠ 0`), then `F = 0`. -/
lemma mvPoly_eq_zero_of_ne_zero_finset {k : Type*} [Field k] [CharZero k] {n : ℕ}
    (F : MvPolynomial (Fin n) k) (S : Finset (MvPolynomial (Fin n) k))
    (hS : ∀ G ∈ S, G ≠ 0)
    (h : ∀ v : Fin n → k, (∀ G ∈ S, MvPolynomial.eval v G ≠ 0) → MvPolynomial.eval v F = 0) :
    F = 0 := by
  classical
  by_contra hF0
  obtain ⟨w, hw⟩ := mvPoly_exists_ne_zero_finset (insert F S) (by
    intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hHS
    · exact hF0
    · exact hS H hHS)
  have hwS : ∀ G ∈ S, MvPolynomial.eval w G ≠ 0 :=
    fun G hG => hw G (Finset.mem_insert_of_mem hG)
  have hwF : MvPolynomial.eval w F ≠ 0 := hw F (Finset.mem_insert_self F S)
  exact hwF (h w hwS)

/-- Helper: coefficients of `(X + 1) ^ n` above degree `n` vanish and at degree `n` equal `1`. -/
lemma poly_X_add_one_pow_coeff {k : Type*} [Field k] [CharZero k] :
    ∀ (n m : ℕ), m > n → ((Polynomial.X + 1 : Polynomial k) ^ n).coeff m = 0
  | 0, m, hm => by
    have hne : m ≠ 0 := by omega
    simp [Polynomial.coeff_one, hne]
  | n + 1, m, hm => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X,
      poly_X_add_one_pow_coeff n m' (by omega),
      poly_X_add_one_pow_coeff n (m' + 1) (by omega), add_zero]

lemma poly_X_add_one_pow_coeff_diag {k : Type*} [Field k] [CharZero k] :
    ∀ n : ℕ, ((Polynomial.X + 1 : Polynomial k) ^ n).coeff n = 1
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X,
      poly_X_add_one_pow_coeff n (n + 1) (by omega), add_zero,
      poly_X_add_one_pow_coeff_diag n]

/-- If a nonzero univariate polynomial `p` satisfies `p(τ + 1) = lam * p(τ)` for all `τ : k`,
then `lam = 1`. -/
lemma poly_shift_one_eq_mul_imp_one {k : Type*} [Field k] [CharZero k]
    (p : Polynomial k) (lam : k) (hp : p ≠ 0)
    (h : ∀ τ : k, Polynomial.eval (τ + 1) p = lam * Polynomial.eval τ p) :
    lam = 1 := by
  have hpoly : p.comp (Polynomial.X + 1) = Polynomial.C lam * p := by
    rw [← Polynomial.funext (p := p.comp (Polynomial.X + 1)) (q := Polynomial.C lam * p)]
    intro τ
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, h τ]
  by_contra hne
  have hlam : lam - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hcoeff_ge : ∀ m ≥ p.natDegree, (p.comp (Polynomial.X + 1) - p).coeff m = 0 := by
    intro m hm
    rw [Polynomial.coeff_sub]
    have hexp : p.comp (Polynomial.X + 1) =
        ∑ i ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (p.coeff i) * (Polynomial.X + 1 : Polynomial k) ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
      rw [Polynomial.sum_comp]
      apply Finset.sum_congr rfl; intro i _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [hexp, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
        (Polynomial.C (p.coeff i) * (Polynomial.X + 1 : Polynomial k) ^ i).coeff m =
        if m = i then p.coeff i else 0 := by
      intro i hi
      have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Polynomial.coeff_C_mul]
      by_cases hmi : m = i
      · subst hmi; simp [poly_X_add_one_pow_coeff_diag]
      · simp [hmi, poly_X_add_one_pow_coeff i m (by omega)]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmeq : m = p.natDegree
    · subst hmeq
      rw [Finset.sum_ite_eq (Finset.range (p.natDegree + 1)) p.natDegree (fun i => p.coeff i),
        ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h), sub_self]
    · have hgt : p.natDegree < m := by omega
      have hsum0 : (∑ i ∈ Finset.range (p.natDegree + 1), if m = i then p.coeff i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [show m ≠ i by omega]
      have hp0 : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      rw [hsum0, hp0, sub_self]
  have hdeg_sub : (p.comp (Polynomial.X + 1) - p).natDegree < p.natDegree := by
    by_cases h0 : p.comp (Polynomial.X + 1) - p = 0
    · rw [h0, Polynomial.natDegree_zero]
      by_contra hpz
      have hp0 : p.natDegree = 0 := by omega
      have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
      have hc0 : p.coeff 0 ≠ 0 := fun hc => hp (by rw [hC, hc, map_zero])
      have h00 := h 0
      rw [hC, Polynomial.eval_C, Polynomial.eval_C] at h00
      have h1 : (lam - 1) * p.coeff 0 = 0 := by
        calc (lam - 1) * p.coeff 0 = lam * p.coeff 0 - p.coeff 0 := by ring
          _ = 0 := by rw [← h00, sub_self]
      exact hlam ((mul_eq_zero.mp h1).resolve_right hc0)
    · by_contra hge
      push Not at hge
      have hc0 := hcoeff_ge ((p.comp (Polynomial.X + 1) - p).natDegree) hge
      exact Polynomial.leadingCoeff_ne_zero.mpr h0 hc0
  have hdeg_rhs : (Polynomial.C lam * p - p).natDegree = p.natDegree := by
    have : Polynomial.C lam * p - p = Polynomial.C (lam - 1) * p := by
      rw [map_sub, Polynomial.C_1, sub_mul, one_mul]
    rw [this, Polynomial.natDegree_C_mul hlam]
  rw [hpoly, hdeg_rhs] at hdeg_sub
  exact lt_irrefl _ hdeg_sub

/-- Additivity of `degreeOf i` for nonzero `PlanePoly k`. -/
lemma mvPoly2_degreeOf_mul {k : Type*} [Field k] (i : Fin 2)
    {p q : PlanePoly k} (hp : p ≠ 0) (hq : q ≠ 0) :
    MvPolynomial.degreeOf i (p * q) = MvPolynomial.degreeOf i p + MvPolynomial.degreeOf i q := by
  classical
  apply le_antisymm (MvPolynomial.degreeOf_mul_le i p q)
  have hps : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  have hqs : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  let j : Fin 2 := if i = 0 then 1 else 0
  have hex_p : ∃ m₀ ∈ p.support, m₀ i = MvPolynomial.degreeOf i p ∧
      ∀ m ∈ p.support, m i = MvPolynomial.degreeOf i p → m₀ j ≤ m j := by
    obtain ⟨m₁, hm₁, hdm₁⟩ := Finset.exists_mem_eq_sup p.support hps (fun m => m i)
    have hne : (p.support.filter (fun m => m i = MvPolynomial.degreeOf i p)).Nonempty :=
      ⟨m₁, Finset.mem_filter.mpr ⟨hm₁, hdm₁.symm.trans (MvPolynomial.degreeOf_eq_sup i p).symm⟩⟩
    obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image _ (fun m => m j) hne
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hm₀
    exact ⟨m₀, hs, hd, fun m hm hdm => hmin m (Finset.mem_filter.mpr ⟨hm, hdm⟩)⟩
  have hex_q : ∃ n₀ ∈ q.support, n₀ i = MvPolynomial.degreeOf i q ∧
      ∀ n ∈ q.support, n i = MvPolynomial.degreeOf i q → n₀ j ≤ n j := by
    obtain ⟨n₁, hn₁, hdn₁⟩ := Finset.exists_mem_eq_sup q.support hqs (fun n => n i)
    have hne : (q.support.filter (fun n => n i = MvPolynomial.degreeOf i q)).Nonempty :=
      ⟨n₁, Finset.mem_filter.mpr ⟨hn₁, hdn₁.symm.trans (MvPolynomial.degreeOf_eq_sup i q).symm⟩⟩
    obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_min_image _ (fun n => n j) hne
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hn₀
    exact ⟨n₀, hs, hd, fun n hn hdn => hmin n (Finset.mem_filter.mpr ⟨hn, hdn⟩)⟩
  obtain ⟨m₀, hm₀sup, hm₀deg, hm₀_min⟩ := hex_p
  obtain ⟨n₀, hn₀sup, hn₀deg, hn₀_min⟩ := hex_q
  have hpm₀ : p.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀sup
  have hqn₀ : q.coeff n₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hn₀sup
  have hprod_ne : (p * q).coeff (m₀ + n₀) ≠ 0 := by
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (m₀, n₀)]
    · exact mul_ne_zero hpm₀ hqn₀
    · intro x hx hne
      by_contra hnz
      have hanti : x.1 + x.2 = m₀ + n₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hpx : p.coeff x.1 ≠ 0 := fun h0 => hnz (by rw [h0, zero_mul])
      have hqx : q.coeff x.2 ≠ 0 := fun h0 => hnz (by rw [h0, mul_zero])
      have hx1_sup : x.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr hpx
      have hx2_sup : x.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr hqx
      have hx1_le : x.1 i ≤ MvPolynomial.degreeOf i p := by
        rw [MvPolynomial.degreeOf_eq_sup i p]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s i) hx1_sup
      have hx2_le : x.2 i ≤ MvPolynomial.degreeOf i q := by
        rw [MvPolynomial.degreeOf_eq_sup i q]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s i) hx2_sup
      have hi_eq : x.1 i + x.2 i = m₀ i + n₀ i := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) hanti; simpa using this
      have hj_eq : x.1 j + x.2 j = m₀ j + n₀ j := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f j) hanti; simpa using this
      have hx1_i : x.1 i = m₀ i := by omega
      have hx2_i : x.2 i = n₀ i := by omega
      have hx1_j : m₀ j ≤ x.1 j := hm₀_min x.1 hx1_sup (hx1_i.trans hm₀deg)
      have hx2_j : n₀ j ≤ x.2 j := hn₀_min x.2 hx2_sup (hx2_i.trans hn₀deg)
      have hx1j : x.1 j = m₀ j := by omega
      have hx2j : x.2 j = n₀ j := by omega
      have hx1_eq : x.1 = m₀ := by
        ext r; by_cases hr : r = i
        · rw [hr]; exact hx1_i
        · have hj : r = j := by fin_cases i <;> fin_cases r <;> simp_all [j]
          rw [hj]; exact hx1j
      have hx2_eq : x.2 = n₀ := by
        ext r; by_cases hr : r = i
        · rw [hr]; exact hx2_i
        · have hj : r = j := by fin_cases i <;> fin_cases r <;> simp_all [j]
          rw [hj]; exact hx2j
      exact hne (Prod.ext hx1_eq hx2_eq)
    · intro hnot; exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : m₀ + n₀ = m₀ + n₀)))
  have hmem : m₀ + n₀ ∈ (p * q).support := MvPolynomial.mem_support_iff.mpr hprod_ne
  rw [MvPolynomial.degreeOf_eq_sup i (p * q)]
  have h1 := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s i) hmem
  rw [Finsupp.add_apply, hm₀deg, hn₀deg] at h1
  exact h1

/-- Specializing `MvPolynomial (Fin 4) k` at `(X 0, X 1, C c₀, C c₁)` sends `aeval σ P` to
`aeval (eval₂ C _ ∘ σ) P`. -/
lemma eval₂_C_fin4_aeval {k : Type*} [Field k] (P : PlanePoly k)
    (σ : Fin 2 → MvPolynomial (Fin 4) k) (c₀ c₁ : k) :
    MvPolynomial.eval₂ (MvPolynomial.C : k →+* PlanePoly k)
      (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C c₀, MvPolynomial.C c₁] : Fin 4 → PlanePoly k)
      (MvPolynomial.aeval σ P) =
      MvPolynomial.aeval (fun i =>
        MvPolynomial.eval₂ (MvPolynomial.C : k →+* PlanePoly k)
          (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C c₀, MvPolynomial.C c₁] : Fin 4 → PlanePoly k)
          (σ i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.eval₂_C]
  | add p q hp hq => rw [map_add, MvPolynomial.eval₂_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval₂_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- Evaluating `Q : PlanePoly k` along the line `τ ↦ a + τ • c` as a univariate polynomial. -/
lemma eval_line_poly {k : Type*} [Field k] (Q : PlanePoly k) (a c : Fin 2 → k) (τ : k) :
    Polynomial.eval τ
      (MvPolynomial.aeval (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.X * Polynomial.C (c i)) Q) =
      MvPolynomial.eval (fun i => a i + τ * c i) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    rw [map_add (MvPolynomial.aeval _ : PlanePoly k →ₐ[k] Polynomial k), Polynomial.eval_add,
      (MvPolynomial.eval _).map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul (MvPolynomial.aeval _ : PlanePoly k →ₐ[k] Polynomial k), Polynomial.eval_mul,
      (MvPolynomial.eval _).map_mul, hp,
      MvPolynomial.aeval_X, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X]

/-- Total degree of `Q(t + c)` is at most `Q.totalDegree`. -/
lemma totalDegree_aeval_add_le {k : Type*} [Field k] (Q : PlanePoly k) (c : Fin 2 → k) :
    (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (c i)) Q).totalDegree ≤
      Q.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum Q]
  rw [map_sum (MvPolynomial.aeval _ : PlanePoly k →ₐ[k] PlanePoly k)]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (Q.coeff m))
    (∏ i ∈ m.support, (MvPolynomial.X i + MvPolynomial.C (c i)) ^ m i)
  rw [MvPolynomial.totalDegree_C, zero_add] at h1
  refine le_trans h1 ?_
  have hprod : ∀ s : Finset (Fin 2),
      (∏ i ∈ s, (MvPolynomial.X i + MvPolynomial.C (c i)) ^ m i).totalDegree ≤
      ∑ i ∈ s, m i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hm1 := MvPolynomial.totalDegree_mul
        ((MvPolynomial.X a + MvPolynomial.C (c a)) ^ m a)
        (∏ i ∈ s, (MvPolynomial.X i + MvPolynomial.C (c i)) ^ m i)
      have h2 : ((MvPolynomial.X a + MvPolynomial.C (c a)) ^ m a).totalDegree ≤ m a := by
        have ha1 : (MvPolynomial.X a + MvPolynomial.C (c a)).totalDegree ≤ 1 := by
          have := MvPolynomial.totalDegree_add (MvPolynomial.X a) (MvPolynomial.C (c a))
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C] at this; exact this
        by_cases hm0 : m a = 0
        · simp [hm0]
        · have hpow := MvPolynomial.totalDegree_pow (MvPolynomial.X a + MvPolynomial.C (c a)) (m a)
          have hle1 : m a * (MvPolynomial.X a + MvPolynomial.C (c a)).totalDegree ≤ m a := by
            calc m a * (MvPolynomial.X a + MvPolynomial.C (c a)).totalDegree ≤ m a * 1 := Nat.mul_le_mul_left (m a) ha1
              _ = m a := mul_one _
          exact le_trans hpow hle1
      omega
  have hsum : ∑ i ∈ m.support, m i = m.sum (fun _ e => e) := rfl
  have hle_m : m.sum (fun _ e => e) ≤ Q.totalDegree := by
    have heq : Q.totalDegree = Q.support.sup (fun s => s.sum fun _ e => e) := rfl
    rw [heq]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
  exact le_trans (hprod m.support) (le_trans (le_of_eq hsum) hle_m)

/-- If `Q : PlanePoly k` (`Q ≠ 0`) satisfies `Q(t) ∣ Q(t + c)` for every `c` with `Q(c) ≠ 0`,
then `Q` is a nonzero constant. -/
lemma poly2_dvd_add_shift_imp_C {k : Type*} [Field k] [CharZero k] (Q : PlanePoly k) (hQ : Q ≠ 0)
    (hdvd : ∀ c : Fin 2 → k, MvPolynomial.eval c Q ≠ 0 →
      Q ∣ MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (c i)) Q) :
    ∃ q₀ : k, q₀ ≠ 0 ∧ Q = MvPolynomial.C q₀ := by
  classical
  have hev_add : ∀ (c t : Fin 2 → k),
      MvPolynomial.eval t
        (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (c i)) Q) =
        MvPolynomial.eval (fun i => t i + c i) Q := by
    intro c t
    rw [eval_aeval_plane2]
    have hfun : (fun i : Fin 2 => MvPolynomial.eval t (MvPolynomial.X i + MvPolynomial.C (c i))) =
        (fun i => t i + c i) := by funext i; fin_cases i <;> simp
    rw [hfun]
  have hshift : ∀ c : Fin 2 → k, MvPolynomial.eval c Q ≠ 0 →
      MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (c i)) Q = Q := by
    intro c hQc
    obtain ⟨R, hR⟩ := hdvd c hQc
    have hR0 : R ≠ 0 := fun h0 => by
      have h1 : MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (c i)) Q = 0 := by
        rw [hR, h0, mul_zero]
      have h2 := congr_arg (MvPolynomial.eval (fun _ => 0)) h1
      rw [hev_add c (fun _ => 0), map_zero] at h2
      have h3 : (fun i : Fin 2 => (0 : k) + c i) = c := by funext i; simp
      rw [h3] at h2
      exact hQc h2
    have hdeg_le := totalDegree_aeval_add_le Q c
    rw [hR, mvPoly2_totalDegree_mul hQ hR0] at hdeg_le
    have hRdeg : R.totalDegree = 0 := by omega
    have hRC : R = MvPolynomial.C (R.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hRdeg
    let lam : k := R.coeff 0
    have hRlam : MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (c i)) Q =
        MvPolynomial.C lam * Q := by rw [hR, hRC, mul_comm]
    have hQ0 : MvPolynomial.eval (fun _ => 0) Q ≠ 0 := by
      intro h0
      have h1 := congr_arg (MvPolynomial.eval (fun _ => 0)) hRlam
      rw [hev_add c (fun _ => 0), map_mul, MvPolynomial.eval_C, h0, mul_zero] at h1
      have h3 : (fun i : Fin 2 => (0 : k) + c i) = c := by funext i; simp
      rw [h3] at h1
      exact hQc h1
    obtain ⟨a₀, ha₀⟩ := mvPoly_exists_ne_zero_finset {Q} (by simp [hQ])
    have hQa₀ : MvPolynomial.eval a₀ Q ≠ 0 := ha₀ Q (by simp)
    let p : Polynomial k :=
      MvPolynomial.aeval (fun i : Fin 2 => Polynomial.C (a₀ i) + Polynomial.X * Polynomial.C (c i)) Q
    have hp0 : p ≠ 0 := by
      intro h0
      have h1 := congr_arg (Polynomial.eval 0) h0
      rw [eval_line_poly, Polynomial.eval_zero] at h1
      have h3 : (fun i => a₀ i + 0 * c i) = a₀ := by funext i; simp
      rw [h3] at h1
      exact hQa₀ h1
    have hlam1 : lam = 1 := by
      apply poly_shift_one_eq_mul_imp_one p lam hp0
      intro τ
      rw [eval_line_poly, eval_line_poly]
      have h1 := congr_arg (MvPolynomial.eval (fun i => a₀ i + τ * c i)) hRlam
      rw [hev_add c (fun i => a₀ i + τ * c i), map_mul, MvPolynomial.eval_C] at h1
      have h3 : (fun i : Fin 2 => a₀ i + τ * c i + c i) = (fun i => a₀ i + (τ + 1) * c i) := by
        funext i; ring
      rw [h3] at h1
      exact h1
    rw [hlam1, map_one, one_mul] at hRlam
    exact hRlam
  set q₀ := MvPolynomial.eval (fun _ => 0) Q
  have hQ_eq : Q = MvPolynomial.C q₀ := by
    have hsub0 : Q - MvPolynomial.C q₀ = 0 := by
      apply mvPoly_eq_zero_of_ne_zero_finset _ {Q} (by simp [hQ])
      intro c hc
      have hQc : MvPolynomial.eval c Q ≠ 0 := hc Q (by simp)
      rw [map_sub, MvPolynomial.eval_C]
      have h2 : MvPolynomial.eval c Q = MvPolynomial.eval (fun _ => 0) Q := calc
        MvPolynomial.eval c Q = MvPolynomial.eval (fun i => (0 : k) + c i) Q := by
          have hc0 : (fun i : Fin 2 => (0 : k) + c i) = c := funext fun i => by simp
          exact congr_arg (fun f => MvPolynomial.eval f Q) hc0.symm
        _ = MvPolynomial.eval (fun _ => 0)
              (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (c i)) Q) :=
            (hev_add c (fun _ => 0)).symm
        _ = MvPolynomial.eval (fun _ => 0) Q := by rw [hshift c hQc]
      exact sub_eq_zero.mpr h2
    exact sub_eq_zero.mp hsub0
  obtain ⟨c₀, hc₀⟩ := mvPoly_exists_ne_zero_finset {Q} (by simp [hQ])
  have hq₀0 : q₀ ≠ 0 := by
    intro h0
    have hQc := hc₀ Q (by simp)
    rw [hQ_eq, h0, map_zero] at hQc
    exact hQc rfl
  exact ⟨q₀, hq₀0, hQ_eq⟩

/-- Helper: specializing `(w 2, w 3)` to constants `(c 0, c 1)` in a polynomial identity on `Fin 4`. -/
lemma eval_aeval_const_fin2 {k : Type*} [Field k] (P : PlanePoly k) (c : Fin 2 → k)
    (σ : Fin 2 → MvPolynomial (Fin 4) k) (τ : Fin 2 → PlanePoly k)
    (hστ : ∀ i : Fin 2,
      MvPolynomial.eval₂ (MvPolynomial.C : k →+* PlanePoly k)
        (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C (c 0), MvPolynomial.C (c 1)] : Fin 4 → PlanePoly k)
        (σ i) = τ i) :
    MvPolynomial.eval₂ (MvPolynomial.C : k →+* PlanePoly k)
      (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C (c 0), MvPolynomial.C (c 1)] : Fin 4 → PlanePoly k)
      (MvPolynomial.aeval σ P) = MvPolynomial.aeval τ P := by
  rw [eval₂_C_fin4_aeval]
  have hfun : (fun i : Fin 2 =>
      MvPolynomial.eval₂ (MvPolynomial.C : k →+* PlanePoly k)
        (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C (c 0), MvPolynomial.C (c 1)] : Fin 4 → PlanePoly k)
        (σ i)) = τ := funext hστ
  rw [hfun]

/-- If both partial derivatives of a `PlanePoly` are constant `C a, C b`, the polynomial is
`C d + C a * X 0 + C b * X 1`. -/
lemma mvPoly_pderiv_both_const_eq_lin {k : Type*} [Field k] [CharZero k] (P : PlanePoly k) (a b : k)
    (h0 : MvPolynomial.pderiv (0 : Fin 2) P = MvPolynomial.C a)
    (h1 : MvPolynomial.pderiv (1 : Fin 2) P = MvPolynomial.C b) :
    ∃ d : k, P = MvPolynomial.C d + MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b * MvPolynomial.X 1 := by
  set R := P - MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C b * MvPolynomial.X 1
  have hR0 : MvPolynomial.pderiv (0 : Fin 2) R = 0 := by
    simp only [R, map_sub, Derivation.leibniz, MvPolynomial.pderiv_C, mul_zero,
      add_zero, MvPolynomial.pderiv_X, Pi.single_apply, ↓reduceIte,
      one_ne_zero, smul_eq_mul, mul_one, h0, sub_self]
  have hR1 : MvPolynomial.pderiv (1 : Fin 2) R = 0 := by
    simp only [R, map_sub, Derivation.leibniz, MvPolynomial.pderiv_C, mul_zero,
      add_zero, sub_zero, MvPolynomial.pderiv_X, Pi.single_apply, ↓reduceIte,
      zero_ne_one, smul_eq_mul, mul_one, h1, sub_self]
  obtain ⟨d, hd⟩ := mvPoly_pderiv_both_zero_eq_C R hR0 hR1
  exact ⟨d, by rw [← hd]; dsimp only [R]; ring⟩

/-- Evaluating `MvPolynomial.aeval MvPolynomial.X` on `PlanePoly k` is the identity. -/
lemma aeval_X_id_plane2 {k : Type*} [CommSemiring k] (A : PlanePoly k) :
    MvPolynomial.aeval (MvPolynomial.X : Fin 2 → PlanePoly k) A = A := by
  induction A using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, ha, MvPolynomial.aeval_X]

/-- Composition of `MvPolynomial.aeval` on `PlanePoly k`. -/
lemma aeval_comp_plane2 {k : Type*} [CommSemiring k] (f g : Fin 2 → PlanePoly k) (P : PlanePoly k) :
    MvPolynomial.aeval f (MvPolynomial.aeval g P) =
      MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.aeval f (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- Truncated `Finsupp` arithmetic around `Finsupp.single i 1` when `1 ≤ m i`. -/
lemma finsupp_add_sub_single_plane2 (i : Fin 2) (m : Fin 2 →₀ ℕ) (h : 1 ≤ m i) :
    m = Finsupp.single i 1 + (m - Finsupp.single i 1) ∧
    m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
  constructor
  · ext j; by_cases hij : j = i
    · subst hij; simp; omega
    · simp [Finsupp.single_eq_of_ne hij]
  · ext j; by_cases hij : j = i
    · subst hij; simp; omega
    · simp [Finsupp.single_eq_of_ne hij]

/-- Coefficient of `X i * p` at `m` when `1 ≤ m i` is `p.coeff (m - single i 1)`. -/
lemma coeff_X_mul_plane2 {k : Type*} [CommSemiring k] (i : Fin 2) (p : PlanePoly k) (m : Fin 2 →₀ ℕ)
    (hm : 1 ≤ m i) :
    (MvPolynomial.X i * p).coeff m = p.coeff (m - Finsupp.single i 1) := by
  conv_lhs => rw [(finsupp_add_sub_single_plane2 i m hm).1]
  exact MvPolynomial.coeff_X_mul (m - Finsupp.single i 1) i p

/-- Helper: a polynomial of `totalDegree = 0` in `PlanePoly k` is a constant. -/
lemma mvPoly2_eq_C_of_totalDegree_zero {k : Type*} [CommSemiring k] {p : PlanePoly k}
    (hd : p.totalDegree = 0) : p = MvPolynomial.C (p.coeff 0) := by
  ext m; rw [MvPolynomial.coeff_C]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right (fun h => absurd h.symm hm)]
    have hne : ∃ j : Fin 2, m j ≠ 0 := by
      by_contra h; push Not at h; exact hm (Finsupp.ext fun j => h j)
    obtain ⟨j, hj⟩ := hne
    have hgt : p.totalDegree < m.sum fun _ e => e := by
      rw [hd, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have hcases : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hcases with rfl | rfl <;> omega
    exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt hgt

/-- Every unit in `PlanePoly k` over a characteristic-zero field is a nonzero constant. -/
lemma planePoly_unit_eq_C {k : Type*} [Field k] [CharZero k] {p : PlanePoly k} (hp : IsUnit p) :
    ∃ c : k, c ≠ 0 ∧ p = MvPolynomial.C c := by
  obtain ⟨q, hq⟩ := hp.exists_right_inv
  have hp0 : p ≠ 0 := hp.ne_zero
  have hq0 : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq; exact zero_ne_one hq
  have hdeg := congr_arg MvPolynomial.totalDegree hq
  rw [mvPoly2_totalDegree_mul hp0 hq0, MvPolynomial.totalDegree_one] at hdeg
  have hdp : p.totalDegree = 0 := by omega
  have hC := mvPoly2_eq_C_of_totalDegree_zero hdp
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0; rw [hC, h0, map_zero, zero_mul] at hq; exact zero_ne_one hq
  exact ⟨p.coeff 0, hc0, hC⟩

/-- A polynomial in `PlanePoly k` over a characteristic-zero field vanishing off a nonzero polynomial `H ≠ 0` is zero. -/
lemma mvPoly2_eq_zero_off_ne_zero {k : Type*} [Field k] [CharZero k]
    {F H : PlanePoly k} (hH : H ≠ 0)
    (h : ∀ v : Fin 2 → k, MvPolynomial.eval v H ≠ 0 → MvPolynomial.eval v F = 0) : F = 0 := by
  have hFH : F * H = 0 := by
    apply mvPoly_eq_zero_of_eval_eq_zero
    intro v; rw [map_mul]
    by_cases hv : MvPolynomial.eval v H = 0
    · rw [hv, mul_zero]
    · rw [h v hv, zero_mul]
  exact (mul_eq_zero.mp hFH).resolve_right hH

/-- A polynomial `Q` in `PlanePoly k` dividing `X i * ∂_i Q` (for both `i = 0, 1`) is a single monomial
`C c * X 0 ^ d₀ * X 1 ^ d₁`. -/
lemma mvPoly_eq_monom_of_dvd_X_mul_pderiv {k : Type*} [Field k] [CharZero k]
    {Q : PlanePoly k} (hQ : Q ≠ 0)
    (hdvd : ∀ i : Fin 2, Q ∣ MvPolynomial.X i * MvPolynomial.pderiv i Q) :
    ∃ (c : k) (d₀ d₁ : ℕ), Q = MvPolynomial.C c * MvPolynomial.X 0 ^ d₀ * MvPolynomial.X 1 ^ d₁ := by
  have hlex_max : ∀ (S : Finset (Fin 2 →₀ ℕ)), S.Nonempty →
      ∃ m ∈ S, ∀ s ∈ S, s 0 ≤ m 0 ∧ (s 0 = m 0 → s 1 ≤ m 1) := fun S hS => by
    let S0 := S.filter (fun t => t 0 = S.sup (fun u => u 0))
    have hS0 : S0.Nonempty := by
      obtain ⟨u, hu, hu_eq⟩ := Finset.exists_mem_eq_sup S hS (fun u => u 0)
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hu_eq.symm⟩⟩
    obtain ⟨m, hm_f, hm_max1⟩ := Finset.exists_max_image S0 (fun u => u 1) hS0
    have hmS : m ∈ S := (Finset.mem_filter.mp hm_f).1
    have hm_eq0 : m 0 = S.sup (fun u => u 0) := (Finset.mem_filter.mp hm_f).2
    refine ⟨m, hmS, fun s hs => ⟨by rw [hm_eq0]; exact Finset.le_sup (f := fun u => u 0) hs,
      fun h0 => hm_max1 s (Finset.mem_filter.mpr ⟨hs, by rw [h0, hm_eq0]⟩)⟩⟩
  have heig : ∀ (i : Fin 2) (e : k), MvPolynomial.X i * MvPolynomial.pderiv i Q = MvPolynomial.C e * Q →
      ∀ m ∈ Q.support, (m i : k) = e := by
    intro i e he m hm
    have hstep0 : ∀ s : Fin 2 →₀ ℕ, s i = 0 → (MvPolynomial.X i * MvPolynomial.pderiv i Q).coeff s = 0 := fun s hsi => by
      rw [MvPolynomial.coeff_mul, Finset.sum_eq_zero]
      intro x hx
      have hadd : x.1 + x.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx1i : x.1 i = 0 := by have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) hadd; simp [hsi] at this; omega
      have hne : Finsupp.single i (1 : ℕ) ≠ x.1 := fun h => by
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) h; simp [hx1i] at this
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_right (fun h => absurd h hne), zero_mul]
    have hstep1 : ∀ s : Fin 2 →₀ ℕ, s i ≠ 0 → Q.coeff s * (s i : k) = e * Q.coeff s := fun s hsi => by
      have hcs := congr_arg (fun p : PlanePoly k => p.coeff s) he
      have hsub := finsupp_add_sub_single_plane2 i s (by omega)
      have h1 : (s - Finsupp.single i (1 : ℕ)) i + 1 = s i := by
        have h' := congr_arg (fun f : Fin 2 →₀ ℕ => f i) hsub.2
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at h'; exact h'
      have hcast : ((s - Finsupp.single i (1 : ℕ)) i : k) + 1 = (s i : k) := by
        have h1' := congr_arg (Nat.cast (R := k)) h1; rwa [Nat.cast_add, Nat.cast_one] at h1'
      have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal s,
          (MvPolynomial.monomial (Finsupp.single i (1 : ℕ)) (1 : k)).coeff x.1 *
            (MvPolynomial.pderiv i Q).coeff x.2 = Q.coeff s * (s i : k) := by
        rw [Finset.sum_eq_single (Finsupp.single i (1 : ℕ), s - Finsupp.single i (1 : ℕ))]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, one_mul, MvPolynomial.coeff_pderiv]
          dsimp only; rw [hsub.2, hcast]
        · intro x hx hxne
          have hadd : x.1 + x.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          by_cases hx1 : x.1 = Finsupp.single i (1 : ℕ)
          · have hx2 : x.2 = s - Finsupp.single i (1 : ℕ) := by
              rw [← hadd, hx1]; ext a; by_cases hai : a = i
              · subst hai; simp
              · simp
            exact absurd (Prod.ext hx1 hx2) hxne
          · rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => hx1 h.symm), zero_mul]
        · intro hnm; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hsub.1.symm) hnm
      rw [MvPolynomial.X, MvPolynomial.coeff_mul, hsum, MvPolynomial.coeff_C_mul] at hcs; exact hcs
    by_cases he0 : e = 0
    · rw [he0]
      by_cases hmi : m i = 0
      · rw [hmi, Nat.cast_zero]
      · have h1 := hstep1 m hmi
        rw [he0, zero_mul] at h1
        exact absurd h1 (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (by exact_mod_cast hmi))
    · have hmi : m i ≠ 0 := fun h0 => by
        have hc := congr_arg (fun p : PlanePoly k => p.coeff m) he
        rw [hstep0 m h0, MvPolynomial.coeff_C_mul] at hc
        exact mul_ne_zero he0 (MvPolynomial.mem_support_iff.mp hm) hc.symm
      have h1 := hstep1 m hmi
      exact mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hm) (by linear_combination h1)
  have hconst_quot : ∀ i : Fin 2, ∃ e : k, MvPolynomial.X i * MvPolynomial.pderiv i Q = MvPolynomial.C e * Q := by
    intro i
    obtain ⟨c, hc⟩ := hdvd i
    by_cases hc0 : c = 0
    · refine ⟨0, ?_⟩; rw [hc, hc0, mul_zero, map_zero, zero_mul]
    · obtain ⟨a, ha⟩ : ∃ a, a ∈ Q.support := by
        by_contra hempty; push Not at hempty
        exact hQ (MvPolynomial.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem hempty))
      obtain ⟨b, hb⟩ : ∃ b, b ∈ c.support := by
        by_contra hempty; push Not at hempty
        exact hc0 (MvPolynomial.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem hempty))
      obtain ⟨a0, ha0, ha0_lex⟩ := hlex_max Q.support ⟨a, ha⟩
      obtain ⟨b0, hb0, hb0_lex⟩ := hlex_max c.support ⟨b, hb⟩
      have hR_ne : (Q * c).coeff (a0 + b0) ≠ 0 := by
        rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (a0, b0)]
        · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha0) (MvPolynomial.mem_support_iff.mp hb0)
        · intro x hx hxne
          have hadd : x.1 + x.2 = a0 + b0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have h01 : x.1 0 + x.2 0 = a0 0 + b0 0 := by have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hadd; simpa using this
          have h11 : x.1 1 + x.2 1 = a0 1 + b0 1 := by have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hadd; simpa using this
          by_cases hQ0 : Q.coeff x.1 = 0; · rw [hQ0, zero_mul]
          · by_cases hC0 : c.coeff x.2 = 0; · rw [hC0, mul_zero]
            · have h1 := ha0_lex x.1 (MvPolynomial.mem_support_iff.mpr hQ0)
              have h2 := hb0_lex x.2 (MvPolynomial.mem_support_iff.mpr hC0)
              have hx10 : x.1 0 = a0 0 := by omega
              have hx20 : x.2 0 = b0 0 := by omega
              have hx11 : x.1 1 = a0 1 := by have := h1.2 hx10; omega
              have hx21 : x.2 1 = b0 1 := by have := h2.2 hx20; omega
              exact absurd (Prod.ext (Finsupp.ext fun l => by fin_cases l <;> assumption)
                (Finsupp.ext fun l => by fin_cases l <;> assumption)) hxne
        · intro hnm; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : a0 + b0 = a0 + b0)) hnm
      have hL_of_notMem : ∀ {s : Fin 2 →₀ ℕ}, s ∉ Q.support → (MvPolynomial.X i * MvPolynomial.pderiv i Q).coeff s = 0 := fun {s} hs => by
        rw [MvPolynomial.coeff_mul, Finset.sum_eq_zero]
        intro x hx
        have hadd : x.1 + x.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 = Finsupp.single i (1 : ℕ)
        · have hx2 : x.2 = s - Finsupp.single i (1 : ℕ) := by
            rw [← hadd, hx1]; ext l; by_cases hli : l = i
            · subst hli; simp
            · simp
          rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_left hx1.symm, one_mul, hx2, MvPolynomial.coeff_pderiv]
          by_cases hge : 1 ≤ s i
          · have hsub_add : (s - Finsupp.single i (1 : ℕ)) + Finsupp.single i (1 : ℕ) = s :=
              (finsupp_add_sub_single_plane2 i s hge).2
            rw [hsub_add, MvPolynomial.notMem_support_iff.mp hs, zero_mul]
          · have hsi0 : s i = 0 := by omega
            rw [hx1, hx2] at hadd; have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) hadd; simp [hsi0] at this
        · rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_right (fun h => hx1 h.symm), zero_mul]
      have hb0_0 : b0 = 0 := by
        ext l
        by_cases hmem : a0 + b0 ∈ Q.support
        · have hle := ha0_lex (a0 + b0) hmem
          have h0' := hle.1; simp only [Finsupp.add_apply] at h0'
          have h0 : (a0 + b0) 0 = a0 0 := by simp only [Finsupp.add_apply]; omega
          have h1 := hle.2 h0; simp only [Finsupp.add_apply] at h1
          fin_cases l <;> simp only [Fin.mk_zero, Fin.mk_one, Finsupp.zero_apply] <;> omega
        · have hL0' := hL_of_notMem hmem
          rw [← hc, hL0'] at hR_ne; exact absurd rfl hR_ne
      have hc_C : c = MvPolynomial.C (c.coeff 0) := by
        ext s
        by_cases hs0 : s = 0
        · subst hs0; rw [MvPolynomial.coeff_C, ite_eq_left rfl]
        · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hs0)]
          by_contra hne
          have hle := hb0_lex s (MvPolynomial.mem_support_iff.mpr hne)
          rw [hb0_0] at hle
          simp only [Finsupp.zero_apply] at hle
          apply hs0; ext l; fin_cases l <;> simp only [Fin.mk_zero, Fin.mk_one, Finsupp.zero_apply] <;> omega
      exact ⟨c.coeff 0, by
        rw [hc]
        calc Q * c = Q * MvPolynomial.C (c.coeff 0) := congr_arg (Q * ·) hc_C
          _ = MvPolynomial.C (c.coeff 0) * Q := mul_comm _ _⟩
  obtain ⟨e0, he0⟩ := hconst_quot 0
  obtain ⟨e1, he1⟩ := hconst_quot 1
  obtain ⟨m, hm⟩ : ∃ m, m ∈ Q.support := by
    by_contra hempty; push Not at hempty
    exact hQ (MvPolynomial.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem hempty))
  refine ⟨Q.coeff m, m 0, m 1, ?_⟩
  ext s
  have hmon_eq : (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 : PlanePoly k) =
      MvPolynomial.monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [mul_assoc, MvPolynomial.coeff_C_mul, hmon_eq, MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ Q.support
  · have hs0 : (s 0 : k) = e0 := heig 0 e0 he0 s hs
    have hs1 : (s 1 : k) = e1 := heig 1 e1 he1 s hs
    have hm0 : (m 0 : k) = e0 := heig 0 e0 he0 m hm
    have hm1 : (m 1 : k) = e1 := heig 1 e1 he1 m hm
    have h0 : s 0 = m 0 := by exact_mod_cast hs0.trans hm0.symm
    have h1 : s 1 = m 1 := by exact_mod_cast hs1.trans hm1.symm
    have hsm : s = m := by ext l; fin_cases l <;> assumption
    have hms : Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) = m := by ext l; fin_cases l <;> simp
    rw [ite_eq_left (hms.trans hsm.symm), hsm, mul_one]
  · rw [MvPolynomial.notMem_support_iff.mp hs]
    by_cases h0 : s 0 = m 0 ∧ s 1 = m 1
    · exfalso; apply hs
      have hsm : s = m := by ext l; fin_cases l; exact h0.1; exact h0.2
      rw [hsm]; exact hm
    · have hne : Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) ≠ s := fun h => h0 (by
        have h0' := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
        have h1' := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add, add_zero] at h0' h1'
        exact ⟨h0'.symm, h1'.symm⟩)
      rw [ite_eq_right hne, mul_zero]

lemma mvPoly_pderiv_eq_zero_of_dvd_self {k : Type*} [Field k] [CharZero k]
    (i : Fin 2) {Q : PlanePoly k} (hdvd : Q ∣ MvPolynomial.pderiv i Q) :
    MvPolynomial.pderiv i Q = 0 := by
  by_contra hne
  have hQ0 : Q ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  obtain ⟨r, hr⟩ := hdvd
  have hr0 : r ≠ 0 := fun h0 => hne (by rw [hr, h0, mul_zero])
  have hdeg := congr_arg MvPolynomial.totalDegree hr
  rw [mvPoly2_totalDegree_mul hQ0 hr0] at hdeg
  have hle : (MvPolynomial.pderiv i Q).totalDegree ≤ Q.totalDegree - 1 := pderiv_totalDegree_le i Q
  have hdeg_r : r.totalDegree = 0 := by omega
  have hrC : r = MvPolynomial.C (r.coeff 0) := mvPoly2_eq_C_of_totalDegree_zero hdeg_r
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image Q.support (fun m => m.sum fun _ e => e)
    (MvPolynomial.support_nonempty.mpr hQ0)
  have hc := congr_arg (fun p : PlanePoly k => p.coeff m₀) hr
  rw [hrC, mul_comm, MvPolynomial.coeff_C_mul] at hc
  have h0 : (MvPolynomial.pderiv i Q).coeff m₀ = 0 := by
    rw [MvPolynomial.coeff_pderiv]
    by_cases hmem : m₀ + Finsupp.single i 1 ∈ Q.support
    · exfalso
      have hsum_le := hmax (m₀ + Finsupp.single i 1) hmem
      have hgt : (m₀ + Finsupp.single i 1).sum (fun _ e => e) > m₀.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
            Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Finsupp.add_apply]
        have hi_cases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi_cases with rfl | rfl
        · have h00 : (fun₀ | (0 : Fin 2) => (1 : ℕ)) 0 = 1 := Finsupp.single_eq_same
          have h01 : (fun₀ | (0 : Fin 2) => (1 : ℕ)) 1 = 0 := Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)
          rw [h00, h01]; omega
        · have h10 : (fun₀ | (1 : Fin 2) => (1 : ℕ)) 0 = 0 := Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)
          have h11 : (fun₀ | (1 : Fin 2) => (1 : ℕ)) 1 = 1 := Finsupp.single_eq_same
          rw [h10, h11]; omega
      omega
    · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]
  rw [h0] at hc
  have hrc0 : r.coeff 0 ≠ 0 := fun h => hr0 (by rw [hrC, h, map_zero])
  exact (MvPolynomial.mem_support_iff.mp hm₀) ((mul_eq_zero.mp hc.symm).resolve_left hrc0)

/-- A rational function `f : PlaneFunc k` with both partial derivatives zero is constant. -/
lemma planeFunc_eq_C_of_pderiv_zero {k : Type*} [Field k] [CharZero k] {f : PlaneFunc k}
    (h0 : pderivFunc 0 f = 0) (h1 : pderivFunc 1 f = 0) :
    ∃ c : k, f = toFunc (MvPolynomial.C c) := by
  obtain ⟨P, Q, hQ, hf, hPQ_rp⟩ := exists_relPrime_frac f
  have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
  have hcross : ∀ i : Fin 2, MvPolynomial.pderiv i P * Q - P * MvPolynomial.pderiv i Q = 0 := by
    intro i
    have hi : pderivFunc i f = 0 := by fin_cases i <;> assumption
    rw [hf, pderivFunc_div i _ _ hQF, pderivFunc_toFunc, pderivFunc_toFunc, div_eq_zero_iff] at hi
    rcases hi with hnum | hden
    · exact toFunc_injective (by simpa only [toFunc_sub, toFunc_mul, toFunc_zero] using hnum)
    · exact absurd (eq_zero_of_pow_eq_zero hden) hQF
  have hQd0 : MvPolynomial.pderiv 0 Q = 0 :=
    mvPoly_pderiv_eq_zero_of_dvd_self 0 (IsRelPrime.dvd_of_dvd_mul_left (fun d hdP hdQ => hPQ_rp d hdQ hdP)
      ⟨MvPolynomial.pderiv 0 P, by linear_combination -hcross 0⟩)
  have hQd1 : MvPolynomial.pderiv 1 Q = 0 :=
    mvPoly_pderiv_eq_zero_of_dvd_self 1 (IsRelPrime.dvd_of_dvd_mul_left (fun d hdP hdQ => hPQ_rp d hdQ hdP)
      ⟨MvPolynomial.pderiv 1 P, by linear_combination -hcross 1⟩)
  obtain ⟨q₀, hQC⟩ := mvPoly_pderiv_both_zero_eq_C Q hQd0 hQd1
  have hq₀ : q₀ ≠ 0 := fun hzero => hQ (by rw [hQC, hzero, map_zero])
  have hPd0 : MvPolynomial.pderiv 0 P = 0 :=
    mvPoly_pderiv_eq_zero_of_dvd_self 0 (IsRelPrime.dvd_of_dvd_mul_left hPQ_rp
      ⟨MvPolynomial.pderiv 0 Q, by linear_combination hcross 0⟩)
  have hPd1 : MvPolynomial.pderiv 1 P = 0 :=
    mvPoly_pderiv_eq_zero_of_dvd_self 1 (IsRelPrime.dvd_of_dvd_mul_left hPQ_rp
      ⟨MvPolynomial.pderiv 1 Q, by linear_combination hcross 1⟩)
  obtain ⟨p₀, hPC⟩ := mvPoly_pderiv_both_zero_eq_C P hPd0 hPd1
  refine ⟨p₀ / q₀, ?_⟩
  rw [hf, hPC, hQC, div_eq_iff (toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hq₀)),
      toFunc_C, toFunc_C, toFunc_C, ← map_mul, div_mul_cancel₀ _ hq₀]

/-- Helper: `∂_j (aeval (X + C t) P) = aeval (X + C t) (∂_j P)`. -/
lemma pderiv_aeval_add_C_plane2 {k : Type*} [CommRing k] (j : Fin 2) (P : PlanePoly k) (t : Fin 2 → k) :
    MvPolynomial.pderiv j (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l + MvPolynomial.C (t l)) P) =
      MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l + MvPolynomial.C (t l)) (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, MvPolynomial.pderiv_mul, ha, MvPolynomial.aeval_X, MvPolynomial.pderiv_X,
        map_add, MvPolynomial.pderiv_C, add_zero]
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- Helper: `∂_j (aeval (X * C t) P) = aeval (X * C t) (∂_j P) * C (t j)`. -/
lemma pderiv_aeval_mul_C_plane2 {k : Type*} [CommRing k] (j : Fin 2) (P : PlanePoly k) (t : Fin 2 → k) :
    MvPolynomial.pderiv j (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (t l)) P) =
      MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (t l)) (MvPolynomial.pderiv j P) *
        MvPolynomial.C (t j) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb, add_mul]
  | mul_X a i ha =>
    simp only [map_mul, MvPolynomial.pderiv_mul, ha, MvPolynomial.aeval_X,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, mul_zero, add_zero]
    fin_cases j <;> fin_cases i <;> simp <;> ring

/-- Helper: `![v 0, v 1] = v` for `v : Fin 2 → k`. -/
lemma vec2_cons_eq {k : Type*} (v : Fin 2 → k) : ![v 0, v 1] = v := by
  ext i; fin_cases i <;> rfl

/-- Helper: `IsRelPrime` symmetry. -/
lemma isRelPrime_symm_plane2 {k : Type*} [CommSemiring k] {P Q : PlanePoly k} (h : IsRelPrime P Q) :
    IsRelPrime Q P := fun _ hQ hP => h hP hQ

/-- If `H : MvPolynomial (Fin 4) k` vanishes whenever `F : MvPolynomial (Fin 4) k` is nonzero, `H = 0`. -/
lemma mvPoly4_eq_zero_off_ne_zero {k : Type*} [Field k] [Infinite k] {H F : MvPolynomial (Fin 4) k}
    (hF : F ≠ 0) (hvan : ∀ w : Fin 4 → k, MvPolynomial.eval w F ≠ 0 → MvPolynomial.eval w H = 0) :
    H = 0 := by
  by_contra hH
  have hprod : H * F ≠ 0 := mul_ne_zero hH hF
  apply hprod
  apply MvPolynomial.funext
  intro w
  rw [map_mul, map_zero]
  by_cases hw : MvPolynomial.eval w F = 0
  · rw [hw, mul_zero]
  · rw [hvan w hw, zero_mul]

/-- Classification of additive rational functions `f : PlaneFunc k` satisfying
`f(t + s) = f(t) + f(s)` off poles: `f = C a * X 0 + C b * X 1 + C d`. -/
lemma rat_add_hom_eq_lin {k : Type*} [Field k] [CharZero k] (f : PlaneFunc k)
    (hinv : ∀ (P Q : PlanePoly k), Q ≠ 0 → f = toFunc P / toFunc Q →
      ∀ (w : Fin 4 → k),
        MvPolynomial.eval ![w 0, w 1] Q ≠ 0 →
        MvPolynomial.eval ![w 2, w 3] Q ≠ 0 →
        MvPolynomial.eval ![w 0 + w 2, w 1 + w 3] Q ≠ 0 →
        MvPolynomial.eval ![w 0 + w 2, w 1 + w 3] P / MvPolynomial.eval ![w 0 + w 2, w 1 + w 3] Q =
        MvPolynomial.eval ![w 0, w 1] P / MvPolynomial.eval ![w 0, w 1] Q +
        MvPolynomial.eval ![w 2, w 3] P / MvPolynomial.eval ![w 2, w 3] Q) :
    ∃ a b d : k, f = toFunc (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C d) := by
  classical
  obtain ⟨P, Q, hQ, hf, _⟩ := exists_relPrime_frac f
  have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
  have hev_add : ∀ (R : PlanePoly k) (t y : Fin 2 → k),
      MvPolynomial.eval y (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l + MvPolynomial.C (t l)) R) =
      MvPolynomial.eval (fun l : Fin 2 => y l + t l) R := by
    intro R t y
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | mul_X u l hu =>
      rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X]
      simp [MvPolynomial.eval_X]
  have hderiv_const : ∀ j : Fin 2, ∃ c : k, pderivFunc j f = toFunc (MvPolynomial.C c) := by
    intro j
    let A : PlanePoly k := MvPolynomial.pderiv j P * Q - P * MvPolynomial.pderiv j Q
    have hA_id : ∀ (t : Fin 2 → k), MvPolynomial.eval t Q ≠ 0 →
        MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l + MvPolynomial.C (t l)) A * Q ^ 2 =
        A * MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l + MvPolynomial.C (t l)) Q ^ 2 := by
      intro t htQ
      let σ : Fin 2 → PlanePoly k := fun l => MvPolynomial.X l + MvPolynomial.C (t l)
      let Pt : PlanePoly k := MvPolynomial.aeval σ P
      let Qt : PlanePoly k := MvPolynomial.aeval σ Q
      let dPt : PlanePoly k := MvPolynomial.aeval σ (MvPolynomial.pderiv j P)
      let dQt : PlanePoly k := MvPolynomial.aeval σ (MvPolynomial.pderiv j Q)
      have hQt_ne : Qt ≠ 0 := fun h0 => htQ (by
        have hev0 : ∀ R : PlanePoly k, MvPolynomial.eval (fun _ => (0 : k)) (MvPolynomial.aeval σ R) = MvPolynomial.eval t R := fun R => by
          induction R using MvPolynomial.induction_on with
          | C c => simp
          | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
          | mul_X u l hu => rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]; simp
        have := congr_arg (MvPolynomial.eval (fun _ => 0)) h0
        rw [hev0 Q, map_zero] at this; exact this)
      have hQtF : toFunc Qt ≠ 0 := toFunc_ne_zero_iff.mpr hQt_ne
      let β : k := MvPolynomial.eval t P / MvPolynomial.eval t Q
      have hPQ_eq : Pt * Q = P * Qt + MvPolynomial.C β * (Qt * Q) := by
        let cast2 : Fin 2 → Fin 4 := Fin.castLE (by decide)
        let σa4 : Fin 2 → MvPolynomial (Fin 4) k := fun l => MvPolynomial.X (R := k) (cast2 l) + MvPolynomial.X (R := k) (⟨2 + l.val, by omega⟩ : Fin 4)
        let σt4 : Fin 2 → MvPolynomial (Fin 4) k := fun l => MvPolynomial.X (R := k) (⟨2 + l.val, by omega⟩ : Fin 4)
        let P4 : MvPolynomial (Fin 4) k := MvPolynomial.rename cast2 P
        let Q4 : MvPolynomial (Fin 4) k := MvPolynomial.rename cast2 Q
        let Pt4 : MvPolynomial (Fin 4) k := MvPolynomial.aeval σa4 P
        let Qt4 : MvPolynomial (Fin 4) k := MvPolynomial.aeval σa4 Q
        let P_t4 : MvPolynomial (Fin 4) k := MvPolynomial.aeval σt4 P
        let Q_t4 : MvPolynomial (Fin 4) k := MvPolynomial.aeval σt4 Q
        let H4 : MvPolynomial (Fin 4) k := Pt4 * Q4 * Q_t4 - P4 * Qt4 * Q_t4 - P_t4 * Q4 * Qt4
        have hev_l : ∀ (R : PlanePoly k) (w : Fin 4 → k),
            MvPolynomial.eval w (MvPolynomial.rename cast2 R) = MvPolynomial.eval ![w 0, w 1] R := fun R w => by
          rw [MvPolynomial.eval_rename]
          exact congr_arg (fun g : Fin 2 → k => MvPolynomial.eval g R) (by ext l; fin_cases l <;> rfl)
        have hev_a : ∀ (R : PlanePoly k) (w : Fin 4 → k),
            MvPolynomial.eval w (MvPolynomial.aeval σa4 R) =
            MvPolynomial.eval ![w 0 + w 2, w 1 + w 3] R := fun R w => by
          induction R using MvPolynomial.induction_on with
          | C c => simp
          | add u v hu hv => simp only [map_add, hu, hv]
          | mul_X u l hu =>
            simp only [map_mul, MvPolynomial.aeval_X, hu]
            fin_cases l <;> simp [σa4, cast2]
        have hev_r : ∀ (R : PlanePoly k) (w : Fin 4 → k),
            MvPolynomial.eval w (MvPolynomial.aeval σt4 R) =
            MvPolynomial.eval ![w 2, w 3] R := fun R w => by
          induction R using MvPolynomial.induction_on with
          | C c => simp
          | add u v hu hv => simp only [map_add, hu, hv]
          | mul_X u l hu =>
            simp only [map_mul, MvPolynomial.aeval_X, hu]
            fin_cases l <;> simp [σt4]
        have hF4_ne : Q4 * Q_t4 * Qt4 ≠ 0 := by
          have hQt_ne' : Qt4 ≠ 0 := fun h0 => by
            let ψs : MvPolynomial (Fin 4) k →ₐ[k] PlanePoly k := MvPolynomial.aeval (R := k) (σ := Fin 4) (fun l : Fin 4 =>
              match l with
              | 0 => (MvPolynomial.X 0 : PlanePoly k) - MvPolynomial.X 2
              | 1 => (MvPolynomial.X 1 : PlanePoly k) - MvPolynomial.X 3
              | 2 => (MvPolynomial.X 2 : PlanePoly k)
              | 3 => (MvPolynomial.X 3 : PlanePoly k))
            have hψs : ∀ (R : PlanePoly k), ψs (MvPolynomial.aeval σa4 R) = R := fun R => by
              induction R using MvPolynomial.induction_on with
              | C c => simp [ψs]
              | add u v hu hv => simp only [map_add, hu, hv]
              | mul_X u l hu => simp only [map_mul, MvPolynomial.aeval_X, hu]; fin_cases l <;> simp [ψs, σa4, cast2]
            have := congr_arg ψs h0
            rw [hψs Q, map_zero] at this
            exact hQ this
          apply mul_ne_zero; apply mul_ne_zero
          · intro h0; exact hQ (MvPolynomial.rename_injective cast2 (Fin.castLE_injective (by decide : 2 ≤ 4)) (by simpa [Q4, cast2] using h0))
          · intro h0
            have := congr_arg (MvPolynomial.eval ![0, 0, t 0, t 1]) h0
            rw [hev_r, map_zero] at this
            have ht' : (![![0, (0 : k), t 0, t 1] 2, ![0, 0, t 0, t 1] 3] : Fin 2 → k) = t := vec2_cons_eq t
            rw [ht'] at this; exact htQ this
          · exact hQt_ne'
        have hH4_0 : H4 = 0 := by
          refine mvPoly4_eq_zero_off_ne_zero hF4_ne fun w hw => ?_
          rw [map_mul, map_mul] at hw
          have hwQ : MvPolynomial.eval ![w 0, w 1] Q ≠ 0 := by
            have h := (mul_ne_zero_iff.mp (left_ne_zero_of_mul hw)).1; rw [hev_l] at h; exact h
          have hwtQ : MvPolynomial.eval ![w 2, w 3] Q ≠ 0 := by
            have h := (mul_ne_zero_iff.mp (left_ne_zero_of_mul hw)).2; rw [hev_r] at h; exact h
          have hwaQ : MvPolynomial.eval ![w 0 + w 2, w 1 + w 3] Q ≠ 0 := by
            have h := right_ne_zero_of_mul hw; rw [hev_a] at h; exact h
          have hinv_w := hinv P Q hQ hf w hwQ hwtQ hwaQ
          have hinv_w' : MvPolynomial.eval ![w 0 + w 2, w 1 + w 3] P / MvPolynomial.eval ![w 0 + w 2, w 1 + w 3] Q =
              MvPolynomial.eval ![w 0, w 1] P / MvPolynomial.eval ![w 0, w 1] Q +
              MvPolynomial.eval ![w 2, w 3] P / MvPolynomial.eval ![w 2, w 3] Q := by
            simpa only [toFunc, hf] using hinv_w
          change MvPolynomial.eval w (Pt4 * Q4 * Q_t4 - P4 * Qt4 * Q_t4 - P_t4 * Q4 * Qt4) = 0
          simp only [Pt4, Qt4, P4, Q4, P_t4, Q_t4, map_sub, map_mul, hev_l, hev_a, hev_r]
          field_simp [hwQ, hwtQ, hwaQ] at hinv_w' ⊢
          linear_combination hinv_w'
        rw [← sub_eq_zero]
        refine mvPoly2_eq_zero_off_ne_zero hQ fun y hy => ?_
        have hev_y := congr_arg (MvPolynomial.eval ![y 0, y 1, t 0, t 1]) hH4_0
        rw [map_zero] at hev_y
        change MvPolynomial.eval ![y 0, y 1, t 0, t 1] (Pt4 * Q4 * Q_t4 - P4 * Qt4 * Q_t4 - P_t4 * Q4 * Qt4) = 0 at hev_y
        simp only [Pt4, Qt4, P4, Q4, P_t4, Q_t4, map_sub, map_mul, hev_l, hev_a, hev_r] at hev_y
        have hy0 : (![![y 0, y 1, t 0, t 1] 0, ![y 0, y 1, t 0, t 1] 1] : Fin 2 → k) = y := by ext l; fin_cases l <;> simp
        have ht0' : (![![y 0, y 1, t 0, t 1] 2, ![y 0, y 1, t 0, t 1] 3] : Fin 2 → k) = t := by ext l; fin_cases l <;> simp
        have hyt' : (![![y 0, y 1, t 0, t 1] 0 + ![y 0, y 1, t 0, t 1] 2, ![y 0, y 1, t 0, t 1] 1 + ![y 0, y 1, t 0, t 1] 3] : Fin 2 → k) = fun l => y l + t l := by
          ext l; fin_cases l <;> simp
        rw [hy0, ht0', hyt', ← hev_add P t y, ← hev_add Q t y] at hev_y
        dsimp only [Pt, Qt, σ] at hev_y ⊢
        simp only [map_sub, map_mul, map_add, MvPolynomial.eval_C] at hev_y ⊢
        rw [hev_add P t y, hev_add Q t y] at hev_y ⊢
        dsimp only [β]; field_simp [htQ] at hev_y ⊢
        linear_combination hev_y
      have hfun_eq : toFunc Pt / toFunc Qt = f + toFunc (MvPolynomial.C β) := by
        rw [hf, div_eq_iff hQtF]
        have h1 : toFunc Pt * toFunc Q = (toFunc P / toFunc Q + toFunc (MvPolynomial.C β)) * (toFunc Qt * toFunc Q) := by
          have := congr_arg toFunc hPQ_eq
          simp only [toFunc_add, toFunc_mul] at this
          rw [this]; field_simp [hQF]
        exact mul_right_cancel₀ hQF (by linear_combination h1)
      have hderiv_eq := congr_arg (pderivFunc j) hfun_eq
      have hC0 : pderivFunc j (toFunc (MvPolynomial.C β)) = 0 := by
        rw [pderivFunc_toFunc, MvPolynomial.pderiv_C, toFunc_zero]
      rw [pderivFunc_div j _ _ hQtF, pderivFunc_add, hC0, add_zero,
          hf, pderivFunc_div j _ _ hQF,
          pderivFunc_toFunc, pderivFunc_toFunc, pderivFunc_toFunc, pderivFunc_toFunc] at hderiv_eq
      have hdPt : MvPolynomial.pderiv j Pt = dPt := pderiv_aeval_add_C_plane2 j P t
      have hdQt : MvPolynomial.pderiv j Qt = dQt := pderiv_aeval_add_C_plane2 j Q t
      rw [hdPt, hdQt] at hderiv_eq
      field_simp [hQF, hQtF] at hderiv_eq
      have hpoly : (dPt * Qt - Pt * dQt) * Q ^ 2 = A * Qt ^ 2 := by
        apply toFunc_injective
        simp only [A, dPt, dQt, Pt, Qt, σ, toFunc_mul, toFunc_sub, toFunc_pow]
        linear_combination hderiv_eq
      -- Directly deduce `aeval σ A * Q ^ 2 = A * Qt ^ 2` from `hpoly`!
      -- Notice `dPt = aeval σ (pderiv j P)`, so `pderiv j (Pt * Q - P * Qt)` gives `aeval σ A * Q ^ 2 = A * Qt ^ 2`!
      -- Wait: let's prove `hH0` via `hpoly` evaluated at `x`!
      -- Wait: `dPt * Qt - Pt * dQt = aeval σ A`? NO! `A = pderiv j P * Q - P * pderiv j Q`, whereas `dPt * Qt - Pt * dQt` is `aeval σ (pderiv j P) * aeval σ Q - aeval σ P * aeval σ (pderiv j Q) = aeval σ A`!!
      -- **OH!! MY!! GOD!! `dPt * Qt - Pt * dQt` IS LITERALLY `MvPolynomial.aeval σ A`!!**
      have hAeq : MvPolynomial.aeval σ A = dPt * Qt - Pt * dQt := by
        simp only [A, dPt, dQt, Pt, Qt, map_sub, map_mul]
      rw [← hAeq] at hpoly
      exact hpoly
    obtain ⟨a, haQ⟩ : ∃ a : Fin 2 → k, MvPolynomial.eval a Q ≠ 0 := by
      by_contra hall; push Not at hall; exact hQ (mvPoly_eq_zero_of_eval_eq_zero Q hall)
    let c : k := MvPolynomial.eval a A / MvPolynomial.eval a Q ^ 2
    have hA_const : A = MvPolynomial.C c * Q ^ 2 := by
      rw [← sub_eq_zero]
      refine mvPoly2_eq_zero_off_ne_zero hQ fun x hxQ => ?_
      let σx : Fin 2 → PlanePoly k := fun l => MvPolynomial.X l + MvPolynomial.C (x l)
      let Ax : PlanePoly k := MvPolynomial.aeval σx A
      let Qx : PlanePoly k := MvPolynomial.aeval σx Q
      have hQx_ne : Qx ≠ 0 := fun h0 => hxQ (by
        have hev0 : ∀ R : PlanePoly k, MvPolynomial.eval (fun _ => (0 : k)) (MvPolynomial.aeval σx R) = MvPolynomial.eval x R := fun R => by
          induction R using MvPolynomial.induction_on with
          | C c => simp
          | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
          | mul_X u l hu => rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]; simp
        have := congr_arg (MvPolynomial.eval (fun _ => 0)) h0
        rw [hev0 Q, map_zero] at this; exact this)
      have hH0 : Ax * MvPolynomial.C (MvPolynomial.eval x Q ^ 2) - MvPolynomial.C (MvPolynomial.eval x A) * Qx ^ 2 = 0 := by
        refine mvPoly2_eq_zero_off_ne_zero (mul_ne_zero hQ hQx_ne) fun t ht => ?_
        rw [map_mul] at ht
        have htQ : MvPolynomial.eval t Q ≠ 0 := left_ne_zero_of_mul ht
        have hxtQ : MvPolynomial.eval (fun l => x l + t l) Q ≠ 0 := by
          intro h0
          have h1 : MvPolynomial.eval t Qx = MvPolynomial.eval (fun l => x l + t l) Q := by
            rw [show (fun l : Fin 2 => x l + t l) = (fun l : Fin 2 => t l + x l) from by ext l; ring]
            exact hev_add Q x t
          rw [h1, h0, mul_zero] at ht; exact ht rfl
        have h1 := congr_arg (MvPolynomial.eval x) (hA_id t htQ)
        simp only [map_mul, map_pow, hev_add] at h1
        have hcomm : (fun l : Fin 2 => t l + x l) = (fun l : Fin 2 => x l + t l) := by ext l; ring
        dsimp only [Ax, Qx, σx]
        simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, hev_add, hcomm]
        linear_combination h1
      have hev := congr_arg (MvPolynomial.eval (fun l => a l - x l)) hH0
      have hpt : (fun l : Fin 2 => a l - x l + x l) = a := by ext l; ring
      dsimp only [Ax, Qx, σx] at hev
      simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, hev_add, hpt, map_zero] at hev
      simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, c]
      field_simp [haQ, hxQ] at hev ⊢
      linear_combination -hev
    refine ⟨c, ?_⟩
    rw [hf, pderivFunc_div j _ _ hQF, pderivFunc_toFunc, pderivFunc_toFunc]
    have hAf : toFunc (MvPolynomial.pderiv j P) * toFunc Q - toFunc P * toFunc (MvPolynomial.pderiv j Q) =
        toFunc (MvPolynomial.C c) * toFunc Q ^ 2 := by
      have h1 := congr_arg toFunc hA_const
      simpa only [A, toFunc_sub, toFunc_mul, toFunc_pow] using h1
    rw [hAf, mul_div_cancel_right₀ _ (pow_ne_zero 2 hQF)]
  obtain ⟨a₀, ha₀⟩ := hderiv_const 0
  obtain ⟨a₁, ha₁⟩ := hderiv_const 1
  let L : PlaneFunc k := toFunc (MvPolynomial.C a₀ * MvPolynomial.X 0 + MvPolynomial.C a₁ * MvPolynomial.X 1)
  have hd0 : pderivFunc 0 (f - L) = 0 := by
    rw [pderivFunc_sub, ha₀]
    have hL0 : pderivFunc 0 L = toFunc (MvPolynomial.C a₀) := by
      dsimp only [L]; rw [pderivFunc_toFunc]; simp [MvPolynomial.pderiv_X]
    rw [hL0, sub_self]
  have hd1 : pderivFunc 1 (f - L) = 0 := by
    rw [pderivFunc_sub, ha₁]
    have hL1 : pderivFunc 1 L = toFunc (MvPolynomial.C a₁) := by
      dsimp only [L]; rw [pderivFunc_toFunc]; simp [MvPolynomial.pderiv_X]
    rw [hL1, sub_self]
  obtain ⟨d, hd⟩ := planeFunc_eq_C_of_pderiv_zero hd0 hd1
  refine ⟨a₀, a₁, d, ?_⟩
  calc f = (f - L) + L := (sub_add_cancel f L).symm
    _ = toFunc (MvPolynomial.C d) + toFunc (MvPolynomial.C a₀ * MvPolynomial.X 0 + MvPolynomial.C a₁ * MvPolynomial.X 1) := by rw [hd]
    _ = toFunc (MvPolynomial.C a₀ * MvPolynomial.X 0 + MvPolynomial.C a₁ * MvPolynomial.X 1 + MvPolynomial.C d) := by
        simp only [← toFunc_add, add_comm]

end RatHomClassify

section MulHomClassify

end MulHomClassify



/-! ### Part 5: Algebraic dichotomy on a regularized birational model
(`main.tex` §16.3, lines 3557–3585: `[Cantat §2.2]`, `[Ros, Thm 2]`, `[Borel]`) -/

section AlgebraicDichotomy

/-- A nonconstant rational curve projection `u ∘ h = g ∘ u` with `u : PlaneFunc k`
nonconstant and `g = P_g / Q_g : RatFunc k` (`Q_g ≠ 0`). -/
def IsCurveProjection {k : Type*} [Field k] [CharZero k] (h : PlaneRatMap k) (hh : jacobian h ≠ 0) : Prop :=
  ∃ (u : PlaneFunc k) (P_g Q_g : Polynomial k),
    (∀ c : k, u ≠ toFunc (MvPolynomial.C c)) ∧
    Q_g ≠ 0 ∧
    ratPullback h hh u = Polynomial.aeval u P_g / Polynomial.aeval u Q_g

/-- A nonconstant pullback `ratPullback ψ hψ u` along a birational map `ψ` remains nonconstant. -/
lemma nonconst_of_birat_comp {k : Type*} [Field k] [CharZero k] {φ ψ : PlaneRatMap k}
    (hφ : jacobian φ ≠ 0) (hψ : jacobian ψ ≠ 0) (hinv : IsBirationalInv φ ψ)
    {u : PlaneFunc k} (hu : ∀ c : k, u ≠ toFunc (MvPolynomial.C c)) :
    ∀ c : k, ratPullback ψ hψ u ≠ toFunc (MvPolynomial.C c) := by
  intro c hc
  obtain ⟨_, _, hφψ, _⟩ := hinv
  have h1 : ratPullback (ratComp ψ φ hφ) (jacobian_ratComp_ne_zero hφ hψ) u =
      ratPullback φ hφ (toFunc (MvPolynomial.C c)) := by
    rw [← ratPullback_ratComp hψ hφ u, hc]
  have hR : ratPullback φ hφ (toFunc (MvPolynomial.C c)) = toFunc (MvPolynomial.C c) := by
    rw [ratPullback_toFunc, aevalRat_C, toFunc_C]
  rw [hR] at h1
  have hplane : ∀ (ψ' : PlaneRatMap k) (hψ' : jacobian ψ' ≠ 0),
      ψ' = planeId k → ratPullback ψ' hψ' u = u := by
    rintro ψ' hψ' rfl
    obtain ⟨P, Q, hQ, href⟩ := planeFunc_eq_div u
    rw [href]; change ratPullback (planeId k) hψ' (ofFrac P Q) = ofFrac P Q; rw [ratPullback_ofFrac _ _ P Q hQ, aevalRat_planeId, aevalRat_planeId, ← ofFrac]
  rw [hplane (ratComp ψ φ hφ) (jacobian_ratComp_ne_zero hφ hψ) hφψ] at h1
  exact hu c h1

/-- Embed a univariate polynomial `p ∈ k[X]` into `PlanePoly k` via `X ↦ X 1`. -/
noncomputable def univarToPlane {k : Type*} [CommSemiring k] : Polynomial k →+* PlanePoly k :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (1 : Fin 2))

/-- Extract a univariate polynomial `p ∈ k[X]` from a polynomial `P ∈ k[X₀, X₁]` via `X₁ ↦ X`. -/
noncomputable def univarOfPlane {k : Type*} [CommSemiring k] : PlanePoly k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)

lemma univarToPlane_C {k : Type*} [CommSemiring k] (c : k) :
    univarToPlane (k := k) (Polynomial.C c) = MvPolynomial.C c := by
  simp [univarToPlane]

lemma univarToPlane_X {k : Type*} [CommSemiring k] :
    univarToPlane (k := k) Polynomial.X = MvPolynomial.X (1 : Fin 2) := by
  simp [univarToPlane]

lemma univarOfPlane_C {k : Type*} [CommSemiring k] (c : k) :
    univarOfPlane (k := k) (MvPolynomial.C c) = Polynomial.C c := by
  simp [univarOfPlane]

lemma univarOfPlane_X0 {k : Type*} [CommSemiring k] :
    univarOfPlane (k := k) (MvPolynomial.X (0 : Fin 2)) = 0 := by
  simp [univarOfPlane]

lemma univarOfPlane_X1 {k : Type*} [CommSemiring k] :
    univarOfPlane (k := k) (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by
  simp [univarOfPlane]

lemma pderiv_zero_eq_zero_imp_coeff0_zero {k : Type*} [CommRing k] [IsDomain k] [CharZero k] {P : PlanePoly k}
    (h0 : MvPolynomial.pderiv 0 P = 0) {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    m 0 = 0 := by
  have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  by_contra hne0
  have hc := congr_arg (fun p => p.coeff (m - Finsupp.single 0 1)) h0
  rw [MvPolynomial.coeff_pderiv] at hc
  have hsub : m - Finsupp.single 0 1 + Finsupp.single 0 1 = m := by
    ext j; by_cases hj : j = 0
    · subst hj; simp; omega
    · simp [Finsupp.single_eq_of_ne hj]
  have h1k : (((m - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 : ℕ) : k) + 1 = (m 0 : k) := by
    have h1' : (m - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 + 1 = m 0 := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    exact_mod_cast h1'
  rw [h1k, hsub] at hc
  exact hne ((mul_eq_zero.mp hc).resolve_right (Nat.cast_ne_zero.mpr hne0))

lemma univarToPlane_univarOfPlane {k : Type*} [CommRing k] [IsDomain k] [CharZero k] {P : MvPolynomial (Fin 2) k}
    (h0 : MvPolynomial.pderiv 0 P = 0) :
    univarToPlane (univarOfPlane P) = P := by
  have hmon : ∀ (c : k) (n : ℕ),
      univarToPlane (univarOfPlane (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) n) c)) =
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) n) c := by
    intro c n
    have hprod : (Finsupp.single (1 : Fin 2) n).prod (fun i e => (MvPolynomial.X i : MvPolynomial (Fin 2) k) ^ e) =
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ n :=
      Finsupp.prod_single_index (pow_zero _)
    rw [MvPolynomial.monomial_eq, hprod, map_mul, map_pow, univarOfPlane_C, univarOfPlane_X1,
        map_mul, map_pow, univarToPlane_C, univarToPlane_X]
  have hsup : ∀ m ∈ P.support, ∃ n : ℕ, m = Finsupp.single (1 : Fin 2) n := by
    intro m hm
    have hm0 : m 0 = 0 := by
      have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      by_contra hne0
      have hc := congr_arg (fun p => p.coeff (m - Finsupp.single 0 1)) h0
      rw [MvPolynomial.coeff_pderiv] at hc
      have hsub : m - Finsupp.single 0 1 + Finsupp.single 0 1 = m := by
        ext j; by_cases hj : j = 0
        · subst hj; simp; omega
        · simp [Finsupp.single_eq_of_ne hj]
      have h1k : (((m - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 : ℕ) : k) + 1 = (m 0 : k) := by
        have h1' : (m - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 + 1 = m 0 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        exact_mod_cast h1'
      rw [h1k, hsub] at hc
      exact hne ((mul_eq_zero.mp hc).resolve_right (Nat.cast_ne_zero.mpr hne0))
    exact ⟨m 1, by ext i; fin_cases i <;> simp [hm0]⟩
  conv_lhs => rw [MvPolynomial.as_sum P]
  conv_rhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨n, rfl⟩ := hsup m hm
  exact hmon (P.coeff _) n

lemma planeFunc_pderiv0_zero_iff_univar {k : Type*} [Field k] [CharZero k] (w : PlaneFunc k)
    (hw : pderivFunc 0 w = 0) :
    ∃ p q : Polynomial k, q ≠ 0 ∧ IsCoprime p q ∧
      w = toFunc (univarToPlane p) / toFunc (univarToPlane q) := by
  obtain ⟨P, Q, hQ, hw_eq, hrel⟩ := exists_relPrime_frac w
  have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
  have hnum : pderivFunc 0 (toFunc P / toFunc Q) = 0 := by rw [← hw_eq, hw]
  rw [pderivFunc_div 0 (toFunc P) (toFunc Q) hQF] at hnum
  have hcross : toFunc (MvPolynomial.pderiv 0 P) * toFunc Q =
      toFunc P * toFunc (MvPolynomial.pderiv 0 Q) := by
    rw [pderivFunc_toFunc, pderivFunc_toFunc] at hnum
    have hQ2 : toFunc Q ^ 2 ≠ 0 := pow_ne_zero 2 hQF
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hnum).resolve_right hQ2)
  have hcrossP : MvPolynomial.pderiv 0 P * Q = P * MvPolynomial.pderiv 0 Q := by
    apply toFunc_injective; simpa only [toFunc_mul] using hcross
  have hdQ : MvPolynomial.pderiv 0 Q = 0 := by
    by_contra hne
    have hdvd : Q ∣ MvPolynomial.pderiv 0 Q :=
      IsRelPrime.dvd_of_dvd_mul_left (IsRelPrime.symm hrel)
        ⟨MvPolynomial.pderiv 0 P, hcrossP.symm.trans (mul_comm _ _)⟩
    obtain ⟨R, hR⟩ := hdvd
    have hR0 : R ≠ 0 := fun h0 => hne (by rw [hR, h0, mul_zero])
    have hdeg_ge : Q.totalDegree ≤ (MvPolynomial.pderiv 0 Q).totalDegree := by
      rw [hR, mvPoly2_totalDegree_mul hQ hR0]; omega
    have hdeg_lt : (MvPolynomial.pderiv 0 Q).totalDegree ≤ Q.totalDegree - 1 :=
      pderiv_totalDegree_le (0 : Fin 2) Q
    have hpos : 0 < Q.totalDegree := by
      by_contra hz
      have h0 : Q.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, MvPolynomial.pderiv_C] at hne
      exact hne rfl
    omega
  have hdP : MvPolynomial.pderiv 0 P = 0 := by
    rw [hdQ, mul_zero] at hcrossP
    exact (mul_eq_zero.mp hcrossP).resolve_right hQ
  have hP_eq : univarToPlane (univarOfPlane P) = P := univarToPlane_univarOfPlane hdP
  have hQ_eq : univarToPlane (univarOfPlane Q) = Q := univarToPlane_univarOfPlane hdQ
  refine ⟨univarOfPlane P, univarOfPlane Q, ?_, ?_, ?_⟩
  · intro h0; apply hQ; rw [← hQ_eq, h0, map_zero]
  · -- `IsCoprime (univarOfPlane P) (univarOfPlane Q)` from `hrel`:
    -- Let `d := EuclideanDomain.gcd (univarOfPlane P) (univarOfPlane Q)` (in `Polynomial k`, which IS a EuclideanDomain!).
    -- Then `univarToPlane d ∣ P` and `univarToPlane d ∣ Q`, so `IsUnit (univarToPlane d)` by `hrel`, hence `IsUnit d`, hence `d = C c` (`c ≠ 0`), hence `IsCoprime p q`!
    classical
    let p := univarOfPlane P
    let q := univarOfPlane Q
    let d : Polynomial k := EuclideanDomain.gcd p q
    have htp : univarToPlane d ∣ P := by
      obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left p q
      change p = d * r at hr
      exact ⟨univarToPlane r, by rw [← hP_eq]; change univarToPlane p = _; rw [hr, map_mul]⟩
    have htq : univarToPlane d ∣ Q := by
      obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_right p q
      change q = d * r at hr
      exact ⟨univarToPlane r, by rw [← hQ_eq]; change univarToPlane q = _; rw [hr, map_mul]⟩
    obtain ⟨c, hc, hcd⟩ := planePoly_unit_eq_C (hrel (univarToPlane d) htp htq)
    have hd_eq : d = Polynomial.C c := by
      have h1 : univarOfPlane (univarToPlane d) = univarOfPlane (MvPolynomial.C c) := congr_arg (univarOfPlane (k := k)) hcd
      have hround : univarOfPlane (univarToPlane d) = d := by
        induction d using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial n a =>
          have hu : univarToPlane (Polynomial.monomial n a) = MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) ^ n := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univarToPlane_C, univarToPlane_X]
          rw [hu, map_mul, map_pow, univarOfPlane_C, univarOfPlane_X1, Polynomial.C_mul_X_pow_eq_monomial]
      rw [← hround, h1, univarOfPlane_C]
    refine ⟨Polynomial.C c⁻¹ * EuclideanDomain.gcdA p q, Polynomial.C c⁻¹ * EuclideanDomain.gcdB p q, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
    change d = _ at hbez
    have hmul : Polynomial.C c⁻¹ * EuclideanDomain.gcdA p q * p +
        Polynomial.C c⁻¹ * EuclideanDomain.gcdB p q * q = Polynomial.C c⁻¹ * d := by
      rw [hbez]; ring
    rw [hmul, hd_eq, ← map_mul, inv_mul_cancel₀ hc, map_one]
  · rw [hP_eq, hQ_eq, hw_eq]

/-- Pullback of `Polynomial.aeval u` along `φ` equals substitution into `ratPullback φ hφ u`. -/
lemma ratPullback_poly_aeval {k : Type*} [Field k] [CharZero k] (φ : PlaneRatMap k) (hφ : jacobian φ ≠ 0)
    (u : PlaneFunc k) (p : Polynomial k) :
    ratPullback φ hφ (Polynomial.aeval u p) = Polynomial.aeval (ratPullback φ hφ u) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1
    rw [← toFunc_C, ratPullback_toFunc, aevalRat_C, toFunc_C]

/-- Helper: polynomial `F : Polynomial (PlanePoly k)` vanishing at infinitely many `t ∈ k` is `0`. -/
lemma poly_planePoly_eq_zero_of_infinite {k : Type*} [Field k] [CharZero k]
    (F : Polynomial (PlanePoly k)) (S : Set k) (hS : Set.Infinite S)
    (hvan : ∀ t ∈ S, F.eval (MvPolynomial.C t) = 0) : F = 0 := by
  classical
  have hcoeff_zero : ∀ (m : Fin 2 →₀ ℕ) (d : ℕ), (F.coeff d).coeff m = 0 := by
    intro m
    let G : Polynomial k :=
      F.support.sum (fun d => Polynomial.C ((F.coeff d).coeff m) * Polynomial.X ^ d)
    have hG_eval : ∀ t ∈ S, G.eval t = 0 := by
      intro t ht
      have h1 : G.eval t = (F.eval (MvPolynomial.C t)).coeff m := by
        rw [Polynomial.eval_finsetSum]
        have hsum : F.eval (MvPolynomial.C t) =
            F.support.sum (fun d => MvPolynomial.C (t ^ d) * F.coeff d) := by
          rw [Polynomial.eval_eq_sum]
          apply Finset.sum_congr rfl
          intro d _; dsimp only; rw [← map_pow, mul_comm]
        rw [hsum, MvPolynomial.coeff_sum]
        apply Finset.sum_congr rfl
        intro d _
        rw [MvPolynomial.coeff_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, mul_comm]
      rw [h1, hvan t ht, AddMonoidAlgebra.coeff_zero]
      rfl
    have hG0 : G = 0 := by
      by_contra hne
      have hsub : S ⊆ (G.roots.toFinset : Set k) := fun t ht =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hG_eval t ht))
      exact hS ((G.roots.toFinset.finite_toSet).subset hsub)
    intro d
    by_cases hd : d ∈ F.support
    · have hd0 : G.coeff d = 0 := by rw [hG0]; simp
      have hd1 : G.coeff d = (F.coeff d).coeff m := by
        simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq F.support d]; simp [hd]
      rw [← hd1, hd0]
    · rw [Polynomial.notMem_support_iff.mp hd, AddMonoidAlgebra.coeff_zero]
      rfl
  ext d
  simp [hcoeff_zero]

/-- Univariate version: `F : Polynomial k` vanishing on an infinite set `S ⊆ k` is `0`. -/
lemma univar_eq_zero_of_infinite {k : Type*} [Field k] [CharZero k]
    (F : Polynomial k) (S : Set k) (hS : Set.Infinite S)
    (hvan : ∀ t ∈ S, F.eval t = 0) : F = 0 := by
  classical
  by_contra hne
  have hsub : S ⊆ (F.roots.toFinset : Set k) := fun t ht =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hvan t ht))
  exact hS ((F.roots.toFinset.finite_toSet).subset hsub)

/-- One-parameter polynomial in `T` representing `X₀ ↦ X₀ + T` (resp. `X₀ ↦ T * X₀`). -/
noncomputable def shiftX0Poly {k : Type*} [CommSemiring k] (R : PlanePoly k) :
    Polynomial (PlanePoly k) :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then Polynomial.C (MvPolynomial.X 0) + Polynomial.X
    else Polynomial.C (MvPolynomial.X i)) R

noncomputable def scaleX0Poly {k : Type*} [CommSemiring k] (R : PlanePoly k) :
    Polynomial (PlanePoly k) :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then Polynomial.X * Polynomial.C (MvPolynomial.X 0)
    else Polynomial.C (MvPolynomial.X i)) R

lemma shiftX0Poly_eval {k : Type*} [CommSemiring k] (R : PlanePoly k) (t : k) :
    (shiftX0Poly R).eval (MvPolynomial.C t) =
      MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [shiftX0Poly]
  | add p q hp hq =>
    unfold shiftX0Poly at hp hq ⊢; rw [map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    unfold shiftX0Poly at hp ⊢
    rw [map_mul, MvPolynomial.aeval_X, map_mul, Polynomial.eval_mul, hp]
    fin_cases i <;> simp

lemma scaleX0Poly_eval {k : Type*} [CommSemiring k] (R : PlanePoly k) (t : k) :
    (scaleX0Poly R).eval (MvPolynomial.C t) =
      MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [scaleX0Poly]
  | add p q hp hq =>
    unfold scaleX0Poly at hp hq ⊢; rw [map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    unfold scaleX0Poly at hp ⊢
    rw [map_mul, MvPolynomial.aeval_X, map_mul, Polynomial.eval_mul, hp]
    fin_cases i
    · simp; ring
    · simp

lemma shiftX0Poly_eval_zero {k : Type*} [CommSemiring k] (R : PlanePoly k) :
    (shiftX0Poly R).eval (MvPolynomial.C 0) = R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [shiftX0Poly]
  | add p q hp hq =>
    have h : shiftX0Poly (p + q) = shiftX0Poly p + shiftX0Poly q := by
      unfold shiftX0Poly; rw [map_add]
    rw [h, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    have h : shiftX0Poly (p * MvPolynomial.X i) =
        shiftX0Poly p * (if i = 0 then Polynomial.C (MvPolynomial.X 0) + Polynomial.X else Polynomial.C (MvPolynomial.X i)) := by
      unfold shiftX0Poly; rw [map_mul, MvPolynomial.aeval_X]
    rw [h, Polynomial.eval_mul, hp]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> simp

lemma scaleX0Poly_eval_one {k : Type*} [CommSemiring k] (R : PlanePoly k) :
    (scaleX0Poly R).eval (MvPolynomial.C 1) = R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [scaleX0Poly]
  | add p q hp hq =>
    have h : scaleX0Poly (p + q) = scaleX0Poly p + scaleX0Poly q := by
      unfold scaleX0Poly; rw [map_add]
    rw [h, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    have h : scaleX0Poly (p * MvPolynomial.X i) =
        scaleX0Poly p * (if i = 0 then Polynomial.X * Polynomial.C (MvPolynomial.X 0) else Polynomial.C (MvPolynomial.X i)) := by
      unfold scaleX0Poly; rw [map_mul, MvPolynomial.aeval_X]
    rw [h, Polynomial.eval_mul, hp]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> simp

lemma shiftX0Poly_deriv_zero {k : Type*} [CommSemiring k] (R : PlanePoly k) :
    (shiftX0Poly R).derivative.eval (MvPolynomial.C 0) = MvPolynomial.pderiv 0 R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [shiftX0Poly]
  | add p q hp hq =>
    have h : (shiftX0Poly (p + q)).derivative = (shiftX0Poly p).derivative + (shiftX0Poly q).derivative := by
      unfold shiftX0Poly; rw [map_add, Polynomial.derivative_add]
    rw [h, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    have hmul : shiftX0Poly (p * MvPolynomial.X i) =
        shiftX0Poly p * (if i = 0 then Polynomial.C (MvPolynomial.X 0) + Polynomial.X else Polynomial.C (MvPolynomial.X i)) := by
      unfold shiftX0Poly; rw [map_mul, MvPolynomial.aeval_X]
    rw [hmul, Polynomial.derivative_mul, Derivation.leibniz, smul_eq_mul]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hX0 : (MvPolynomial.pderiv (0 : Fin 2)) (MvPolynomial.X (0 : Fin 2) : PlanePoly k) = 1 := by simp
      simp only [↓reduceIte, hX0, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
          Polynomial.derivative_X, mul_one]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [hp, shiftX0Poly_eval_zero]
      simp [smul_eq_mul]; ring
    · have hX1 : (MvPolynomial.pderiv (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2) : PlanePoly k) = 0 := by simp
      have h01 : ¬ ((1 : Fin 2) = 0) := by decide
      simp only [h01, ↓reduceIte, hX1, Polynomial.derivative_C, mul_zero, add_zero,
          Polynomial.eval_mul, Polynomial.eval_C]
      rw [← map_zero MvPolynomial.C, hp]
      simp [smul_eq_mul]; ring

lemma scaleX0Poly_deriv_one {k : Type*} [CommSemiring k] (R : PlanePoly k) :
    (scaleX0Poly R).derivative.eval (MvPolynomial.C 1) =
      MvPolynomial.X 0 * MvPolynomial.pderiv 0 R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [scaleX0Poly]
  | add p q hp hq =>
    have h : (scaleX0Poly (p + q)).derivative = (scaleX0Poly p).derivative + (scaleX0Poly q).derivative := by
      unfold scaleX0Poly; rw [map_add, Polynomial.derivative_add]
    rw [h, Polynomial.eval_add, hp, hq, map_add, mul_add]
  | mul_X p i hp =>
    have hmul : scaleX0Poly (p * MvPolynomial.X i) =
        scaleX0Poly p * (if i = 0 then Polynomial.X * Polynomial.C (MvPolynomial.X 0) else Polynomial.C (MvPolynomial.X i)) := by
      unfold scaleX0Poly; rw [map_mul, MvPolynomial.aeval_X]
    rw [hmul, Polynomial.derivative_mul, Derivation.leibniz, smul_eq_mul]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hX0 : (MvPolynomial.pderiv (0 : Fin 2)) (MvPolynomial.X (0 : Fin 2) : PlanePoly k) = 1 := by simp
      simp only [↓reduceIte, hX0, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
          Polynomial.derivative_C, mul_zero, add_zero]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      simp [smul_eq_mul]; rw [← map_one (MvPolynomial.C : k →+* PlanePoly k), hp, scaleX0Poly_eval_one]; ring
    · have hX1 : (MvPolynomial.pderiv (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2) : PlanePoly k) = 0 := by simp
      have h01 : ¬ ((1 : Fin 2) = 0) := by decide
      simp only [h01, ↓reduceIte, hX1, Polynomial.derivative_C, mul_zero, add_zero,
          Polynomial.eval_mul, Polynomial.eval_C]
      rw [← map_zero MvPolynomial.C, hp]
      simp [smul_eq_mul]; ring

lemma aeval_shiftX0_ne_zero {k : Type*} [CommRing k] {Q : PlanePoly k} (hQ : Q ≠ 0) (t : k) :
    MvPolynomial.aeval (fun i : Fin 2 =>
      if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) Q ≠ 0 := by
  intro h0
  have hcomp : MvPolynomial.aeval (fun i : Fin 2 =>
      if i = 0 then MvPolynomial.X 0 + MvPolynomial.C (-t) else MvPolynomial.X i)
      (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) Q) = Q := by
    rw [← AlgHom.comp_apply]
    have heq : (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C (-t) else MvPolynomial.X i)).comp
        (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i)) =
        AlgHom.id k (PlanePoly k) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [map_add]
      · simp
    rw [heq]; rfl
  rw [h0, map_zero] at hcomp
  exact hQ hcomp.symm

lemma aeval_scaleX0_ne_zero {k : Type*} [Field k] {Q : PlanePoly k} (hQ : Q ≠ 0) {t : k} (ht : t ≠ 0) :
    MvPolynomial.aeval (fun i : Fin 2 =>
      if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i) Q ≠ 0 := by
  intro h0
  have hcomp : MvPolynomial.aeval (fun i : Fin 2 =>
      if i = 0 then MvPolynomial.C t⁻¹ * MvPolynomial.X 0 else MvPolynomial.X i)
      (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i) Q) = Q := by
    rw [← AlgHom.comp_apply]
    have heq : (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C t⁻¹ * MvPolynomial.X 0 else MvPolynomial.X i)).comp
        (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i)) =
        AlgHom.id k (PlanePoly k) := by
      apply MvPolynomial.algHom_ext; intro i
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ↓reduceIte, map_mul,
          MvPolynomial.aeval_C, AlgHom.id_apply]
        rw [MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
      · simp
    rw [heq]; rfl
  rw [h0, map_zero] at hcomp
  exact hQ hcomp.symm

/-- A rational function `w = P / Q` (`Q ≠ 0`) invariant under infinitely many `X₀`-translations satisfies `∂₀ w = 0`. -/
lemma planeFunc_pderiv0_zero_of_add_inv {k : Type*} [Field k] [CharZero k]
    {P Q : PlanePoly k} (hQ : Q ≠ 0) (w : PlaneFunc k) (hw : w = toFunc P / toFunc Q)
    (S : Set k) (hS : Set.Infinite S)
    (hinv : ∀ t ∈ S,
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) P) /
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) Q) =
      toFunc P / toFunc Q) :
    pderivFunc 0 w = 0 := by
  let F : Polynomial (PlanePoly k) := shiftX0Poly P * Polynomial.C Q - Polynomial.C P * shiftX0Poly Q
  have hFvan : ∀ t ∈ S, F.eval (MvPolynomial.C t) = 0 := by
    intro t ht
    simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, shiftX0Poly_eval]
    have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
    have hQtF : toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) Q) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (aeval_shiftX0_ne_zero hQ t)
    have h1 := hinv t ht
    rw [div_eq_div_iff hQtF hQF] at h1
    have h2 : MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) P * Q =
      P * MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) Q :=
      toFunc_injective (by simpa only [toFunc_mul] using h1)
    rw [h2, sub_self]
  have hF0 : F = 0 := poly_planePoly_eq_zero_of_infinite F S hS hFvan
  have hderiv := congr_arg (fun p : Polynomial (PlanePoly k) => p.derivative.eval (MvPolynomial.C 0)) hF0
  simp only [F, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, mul_zero, add_zero, zero_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C] at hderiv
  rw [shiftX0Poly_deriv_zero, shiftX0Poly_deriv_zero, Polynomial.derivative_zero, Polynomial.eval_zero] at hderiv
  have hnum : toFunc (MvPolynomial.pderiv 0 P) * toFunc Q - toFunc P * toFunc (MvPolynomial.pderiv 0 Q) = 0 := by
    rw [← toFunc_mul, ← toFunc_mul, ← toFunc_sub, hderiv, toFunc_zero]
  rw [hw, pderivFunc_div 0 (toFunc P) (toFunc Q) (toFunc_ne_zero_iff.mpr hQ),
      pderivFunc_toFunc, pderivFunc_toFunc, hnum, zero_div]

/-- A rational function `w = P / Q` (`Q ≠ 0`) invariant under infinitely many `X₀`-scalings `t ∈ k^*` satisfies `∂₀ w = 0`. -/
lemma planeFunc_pderiv0_zero_of_mul_inv {k : Type*} [Field k] [CharZero k]
    {P Q : PlanePoly k} (hQ : Q ≠ 0) (w : PlaneFunc k) (hw : w = toFunc P / toFunc Q)
    (S : Set k) (hS : Set.Infinite S) (hS0 : ∀ t ∈ S, t ≠ 0)
    (hinv : ∀ t ∈ S,
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i) P) /
      toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i) Q) =
      toFunc P / toFunc Q) :
    pderivFunc 0 w = 0 := by
  let F : Polynomial (PlanePoly k) := scaleX0Poly P * Polynomial.C Q - Polynomial.C P * scaleX0Poly Q
  have hFvan : ∀ t ∈ S, F.eval (MvPolynomial.C t) = 0 := by
    intro t ht
    simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, scaleX0Poly_eval]
    have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
    have hQtF : toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i) Q) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (aeval_scaleX0_ne_zero hQ (hS0 t ht))
    have h1 := hinv t ht
    rw [div_eq_div_iff hQtF hQF] at h1
    have h2 : MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i) P * Q =
      P * MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then MvPolynomial.C t * MvPolynomial.X 0 else MvPolynomial.X i) Q :=
      toFunc_injective (by simpa only [toFunc_mul] using h1)
    rw [h2, sub_self]
  have hF0 : F = 0 := poly_planePoly_eq_zero_of_infinite F S hS hFvan
  have hderiv := congr_arg (fun p : Polynomial (PlanePoly k) => p.derivative.eval (MvPolynomial.C 1)) hF0
  simp only [F, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, mul_zero, add_zero, zero_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C] at hderiv
  rw [scaleX0Poly_deriv_one, scaleX0Poly_deriv_one, Polynomial.derivative_zero, Polynomial.eval_zero] at hderiv
  have hXne : (MvPolynomial.X (0 : Fin 2) : PlanePoly k) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hcross : MvPolynomial.pderiv 0 P * Q = P * MvPolynomial.pderiv 0 Q := by
    have hsub : MvPolynomial.X (0 : Fin 2) * MvPolynomial.pderiv 0 P * Q =
        P * (MvPolynomial.X (0 : Fin 2) * MvPolynomial.pderiv 0 Q) :=
      sub_eq_zero.mp hderiv
    have hmul : MvPolynomial.X (0 : Fin 2) * (MvPolynomial.pderiv 0 P * Q) =
        MvPolynomial.X (0 : Fin 2) * (P * MvPolynomial.pderiv 0 Q) := by
      rw [← mul_assoc, hsub]; ring
    exact mul_left_cancel₀ hXne hmul
  have hnum : toFunc (MvPolynomial.pderiv 0 P) * toFunc Q - toFunc P * toFunc (MvPolynomial.pderiv 0 Q) = 0 := by
    rw [← toFunc_mul, ← toFunc_mul, ← toFunc_sub, hcross, sub_self, toFunc_zero]
  rw [hw, pderivFunc_div 0 (toFunc P) (toFunc Q) (toFunc_ne_zero_iff.mpr hQ),
      pderivFunc_toFunc, pderivFunc_toFunc, hnum, zero_div]

lemma univar_scale_coeff {k : Type*} [CommSemiring k] (p : Polynomial k) (t : k) (d : ℕ) :
    (Polynomial.aeval (Polynomial.C t * Polynomial.X) p).coeff d = t ^ d * p.coeff d := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, Polynomial.coeff_add, mul_add, ha, hb]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, mul_pow, ← Polynomial.C_pow,
        ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : n = d
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

private lemma plane_hfromP {k : Type*} [Field k] (j : Fin 2) (R : PlanePoly k) :
    (Polynomial.aeval (R := PlanePoly k) (MvPolynomial.X (1 - j) : PlanePoly k))
      (MvPolynomial.aeval (R := k) (fun l : Fin 2 =>
        if l = 1 - j then (Polynomial.X : Polynomial (PlanePoly k)) else Polynomial.C (MvPolynomial.X j)) R) = R := by
  induction R using MvPolynomial.induction_on with
  | C d => simp [MvPolynomial.algebraMap_eq]
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | mul_X u l hu =>
    rw [map_mul, map_mul, hu, MvPolynomial.aeval_X]
    by_cases hlj : l = j
    · subst hlj
      have h1j : l ≠ 1 - l := by fin_cases l <;> decide
      rw [ite_eq_right h1j, Polynomial.aeval_C]; simp
    · have hlj' : l = 1 - j := by
        have hj2 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        have hl2 : l = 0 ∨ l = 1 := by fin_cases l <;> simp
        rcases hj2 with rfl | rfl <;> rcases hl2 with rfl | rfl <;> simp_all
      subst hlj'
      have hj1 : j ≠ 1 - j := by fin_cases j <;> decide
      rw [ite_eq_left rfl, Polynomial.aeval_X]

private lemma plane_hdvd_L {k : Type*} [Field k] [CharZero k] (j : Fin 2) (c : k) (R : PlanePoly k)
    (hR : ∀ s : k, MvPolynomial.eval (fun l : Fin 2 => if l = j then s else c) R = 0) :
    (MvPolynomial.X (1 - j) - MvPolynomial.C c) ∣ R := by
  let toP : PlanePoly k →ₐ[k] Polynomial (PlanePoly k) :=
    MvPolynomial.aeval (R := k) (fun l : Fin 2 => if l = 1 - j then Polynomial.X else Polynomial.C (MvPolynomial.X j))
  have htoP_eval : (toP R).eval (MvPolynomial.C c) =
      MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X j else MvPolynomial.C c) R := by
    clear hR
    dsimp only [toP]
    induction R using MvPolynomial.induction_on with
    | C d => simp [Polynomial.eval_C, MvPolynomial.algebraMap_eq]
    | add u v hu hv => rw [map_add, Polynomial.eval_add, map_add, hu, hv]
    | mul_X u l hu =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hu, MvPolynomial.aeval_X]
      by_cases hlj : l = j
      · subst hlj
        have h1j : l ≠ 1 - l := by fin_cases l <;> decide
        rw [ite_eq_right h1j, Polynomial.eval_C, MvPolynomial.aeval_X, ite_eq_left rfl]
      · have hlj' : l = 1 - j := by
          have hj2 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
          have hl2 : l = 0 ∨ l = 1 := by fin_cases l <;> simp
          rcases hj2 with rfl | rfl <;> rcases hl2 with rfl | rfl <;> simp_all
        subst hlj'
        have hj1 : j ≠ 1 - j := by fin_cases j <;> decide
        rw [ite_eq_left rfl, Polynomial.eval_X, MvPolynomial.aeval_X, ite_eq_right hj1.symm]
  have hroot : (toP R).IsRoot (MvPolynomial.C c) := by
    rw [Polynomial.IsRoot, htoP_eval]
    have hgen_c : ∀ (p : PlanePoly k) (x : Fin 2 → k),
        MvPolynomial.eval x (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X j else MvPolynomial.C c) p) =
        MvPolynomial.eval (fun l : Fin 2 => if l = j then x j else c) p := fun p x => by
      induction p using MvPolynomial.induction_on with
      | C d => simp
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | mul_X u l hu =>
        rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, MvPolynomial.eval_X]
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [hlj]
    refine mvPoly_eq_zero_of_eval_eq_zero _ fun x => ?_
    rw [hgen_c]; exact hR (x j)
  obtain ⟨qp, hqp⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨(Polynomial.aeval (R := PlanePoly k) (MvPolynomial.X (1 - j) : PlanePoly k)) qp, ?_⟩
  have h1 := congr_arg (Polynomial.aeval (R := PlanePoly k) (MvPolynomial.X (1 - j) : PlanePoly k)) hqp
  rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self, plane_hfromP j R] at h1
  exact h1

private lemma plane_hgen_sc {k : Type*} [CommSemiring k] (c : Fin 2 → k) (R : PlanePoly k) (y : Fin 2 → k) :
    MvPolynomial.eval y (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (c l)) R) =
    MvPolynomial.eval (fun l : Fin 2 => y l * c l) R := by
  induction R using MvPolynomial.induction_on with
  | C d => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | mul_X u l hu => rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, MvPolynomial.eval_X]; simp

private lemma plane_hPtQ_poly {k : Type*} [Field k] [CharZero k] {P Q : PlanePoly k} (hQ : Q ≠ 0) (hPQ_rp : IsRelPrime P Q)
    (f : PlaneFunc k) (hf : f = toFunc P / toFunc Q)
    (hmul : ∀ (P' Q' : PlanePoly k), Q' ≠ 0 → IsRelPrime P' Q' → f = toFunc P' / toFunc Q' →
      ∀ t : Fin 2 → k, t 0 ≠ 0 → t 1 ≠ 0 → MvPolynomial.eval t Q' ≠ 0 →
        toFunc (MvPolynomial.aeval (fun i => MvPolynomial.X i * MvPolynomial.C (t i)) P') /
          toFunc (MvPolynomial.aeval (fun i => MvPolynomial.X i * MvPolynomial.C (t i)) Q') =
        f * toFunc (MvPolynomial.C (MvPolynomial.eval t P' / MvPolynomial.eval t Q')))
    (x : Fin 2 → k) (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (hxQ : MvPolynomial.eval x Q ≠ 0) :
    MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)) P * Q =
    MvPolynomial.C (MvPolynomial.eval x P / MvPolynomial.eval x Q) * P *
      MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)) Q := by
  let Px := MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)) P
  let Qx := MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)) Q
  let α := MvPolynomial.eval x P / MvPolynomial.eval x Q
  have hQx_ne : Qx ≠ 0 := fun h0 => by
    have hcomp : MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) Qx = Q := by
      rw [← AlgHom.comp_apply]
      have hcid : (MvPolynomial.aeval (R := k) (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹)).comp
          (MvPolynomial.aeval (R := k) (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l))) = AlgHom.id k (PlanePoly k) := by
        apply MvPolynomial.algHom_ext; intro l
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        have hxl : x l ≠ 0 := by fin_cases l <;> assumption
        rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hxl, map_one, mul_one]
      rw [hcid]; rfl
    rw [h0, map_zero] at hcomp; exact hQ hcomp.symm
  have hQxF : toFunc Qx ≠ 0 := toFunc_ne_zero_iff.mpr hQx_ne
  have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
  have h1 := hmul P Q hQ hPQ_rp hf x hx0 hx1 hxQ
  have h2 : toFunc Px / toFunc Qx = toFunc (MvPolynomial.C α) * (toFunc P / toFunc Q) :=
    h1.trans (by rw [hf]; ring)
  have h3 : toFunc Px * toFunc Q = toFunc (MvPolynomial.C α) * toFunc P * toFunc Qx := by
    rw [← mul_div_assoc, div_eq_div_iff hQxF hQF] at h2; linear_combination h2
  apply toFunc_injective
  simp only [toFunc_mul]
  exact h3

private lemma plane_hL_bad {k : Type*} [Field k] {P Q : PlanePoly k} (hPQ_rp : IsRelPrime P Q)
    (j : Fin 2) (c : k) :
    ¬((MvPolynomial.X (R := k) (1 - j) - MvPolynomial.C c) ∣ P ∧
      (MvPolynomial.X (R := k) (1 - j) - MvPolynomial.C c) ∣ Q) := fun ⟨hP, hQ⟩ => by
  let L : PlanePoly k := MvPolynomial.X (1 - j) - MvPolynomial.C c
  have hLnu : ¬IsUnit L := fun hu => by
    obtain ⟨U, hU⟩ := isUnit_iff_exists_inv.mp hu
    have := congr_arg (MvPolynomial.eval (fun _ : Fin 2 => c)) hU
    simp only [L, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_one, sub_self, zero_mul] at this
    exact zero_ne_one this
  exact hLnu (hPQ_rp hP hQ)

set_option maxHeartbeats 1200000 in
private lemma plane_mul_hom_exists_line_one {k : Type*} [Field k] [CharZero k] {P Q : PlanePoly k}
    (hQ : Q ≠ 0) (hPQ_rp : IsRelPrime P Q)
    (f : PlaneFunc k) (hf : f = toFunc P / toFunc Q)
    (hmul : ∀ (P' Q' : PlanePoly k), Q' ≠ 0 → IsRelPrime P' Q' → f = toFunc P' / toFunc Q' →
      ∀ t : Fin 2 → k, t 0 ≠ 0 → t 1 ≠ 0 → MvPolynomial.eval t Q' ≠ 0 →
        toFunc (MvPolynomial.aeval (fun i => MvPolynomial.X i * MvPolynomial.C (t i)) P') /
          toFunc (MvPolynomial.aeval (fun i => MvPolynomial.X i * MvPolynomial.C (t i)) Q') =
        f * toFunc (MvPolynomial.C (MvPolynomial.eval t P' / MvPolynomial.eval t Q')))
    (hunivar_zero : ∀ r : Polynomial k, (∀ s : k, r.eval s = 0) → r = 0)
    (j : Fin 2) :
    ∃ s : k, s ≠ 0 ∧ MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) Q ≠ 0 := by
  have hev_uop : ∀ (p : PlanePoly k) (s : k), (univarOfPlane p).eval s = MvPolynomial.eval ![0, s] p := fun p s => by
    induction p using MvPolynomial.induction_on with
    | C d => simp [univarOfPlane_C]
    | add u v hu hv => rw [map_add, Polynomial.eval_add, map_add, hu, hv]
    | mul_X u l hu => rw [map_mul, Polynomial.eval_mul, map_mul, hu]; fin_cases l <;> simp [univarOfPlane_X0, univarOfPlane_X1, MvPolynomial.eval_X]
  have hgen_j : ∀ (R : PlanePoly k) (a : k),
      MvPolynomial.eval ![0, a] (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X 1 else MvPolynomial.C (1 : k)) R) =
      MvPolynomial.eval (fun l : Fin 2 => if l = j then a else 1) R := fun R a => by
    induction R using MvPolynomial.induction_on with
    | C d => simp
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | mul_X u l hu =>
      rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [hlj]
  have hgen_y : ∀ (R : PlanePoly k) (a b : k),
      MvPolynomial.eval ![0, a] (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X 1 else MvPolynomial.C b) R) =
      MvPolynomial.eval (fun l : Fin 2 => if l = j then a else b) R := fun R a b => by
    induction R using MvPolynomial.induction_on with
    | C d => simp
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | mul_X u l hu =>
      rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [hlj]
  have hgen_y0 : ∀ (R : PlanePoly k) (a b : k),
      MvPolynomial.eval ![0, b] (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.C a else MvPolynomial.X 1) R) =
      MvPolynomial.eval (fun l : Fin 2 => if l = j then a else b) R := fun R a b => by
    induction R using MvPolynomial.induction_on with
    | C d => simp
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | mul_X u l hu =>
      rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      by_cases hlj : l = j
      · subst hlj; simp
      · fin_cases l <;> fin_cases j <;> simp_all
  have hev_uop_y0 : ∀ (R : PlanePoly k) (a b : k),
      (univarOfPlane (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.C a else MvPolynomial.X 1) R)).eval b =
      MvPolynomial.eval (fun l : Fin 2 => if l = j then a else b) R := fun R a b => by
    rw [hev_uop, hgen_y0 R a b]
  have hev_mul : ∀ (R : PlanePoly k) (x t : Fin 2 → k),
      MvPolynomial.eval x (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (t l)) R) =
      MvPolynomial.eval (fun l : Fin 2 => t l * x l) R := fun R x t => by
    induction R using MvPolynomial.induction_on with
    | C c0 => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul_X u l hu => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, MvPolynomial.eval_C, hu]; ring
  have hcomp_nz : ∀ {c : k} (hc : c ≠ 0) (r : Polynomial k), r ≠ 0 →
      r.comp (Polynomial.C c * Polynomial.X) ≠ 0 := fun {c} hc r hr h0 => by
    have hcoeff : ∀ (p : Polynomial k) (n : ℕ),
        (p.comp (Polynomial.C c * Polynomial.X)).coeff n = p.coeff n * c ^ n := fun p n => by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ha, hb, add_mul]
      | monomial m c0 =>
        rw [Polynomial.monomial_comp, mul_pow, ← map_pow, mul_left_comm, ← mul_assoc, ← Polynomial.C_mul,
            Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
        by_cases hmn : n = m
        · subst hmn; simp [mul_comm]
        · rw [ite_eq_right hmn, ite_eq_right (Ne.symm hmn), zero_mul]
    exact hr (Polynomial.ext fun n => by
      have := hcoeff r n; rw [h0, Polynomial.coeff_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_right (pow_ne_zero (n := n) hc))
  have hmk_eq : ∀ (w : Fin 2 → k), (fun l : Fin 2 => if l = j then w j else w (1 - j)) = w := fun w => by
    ext l; by_cases hlj : l = j
    · subst hlj; simp
    · have hl1 : l = 1 - j := by
        fin_cases l <;> fin_cases j
        · exact absurd rfl hlj
        · rfl
        · rfl
        · exact absurd rfl hlj
      have h1j : (1 - j) ≠ j := by fin_cases j <;> decide
      rw [hl1]; simp [h1j]
  -- Assume for contradiction that `Q` vanishes on the line `X (1 - j) = 1` for all `s ≠ 0`.
  classical
  by_contra hno; push Not at hno
  have hQ0_uni : univarOfPlane (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X 1 else MvPolynomial.C (1 : k)) Q) = 0 := by
    have hprod : Polynomial.X * univarOfPlane (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X 1 else MvPolynomial.C (1 : k)) Q) = 0 := by
      refine hunivar_zero _ fun s => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_X]
      by_cases hs : s = 0; · rw [hs, zero_mul]
      · rw [hev_uop, hgen_j Q s, hno s hs, mul_zero]
    exact (mul_eq_zero.mp hprod).resolve_left Polynomial.X_ne_zero
  have hQall : ∀ s : k, MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) Q = 0 := fun s => by
    have := congr_arg (Polynomial.eval s) hQ0_uni
    rw [hev_uop, hgen_j Q s, Polynomial.eval_zero] at this; exact this
  let L : PlanePoly k := MvPolynomial.X (1 - j) - MvPolynomial.C (1 : k)
  have hL_ne : L ≠ 0 := fun h0 => by
    have := congr_arg (MvPolynomial.eval (fun _ : Fin 2 => (0 : k))) h0; simp [L] at this
  have hdvdQ : L ∣ Q := plane_hdvd_L j 1 Q hQall
  have hndvdP : ¬(L ∣ P) := fun hdvdP => plane_hL_bad hPQ_rp j 1 ⟨hdvdP, hdvdQ⟩
  let p_uni : Polynomial k := univarOfPlane (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X 1 else MvPolynomial.C (1 : k)) P)
  have hp_uni_ne : p_uni ≠ 0 := fun h0 => by
    have hPall : ∀ s : k, MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) P = 0 := fun s => by
      by_cases hs : s = 0
      · rw [hs]; have := congr_arg (Polynomial.eval 0) h0; rw [hev_uop, hgen_j P 0, Polynomial.eval_zero] at this; simpa only [Matrix.cons_val_zero] using this
      · have := congr_arg (Polynomial.eval s) (by rw [h0, mul_zero] : Polynomial.X * p_uni = 0)
        rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero, hev_uop, hgen_j P s] at this
        exact (mul_eq_zero.mp this).resolve_left hs
    exact hndvdP (plane_hdvd_L j 1 P hPall)
  -- Factor out the MAXIMAL power `rQ ≥ 1` of `L = X (1 - j) - C 1` from `Q`:
  have hfac_L : ∀ (R : PlanePoly k), R ≠ 0 → L ∣ R →
      ∃ (r : ℕ) (B : PlanePoly k), 1 ≤ r ∧ B ≠ 0 ∧ R = L ^ r * B ∧ ¬(L ∣ B) := fun R => by
    have htop_LB : ∀ (B : PlanePoly k) (v0 : Fin 2 →₀ ℕ), v0 ∈ B.support →
        (∀ v ∈ B.support, v (1 - j) ≤ v0 (1 - j)) →
        (L * B).coeff (v0 + Finsupp.single (1 - j) 1) = B.coeff v0 := fun B v0 hv0 hv0_max => by
      change ((MvPolynomial.X (1 - j) - MvPolynomial.C (1 : k)) * B).coeff (v0 + Finsupp.single (1 - j) 1) = B.coeff v0
      rw [sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_mul,
          Finset.sum_eq_single (Finsupp.single (1 - j) 1, v0)]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, one_mul]
        have h0 : B.coeff (v0 + Finsupp.single (1 - j) 1) = 0 := by
          refine MvPolynomial.notMem_support_iff.mp fun hmem => ?_
          have h1 := hv0_max _ hmem
          have h2 : (v0 + (Finsupp.single (1 - j) (1 : ℕ) : Fin 2 →₀ ℕ)) (1 - j) = v0 (1 - j) + 1 := by simp
          omega
        rw [h0, mul_zero, sub_zero]
      · intro x hx hne
        have hadd : x.1 + x.2 = v0 + Finsupp.single (1 - j) 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 = Finsupp.single (1 - j) 1
        · exfalso; apply hne; refine Prod.ext hx1 ?_
          ext a; have := congr_arg (fun f : Fin 2 →₀ ℕ => f a) hadd; simp [hx1] at this
          by_cases ha : a = 1 - j
          · subst ha; simp at this ⊢; omega
          · simp [Finsupp.single_eq_of_ne ha] at this ⊢; exact this
        · rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => hx1 h.symm), zero_mul]
      · intro hnm; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_comm (Finsupp.single (1 - j) 1) v0)) hnm
    have hdesc : ∀ (N : ℕ) (R : PlanePoly k), R ≠ 0 → (∀ u ∈ R.support, u (1 - j) ≤ N) → L ∣ R →
        ∃ (r : ℕ) (B : PlanePoly k), 1 ≤ r ∧ B ≠ 0 ∧ R = L ^ r * B ∧ ¬(L ∣ B) := fun N => by
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro R hR hdeg hdvd
        obtain ⟨B, hRB⟩ := hdvd
        have hB_ne : B ≠ 0 := fun h0 => hR (by rw [hRB, h0, mul_zero])
        have hnot_top : ∀ (v0 : Fin 2 →₀ ℕ), v0 ∈ B.support → (∀ v ∈ B.support, v (1 - j) ≤ v0 (1 - j)) → v0 (1 - j) ≠ N :=
          fun v0 hv0 hv0_max hv0N => by
            have hc1 := htop_LB B v0 hv0 hv0_max
            have hc2 : (L * B).coeff (v0 + Finsupp.single (1 - j) 1) = 0 := by
              rw [← hRB]; refine MvPolynomial.notMem_support_iff.mp fun hmem => ?_
              have hle := hdeg _ hmem
              have h2 : (v0 + (Finsupp.single (1 - j) (1 : ℕ) : Fin 2 →₀ ℕ)) (1 - j) = v0 (1 - j) + 1 := by simp
              omega
            exact MvPolynomial.mem_support_iff.mp hv0 (hc1.symm.trans hc2)
        have hdegB : ∀ u ∈ B.support, u (1 - j) ≤ N - 1 := fun u hu => by
          by_contra hgt; push Not at hgt
          obtain ⟨v0, hv0, hv0_max⟩ := Finset.exists_max_image B.support (fun v => v (1 - j)) ⟨u, hu⟩
          have hle_u : u (1 - j) ≤ v0 (1 - j) := hv0_max u hu
          by_cases hv0_eq : v0 (1 - j) = N
          · exact hnot_top v0 hv0 hv0_max hv0_eq
          · have hc1 := htop_LB B v0 hv0 hv0_max
            have hc2 : (L * B).coeff (v0 + Finsupp.single (1 - j) 1) = 0 := by
              rw [← hRB]; refine MvPolynomial.notMem_support_iff.mp fun hmem => ?_
              have hle := hdeg _ hmem
              have h2 : (v0 + (Finsupp.single (1 - j) (1 : ℕ) : Fin 2 →₀ ℕ)) (1 - j) = v0 (1 - j) + 1 := by simp
              omega
            exact MvPolynomial.mem_support_iff.mp hv0 (hc1.symm.trans hc2)
        have hNpos : 1 ≤ N := by
          by_contra hN0; push Not at hN0
          have hN0' : N = 0 := Nat.lt_one_iff.mp hN0
          obtain ⟨v0, hv0, hv0_max⟩ := Finset.exists_max_image B.support (fun v => v (1 - j))
            (Finset.nonempty_iff_ne_empty.mpr fun hs => hB_ne (by rw [MvPolynomial.as_sum B, hs, Finset.sum_empty]))
          have hc1 := htop_LB B v0 hv0 hv0_max
          have hc2 : (L * B).coeff (v0 + Finsupp.single (1 - j) 1) = 0 := by
            rw [← hRB]; refine MvPolynomial.notMem_support_iff.mp fun hmem => ?_
            have hle := hdeg _ hmem
            have h2 : (v0 + (Finsupp.single (1 - j) (1 : ℕ) : Fin 2 →₀ ℕ)) (1 - j) = v0 (1 - j) + 1 := by simp
            omega
          exact MvPolynomial.mem_support_iff.mp hv0 (hc1.symm.trans hc2)
        by_cases hL_B : L ∣ B
        · obtain ⟨r, B', hr, hB'ne, hBB', hndvdB'⟩ := ih (N - 1) (by omega) B hB_ne hdegB hL_B
          exact ⟨r + 1, B', by omega, hB'ne, by rw [hRB, hBB', pow_succ']; ring, hndvdB'⟩
        · exact ⟨1, B, le_rfl, hB_ne, by simpa using hRB, hL_B⟩
    intro hR hdvd
    by_cases hsup : R.support.Nonempty
    · obtain ⟨m0, _, hm0⟩ := Finset.exists_max_image R.support (fun u => u (1 - j)) hsup
      exact hdesc (m0 (1 - j)) R hR (fun u hu => hm0 u hu) hdvd
    · exfalso; exact hR (by rw [MvPolynomial.as_sum R, Finset.not_nonempty_iff_eq_empty.mp hsup, Finset.sum_empty])
  obtain ⟨rQ, BQ, hrQ, hBQ_ne, hQ_eq, hndvdBQ⟩ := hfac_L Q hQ hdvdQ
  -- `bQ_uni(X) := BQ(X, 1)` is nonzero since `¬ (L ∣ BQ)`:
  let bQ_uni : Polynomial k := univarOfPlane (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X 1 else MvPolynomial.C (1 : k)) BQ)
  have hbQ_uni_ne : bQ_uni ≠ 0 := fun h0 => by
    have hBall : ∀ s : k, MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) BQ = 0 := fun s => by
      by_cases hs : s = 0
      · rw [hs]; have := congr_arg (Polynomial.eval 0) h0; rw [hev_uop, hgen_j BQ 0, Polynomial.eval_zero] at this; simpa only [Matrix.cons_val_zero] using this
      · have := congr_arg (Polynomial.eval s) (by rw [h0, mul_zero] : Polynomial.X * bQ_uni = 0)
        rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero, hev_uop, hgen_j BQ s] at this
        exact (mul_eq_zero.mp this).resolve_left hs
    exact hndvdBQ (plane_hdvd_L j 1 BQ hBall)
  -- Step 1: Pick `s0 ≠ 0` with `bQ_uni(s0) ≠ 0` and `p_uni(s0) ≠ 0`:
  have hex_s0 : ∃ s0 : k, s0 ≠ 0 ∧ bQ_uni.eval s0 ≠ 0 ∧ p_uni.eval s0 ≠ 0 := by
    by_contra hno_s; push Not at hno_s
    exact (mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero hbQ_uni_ne hp_uni_ne)) (hunivar_zero _ fun s => by
      rw [Polynomial.eval_mul, Polynomial.eval_X]
      by_cases hs : s = 0; · rw [hs, zero_mul]
      · by_cases hb : bQ_uni.eval s = 0; · rw [Polynomial.eval_mul, hb, zero_mul, mul_zero]
        · rw [Polynomial.eval_mul, hno_s s hs hb, mul_zero, mul_zero])
  obtain ⟨s0, hs0_ne, hbQ_s0, hp_s0⟩ := hex_s0
  let b_s0 : Polynomial k := univarOfPlane (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.C s0 else MvPolynomial.X 1) BQ)
  have hb_s0_ne : b_s0 ≠ 0 := fun h0 => by
    have h1 : b_s0.eval 1 = bQ_uni.eval s0 := by dsimp only [b_s0, bQ_uni]; rw [hev_uop_y0 BQ s0 1, hev_uop, hgen_j BQ s0]
    have := congr_arg (Polynomial.eval 1) h0
    rw [Polynomial.eval_zero, h1] at this; exact hbQ_s0 this
  -- Step 2: Pick `d ≠ 0, 1` with `b_s0.eval d ≠ 0` AND `q_dinv(X) := Q(X, d⁻¹) ≠ 0`:
  have hex_d : ∃ d : k, d ≠ 0 ∧ d ≠ 1 ∧ b_s0.eval d ≠ 0 ∧
      univarOfPlane (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X 1 else MvPolynomial.C d⁻¹) Q) ≠ 0 := by
    by_contra hno_d; push Not at hno_d
    let u2p : Polynomial k →+* PlanePoly k := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (1 - j))
    have hu2p_ev : ∀ (r : Polynomial k) (w : Fin 2 → k), MvPolynomial.eval w (u2p r) = r.eval (w (1 - j)) := fun r w => by
      induction r using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
      | monomial n c0 =>
        change MvPolynomial.eval w (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 - j)) (Polynomial.monomial n c0)) = _
        rw [Polynomial.eval₂_monomial, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow, MvPolynomial.eval_X, Polynomial.eval_monomial]
    have hu2p_inj : ∀ r : Polynomial k, u2p r = 0 → r = 0 := fun r h0 => by
      have hp0 : Polynomial.X * r = 0 := hunivar_zero _ fun s => by
        rw [Polynomial.eval_mul, Polynomial.eval_X]
        by_cases hs : s = 0
        · rw [hs, zero_mul]
        · have hr0 : MvPolynomial.eval (fun l : Fin 2 => if l = j then 0 else s) (u2p r) = 0 := by rw [h0, map_zero]
          rw [hu2p_ev r (fun l : Fin 2 => if l = j then 0 else s)] at hr0
          have h1j : (1 - j) ≠ j := by fin_cases j <;> decide
          simp only [h1j, ↓reduceIte] at hr0
          rw [hr0, mul_zero]
      exact (mul_eq_zero.mp hp0).resolve_left Polynomial.X_ne_zero
    let E0 : Finset k := insert 0 (insert 1 b_s0.roots.toFinset)
    let E : Finset k := E0.image (fun d : k => d⁻¹)
    let P_E : Polynomial k := ∏ e ∈ E, (Polynomial.X - Polynomial.C e)
    have hPE_ne : P_E ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => Polynomial.X_sub_C_ne_zero e
    have huPE_ne : u2p P_E ≠ 0 := fun h0 => hPE_ne (hu2p_inj P_E h0)
    have hzero : u2p P_E * Q = 0 := by
      refine mvPoly_eq_zero_of_eval_eq_zero _ fun w => ?_
      rw [map_mul]
      by_cases hwE : w (1 - j) ∈ E
      · have hPE0 : MvPolynomial.eval w (u2p P_E) = 0 := by
          rw [hu2p_ev]; dsimp only [P_E]; rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hwE (by simp)
        rw [hPE0, zero_mul]
      · have hd_not : (w (1 - j))⁻¹ ∉ E0 := fun hmem => hwE (Finset.mem_image.mpr ⟨(w (1 - j))⁻¹, hmem, inv_inv _⟩)
        have hd0 : (w (1 - j))⁻¹ ≠ 0 := fun h => hd_not (by simp [E0, h])
        have hd1 : (w (1 - j))⁻¹ ≠ 1 := fun h => hd_not (by simp [E0, h])
        have hbd : b_s0.eval (w (1 - j))⁻¹ ≠ 0 := fun h =>
          hd_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hb_s0_ne).mpr h))))
        have hqd0 := hno_d (w (1 - j))⁻¹ hd0 hd1 hbd
        have hQ0 : MvPolynomial.eval w Q = 0 := by
          have := congr_arg (Polynomial.eval (w j)) hqd0
          rw [hev_uop, hgen_y Q (w j) ((w (1 - j))⁻¹)⁻¹, inv_inv (w (1 - j)), Polynomial.eval_zero, hmk_eq w] at this
          exact this
        rw [hQ0, mul_zero]
    exact mul_ne_zero huPE_ne hQ hzero
  obtain ⟨d, hd_ne, hd1, hb_d, hqdinv_ne0⟩ := hex_d
  let q_dinv : Polynomial k := univarOfPlane (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X 1 else MvPolynomial.C d⁻¹) Q)
  have hqdinv_ne : q_dinv ≠ 0 := hqdinv_ne0
  -- Step 3: Pick `t0 ≠ 0` with `q_dinv.eval t0 ≠ 0` AND `p_uni.eval (t0 * s0) ≠ 0`:
  let p_sc : Polynomial k := p_uni.comp (Polynomial.C s0 * Polynomial.X)
  have hp_sc_ne : p_sc ≠ 0 := hcomp_nz hs0_ne p_uni hp_uni_ne
  have hprod_t0 : Polynomial.X * (q_dinv * p_sc) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero hqdinv_ne hp_sc_ne)
  obtain ⟨t0, ht0_ne, ht0_prod⟩ : ∃ t0 : k, t0 ≠ 0 ∧ (q_dinv * p_sc).eval t0 ≠ 0 := by
    by_contra hno_t0; push Not at hno_t0
    exact hprod_t0 (hunivar_zero _ fun s => by
      rw [Polynomial.eval_mul, Polynomial.eval_X]
      by_cases hs : s = 0; · rw [hs, zero_mul]
      · rw [hno_t0 s hs, mul_zero])
  have hqdinv_t0 : q_dinv.eval t0 ≠ 0 := fun h0 => ht0_prod (by rw [Polynomial.eval_mul, h0, zero_mul])
  have hp_t0s0 : p_uni.eval (t0 * s0) ≠ 0 := fun h0 => ht0_prod (by
    rw [Polynomial.eval_mul]; dsimp only [p_sc]; rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm s0 t0, h0, mul_zero])
  -- Step 4: Evaluate `plane_hPtQ_poly` for `t = (t0, d⁻¹)` at `x = (s0, d)` -> LHS ≠ 0 = RHS!
  let t : Fin 2 → k := fun l => if l = j then t0 else d⁻¹
  let x : Fin 2 → k := fun l => if l = j then s0 else d
  have ht0' : t 0 ≠ 0 := by dsimp only [t]; split_ifs <;> [exact ht0_ne; exact inv_ne_zero hd_ne]
  have ht1' : t 1 ≠ 0 := by dsimp only [t]; split_ifs <;> [exact ht0_ne; exact inv_ne_zero hd_ne]
  have htQ : MvPolynomial.eval t Q ≠ 0 := by
    have h1 : MvPolynomial.eval t Q = q_dinv.eval t0 := by dsimp only [t, q_dinv]; rw [hev_uop, hgen_y Q t0 d⁻¹]
    rw [h1]; exact hqdinv_t0
  have hPtQ_ev := congr_arg (MvPolynomial.eval x) (plane_hPtQ_poly hQ hPQ_rp f hf hmul t ht0' ht1' htQ)
  simp only [map_mul, MvPolynomial.eval_C, hev_mul] at hPtQ_ev
  have htx_1j : t (1 - j) * x (1 - j) = 1 := by
    have h1j : (1 - j) ≠ j := by fin_cases j <;> decide
    dsimp only [t, x]; simp [h1j, inv_mul_cancel₀ hd_ne]
  have htx_eq : (fun l : Fin 2 => t l * x l) = (fun l : Fin 2 => if l = j then t0 * s0 else 1) := by
    ext l; by_cases hlj : l = j
    · subst hlj; dsimp only [t, x]; simp
    · have hl1 : l = 1 - j := by
        fin_cases l <;> fin_cases j
        · exact absurd rfl hlj
        · rfl
        · rfl
        · exact absurd rfl hlj
      have h1j : (1 - j) ≠ j := by fin_cases j <;> decide
      rw [hl1, htx_1j]; simp [h1j]
  have hRHS0 : MvPolynomial.eval (fun l : Fin 2 => t l * x l) Q = 0 := by
    rw [htx_eq]; exact hQall (t0 * s0)
  have hxQ_ne : MvPolynomial.eval x Q ≠ 0 := by
    rw [hQ_eq, map_mul, map_pow]
    have hLx : MvPolynomial.eval x L = d - 1 := by
      dsimp only [L]; rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      have h1j : (1 - j) ≠ j := by fin_cases j <;> decide
      dsimp only [x]; simp [h1j]
    have hBQx : MvPolynomial.eval x BQ = b_s0.eval d := (hev_uop_y0 BQ s0 d).symm
    rw [hLx, hBQx]
    exact mul_ne_zero (pow_ne_zero (n := rQ) (sub_ne_zero.mpr hd1)) hb_d
  have hLHS_ne : MvPolynomial.eval (fun l : Fin 2 => t l * x l) P * MvPolynomial.eval x Q ≠ 0 := by
    apply mul_ne_zero
    · rw [htx_eq]
      have : p_uni.eval (t0 * s0) = MvPolynomial.eval (fun l : Fin 2 => if l = j then t0 * s0 else 1) P := by
        rw [hev_uop, hgen_j P (t0 * s0)]
      rw [← this]; exact hp_t0s0
    · exact hxQ_ne
  rw [hRHS0, mul_zero] at hPtQ_ev
  exact hLHS_ne hPtQ_ev
private lemma univar_mul_hom_eq_zpow {k : Type*} [Field k] [CharZero k]
    (hunivar_zero : ∀ r : Polynomial k, (∀ s : k, r.eval s = 0) → r = 0)
    (p q : Polynomial k) (hq : q ≠ 0) (hp : p ≠ 0)
    (hmul1 : ∀ r s : k, r ≠ 0 → s ≠ 0 → q.eval r ≠ 0 → q.eval s ≠ 0 → q.eval (r * s) ≠ 0 →
      p.eval (r * s) * q.eval r * q.eval s = p.eval r * p.eval s * q.eval (r * s)) :
    ∃ d : ℤ, ∀ s : k, s ≠ 0 → s ^ d * p.eval s = q.eval s := by

    have hcomp_eval : ∀ (r : Polynomial k) (s x : k), (r.comp (Polynomial.C s * Polynomial.X)).eval x = r.eval (x * s) := fun r s x => by
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
    have hcomp_eq_aeval : ∀ (r : Polynomial k) (s : k), r.comp (Polynomial.C s * Polynomial.X) = Polynomial.aeval (Polynomial.C s * Polynomial.X) r := fun r s => by
      induction r using Polynomial.induction_on' with
      | add a b ha hb =>
        simp only [Polynomial.comp, Polynomial.eval₂_add, map_add] at ha hb ⊢
        rw [ha, hb]
      | monomial n c =>
        simp only [Polynomial.comp, Polynomial.eval₂_monomial, Polynomial.aeval_monomial,
          mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.algebraMap_eq]
    have hcomp_id : ∀ s : k, s ≠ 0 → q.eval s ≠ 0 →
        (p.comp (Polynomial.C s * Polynomial.X)) * q * Polynomial.C (q.eval s) =
        Polynomial.C (p.eval s) * p * (q.comp (Polynomial.C s * Polynomial.X)) := by
      intro s hs hqs
      have hmul_poly : Polynomial.X * ((p.comp (Polynomial.C s * Polynomial.X)) * q * Polynomial.C (q.eval s) -
          Polynomial.C (p.eval s) * p * (q.comp (Polynomial.C s * Polynomial.X))) *
          (q * (q.comp (Polynomial.C s * Polynomial.X))) = 0 := by
        refine hunivar_zero _ fun r => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, hcomp_eval]
        by_cases hr0 : r = 0
        · rw [hr0]; ring
        · by_cases hqr : q.eval r = 0
          · simp [hqr]
          · by_cases hqrs : q.eval (r * s) = 0
            · simp [hqrs]
            · have h1 := hmul1 r s hr0 hs hqr hqs hqrs
              linear_combination r * q.eval r * q.eval (r * s) * h1
      have hev_u : ∀ (t : Polynomial k) (v : Fin 2 → k), MvPolynomial.eval v (univarToPlane t) = t.eval (v 1) := fun t v => by
        induction t using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb, Polynomial.eval_add]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univarToPlane_C, univarToPlane_X,
              map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      have hqs_ne : q.comp (Polynomial.C s * Polynomial.X) ≠ 0 := fun h0 => by
        have hall : ∀ x : k, x ≠ 0 → q.eval x = 0 := fun x hx => by
          have := congr_arg (Polynomial.eval (x * s⁻¹)) h0
          rw [hcomp_eval, Polynomial.eval_zero, mul_assoc, inv_mul_cancel₀ hs, mul_one] at this
          exact this
        have hprod : univarToPlane (Polynomial.X * q) = 0 := mvPoly_eq_zero_of_eval_eq_zero _ fun v => by
          rw [hev_u, Polynomial.eval_mul, Polynomial.eval_X]
          by_cases hv : v 1 = 0
          · rw [hv, zero_mul]
          · rw [hall (v 1) hv, mul_zero]
        have hru : ∀ t : Polynomial k, univarOfPlane (univarToPlane t) = t := fun t => by
          induction t using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, map_add, ha, hb]
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univarToPlane_C, univarToPlane_X,
                map_mul, map_pow, univarOfPlane_C, univarOfPlane_X1, Polynomial.C_mul_X_pow_eq_monomial]
        have hz : univarOfPlane (univarToPlane (Polynomial.X * q)) = 0 := by rw [hprod, map_zero]
        rw [hru] at hz
        exact mul_ne_zero Polynomial.X_ne_zero hq hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hmul_poly).resolve_right (mul_ne_zero hq hqs_ne))).resolve_left Polynomial.X_ne_zero)
    have hlc_comp : ∀ (r : Polynomial k) (t : k),
        (r.comp (Polynomial.C t * Polynomial.X)).coeff r.natDegree = r.leadingCoeff * t ^ r.natDegree := fun r t => by
      rw [hcomp_eq_aeval, univar_scale_coeff, Polynomial.leadingCoeff, mul_comm]
    have hcoeff_mul_top : ∀ (a b : Polynomial k),
        (a * b).coeff (a.natDegree + b.natDegree) = a.leadingCoeff * b.leadingCoeff := fun a b => by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (a.natDegree, b.natDegree)]
      · rfl
      · intro x hx hxne
        have hsum : x.1 + x.2 = a.natDegree + b.natDegree := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        by_cases h1 : a.natDegree < x.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
        · have h2 : b.natDegree < x.2 := by
            by_contra hle; exact hxne (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]
      · intro hnm; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : a.natDegree + b.natDegree = a.natDegree + b.natDegree)) hnm
    have hlc_ne : p.leadingCoeff * q.leadingCoeff ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (Polynomial.leadingCoeff_ne_zero.mpr hq)
    have hrel : ∀ s : k, s ≠ 0 → q.eval s ≠ 0 → s ^ p.natDegree * q.eval s = p.eval s * s ^ q.natDegree := fun s hs hqs => by
      have hcs' := congr_arg (fun r : Polynomial k => r.coeff (p.natDegree + q.natDegree)) (hcomp_id s hs hqs)
      have hdeg_p : (p.comp (Polynomial.C s * Polynomial.X)).natDegree = p.natDegree := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul hs, Polynomial.natDegree_X, mul_one]
      have hdeg_q : (q.comp (Polynomial.C s * Polynomial.X)).natDegree = q.natDegree := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul hs, Polynomial.natDegree_X, mul_one]
      have hLc : ((p.comp (Polynomial.C s * Polynomial.X)) * q * Polynomial.C (q.eval s)).coeff (p.natDegree + q.natDegree) =
          (p.leadingCoeff * s ^ p.natDegree) * q.leadingCoeff * q.eval s := by
        have htop := hcoeff_mul_top (p.comp (Polynomial.C s * Polynomial.X)) q
        rw [hdeg_p] at htop
        rw [Polynomial.coeff_mul_C, htop, Polynomial.leadingCoeff, hdeg_p, hlc_comp p s]
      have hRc : (Polynomial.C (p.eval s) * p * (q.comp (Polynomial.C s * Polynomial.X))).coeff (p.natDegree + q.natDegree) =
          p.eval s * p.leadingCoeff * (q.leadingCoeff * s ^ q.natDegree) := by
        have htop := hcoeff_mul_top p (q.comp (Polynomial.C s * Polynomial.X))
        rw [hdeg_q] at htop
        rw [mul_assoc, Polynomial.coeff_C_mul, htop]; simp only [Polynomial.leadingCoeff, hdeg_q, hlc_comp q s]; ring
      rw [hLc, hRc] at hcs'
      apply mul_right_cancel₀ hlc_ne
      calc s ^ p.natDegree * q.eval s * (p.leadingCoeff * q.leadingCoeff)
          = (p.leadingCoeff * s ^ p.natDegree) * q.leadingCoeff * q.eval s := by ring
        _ = p.eval s * p.leadingCoeff * (q.leadingCoeff * s ^ q.natDegree) := hcs'
        _ = p.eval s * s ^ q.natDegree * (p.leadingCoeff * q.leadingCoeff) := by ring
    have hprod_rel : Polynomial.X * q * (Polynomial.X ^ p.natDegree * q - p * Polynomial.X ^ q.natDegree) = 0 := by
      refine hunivar_zero _ fun r => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      by_cases hr0 : r = 0
      · rw [hr0]; ring
      · by_cases hqr : q.eval r = 0
        · simp [hqr]
        · have hr' := hrel r hr0 hqr
          linear_combination r * q.eval r * hr'
    have hdiff0 : Polynomial.X ^ p.natDegree * q - p * Polynomial.X ^ q.natDegree = 0 :=
      (mul_eq_zero.mp hprod_rel).resolve_left (mul_ne_zero Polynomial.X_ne_zero hq)
    have hpoly_rel : Polynomial.X ^ p.natDegree * q = p * Polynomial.X ^ q.natDegree := sub_eq_zero.mp hdiff0
    by_cases hle : q.natDegree ≤ p.natDegree
    · refine ⟨-((p.natDegree - q.natDegree : ℕ) : ℤ), fun s hs => ?_⟩
      have hF0 : Polynomial.X ^ p.natDegree * q = p * Polynomial.X ^ q.natDegree := hpoly_rel
      have hcancel : Polynomial.X ^ (p.natDegree - q.natDegree) * q = p := by
        apply mul_left_cancel₀ (pow_ne_zero q.natDegree Polynomial.X_ne_zero)
        calc Polynomial.X ^ q.natDegree * (Polynomial.X ^ (p.natDegree - q.natDegree) * q)
            = Polynomial.X ^ p.natDegree * q := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
          _ = p * Polynomial.X ^ q.natDegree := hF0
          _ = Polynomial.X ^ q.natDegree * p := mul_comm _ _
      have hev := congr_arg (Polynomial.eval s) hcancel
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hev
      rw [zpow_neg, zpow_natCast, ← hev, inv_mul_cancel_left₀ (pow_ne_zero _ hs)]
    · have hlt : p.natDegree ≤ q.natDegree := by omega
      refine ⟨((q.natDegree - p.natDegree : ℕ) : ℤ), fun s hs => ?_⟩
      have hcancel : Polynomial.X ^ (q.natDegree - p.natDegree) * p = q := by
        apply mul_left_cancel₀ (pow_ne_zero p.natDegree Polynomial.X_ne_zero)
        calc Polynomial.X ^ p.natDegree * (Polynomial.X ^ (q.natDegree - p.natDegree) * p)
            = Polynomial.X ^ q.natDegree * p := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt]
          _ = Polynomial.X ^ p.natDegree * q := by rw [mul_comm, hpoly_rel]
          _ = Polynomial.X ^ p.natDegree * q := rfl
      have hev := congr_arg (Polynomial.eval s) hcancel
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hev
      rw [zpow_natCast, hev]

set_option maxHeartbeats 600000 in
private lemma rat_mul_hom_scale_axis {k : Type*} [Field k] [CharZero k] {P Q : PlanePoly k}
    (hQ : Q ≠ 0) (hPQ_rp : IsRelPrime P Q)
    (f : PlaneFunc k) (hf : f = toFunc P / toFunc Q)
    (hmul : ∀ (P' Q' : PlanePoly k), Q' ≠ 0 → IsRelPrime P' Q' → f = toFunc P' / toFunc Q' →
      ∀ t : Fin 2 → k, t 0 ≠ 0 → t 1 ≠ 0 → MvPolynomial.eval t Q' ≠ 0 →
        toFunc (MvPolynomial.aeval (fun i => MvPolynomial.X i * MvPolynomial.C (t i)) P') /
          toFunc (MvPolynomial.aeval (fun i => MvPolynomial.X i * MvPolynomial.C (t i)) Q') =
        f * toFunc (MvPolynomial.C (MvPolynomial.eval t P' / MvPolynomial.eval t Q')))
    (hunivar_zero : ∀ r : Polynomial k, (∀ s : k, r.eval s = 0) → r = 0)
    (_hAt0_of_Pt0 : ∀ t : Fin 2 → k, (∀ l : Fin 2, t l ≠ 0) → MvPolynomial.eval t Q ≠ 0 →
      MvPolynomial.eval t P = 0 → False)
    (j : Fin 2) (d : ℤ)
    (hd : ∀ s : k, s ≠ 0 → MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) P =
      s ^ d * MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) Q)
    (b : k) (hb : b ≠ 0) :
    toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C b else MvPolynomial.X l) P) /
      toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C b else MvPolynomial.X l) Q) =
    toFunc (MvPolynomial.C (b ^ d)) * f := by
  let uj : Fin 2 → PlanePoly k →ₐ[k] PlanePoly k := fun j =>
    MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.C (1 : k) * MvPolynomial.X 1 else MvPolynomial.C 1)
  have hev_uj_gen : ∀ (j : Fin 2) (R : PlanePoly k) (y : Fin 2 → k),
      MvPolynomial.eval y (uj j R) =
      MvPolynomial.eval (fun l : Fin 2 => if l = j then y 1 else 1) R := fun j R y => by
    induction R using MvPolynomial.induction_on with
    | C c => simp [uj]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul_X u l hu =>
      rw [map_mul, map_mul, map_mul, hu]; dsimp only [uj]; simp only [MvPolynomial.aeval_X]
      fin_cases l <;> fin_cases j <;> simp [Fin.mk_one, mul_one]
  have hev_uop : ∀ (p : PlanePoly k) (s : k), (univarOfPlane p).eval s = MvPolynomial.eval ![0, s] p := fun p s => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [univarOfPlane_C]
    | add u v hu hv => rw [map_add, Polynomial.eval_add, map_add, hu, hv]
    | mul_X u l hu =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hu]; fin_cases l
      · simp [univarOfPlane_X0, MvPolynomial.eval_X]
      · simp [univarOfPlane_X1, MvPolynomial.eval_X]
  have hev_σ1 : ∀ (j : Fin 2) (R : PlanePoly k) (s : k), (univarOfPlane (uj j R)).eval s =
      MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) R := fun j R s => by
    rw [hev_uop, hev_uj_gen]; simp
  have hmap_nzd : ∀ (e : PlanePoly k ≃+* PlanePoly k),
      Submonoid.map e.toMonoidHom (nonZeroDivisors (PlanePoly k)) = nonZeroDivisors (PlanePoly k) := fun e => by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (e.map_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hy))
    · intro hx
      exact ⟨e.symm x, mem_nonZeroDivisors_iff_ne_zero.mpr (e.symm.map_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hx)),
        e.apply_symm_apply x⟩

  let g : Polynomial k := univarOfPlane (uj j Q)
  have hg_ne : g ≠ 0 := fun h0 => by
    obtain ⟨s, _, hs⟩ := plane_mul_hom_exists_line_one hQ hPQ_rp f hf hmul hunivar_zero j
    have := congr_arg (Polynomial.eval s) h0
    rw [hev_σ1, Polynomial.eval_zero] at this; exact hs this
  have hcomp_ne : ∀ a : k, a ≠ 0 → Polynomial.comp g (Polynomial.C a * Polynomial.X) ≠ 0 := fun a ha h0 => by
    have hinv_c : Polynomial.comp (Polynomial.comp g (Polynomial.C a * Polynomial.X)) (Polynomial.C a⁻¹ * Polynomial.X) = g := by
      rw [Polynomial.comp_assoc]
      have hlin : (Polynomial.C a * Polynomial.X).comp (Polynomial.C a⁻¹ * Polynomial.X) = Polynomial.X := by
        rw [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1, one_mul]
      rw [hlin, Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at hinv_c; exact hg_ne hinv_c.symm
  obtain ⟨c1, hc1, hgc1, hgbc1⟩ : ∃ c1 : k, c1 ≠ 0 ∧ g.eval c1 ≠ 0 ∧ g.eval (b * c1) ≠ 0 := by
    by_contra hno_c; push Not at hno_c
    have hp0 : Polynomial.X * g * Polynomial.comp g (Polynomial.C b * Polynomial.X) = 0 := by
      refine hunivar_zero _ fun s => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      by_cases hs : s = 0; · rw [hs, zero_mul, zero_mul]
      · by_cases hgs : g.eval s = 0; · rw [hgs, mul_zero, zero_mul]
        · rw [hno_c s hs hgs, mul_zero]
    exact mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hg_ne) (hcomp_ne b hb) hp0
  let t_of : k → Fin 2 → k := fun s l => if l = j then s else 1
  have ht_ne : ∀ s : k, s ≠ 0 → ∀ l : Fin 2, t_of s l ≠ 0 := fun s hs l => by
    dsimp only [t_of]; split_ifs <;> [exact hs; exact one_ne_zero]
  have hstep_rat : ∀ a : k, a ≠ 0 → g.eval a ≠ 0 →
      toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C a else MvPolynomial.X l) P) /
        toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C a else MvPolynomial.X l) Q) =
      toFunc (MvPolynomial.C (a ^ d)) * f := fun a ha hga => by
    have hQa : MvPolynomial.eval (t_of a) Q ≠ 0 := by rw [← hev_σ1 j Q a]; exact hga
    have h1 := hmul P Q hQ hPQ_rp hf (t_of a) (ht_ne a ha 0) (ht_ne a ha 1) hQa
    have heq_ae : (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (t_of a l)) =
        (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C a else MvPolynomial.X l) := by
      ext l; dsimp only [t_of]; split_ifs <;> simp
    rw [show (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t_of a i)) = (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C a else MvPolynomial.X l) from heq_ae, hf, mul_comm (toFunc P / toFunc Q), ← mul_div_assoc] at h1
    have hdiv : MvPolynomial.eval (t_of a) P / MvPolynomial.eval (t_of a) Q = a ^ d := by
      rw [hd a ha, mul_div_cancel_right₀ _ hQa]
    rw [hdiv] at h1; exact h1.trans (by rw [mul_div_assoc, hf])
  let algAx : ∀ a : k, PlanePoly k →ₐ[k] PlanePoly k := fun a =>
    MvPolynomial.aeval (R := k) (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C a else MvPolynomial.X l)
  have hcomp_ae : ∀ (a1 a2 : k) (R : PlanePoly k),
      algAx a1 (algAx a2 R) = algAx (a1 * a2) R := fun a1 a2 R => by
    induction R using MvPolynomial.induction_on with
    | C c0 => simp [algAx]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul_X u l hu =>
      simp only [map_mul, hu]; congr 1
      by_cases hlj : l = j
      · subst hlj; simp only [algAx, ↓reduceIte, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [mul_assoc, ← MvPolynomial.C_mul, mul_comm]
      · simp [algAx, hlj]
  have hid_ae : ∀ R : PlanePoly k, algAx 1 R = R := fun R => by
    induction R using MvPolynomial.induction_on with
    | C c0 => simp [algAx]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul_X u l hu => simp only [map_mul, hu]; congr 1; by_cases hlj : l = j <;> simp [algAx, hlj]
  let algEquiv : ∀ a : k, a ≠ 0 → PlanePoly k ≃+* PlanePoly k := fun a ha =>
    { (algAx a).toRingHom with
      invFun := algAx a⁻¹
      left_inv := fun R => by
        have := hcomp_ae a⁻¹ a R; rw [inv_mul_cancel₀ ha] at this; exact this.trans (hid_ae R)
      right_inv := fun R => by
        have := hcomp_ae a a⁻¹ R; rw [mul_inv_cancel₀ ha] at this; exact this.trans (hid_ae R) }
  let liftEquiv : ∀ a : k, a ≠ 0 → PlaneFunc k ≃+* PlaneFunc k := fun a ha =>
    IsLocalization.ringEquivOfRingEquiv (T := nonZeroDivisors (PlanePoly k)) (PlaneFunc k) (PlaneFunc k) (algEquiv a ha)
      (hmap_nzd (algEquiv a ha))
  have hlift_toFunc : ∀ (a : k) (ha : a ≠ 0) (R : PlanePoly k),
      liftEquiv a ha (toFunc R) = toFunc (algAx a R) := fun a ha R => by
    dsimp only [liftEquiv, toFunc, algEquiv]
    rw [IsLocalization.ringEquivOfRingEquiv_apply, IsLocalization.map_eq]
    rfl
  have hlift_C : ∀ (a : k) (c0 : k),
      toFunc (algAx a (MvPolynomial.C c0)) = toFunc (MvPolynomial.C c0) := fun a c0 => by
    simp [algAx]
  have heq1 := congr_arg (liftEquiv c1⁻¹ (inv_ne_zero hc1)) (hstep_rat c1 hc1 hgc1)
  have heq2 := congr_arg (liftEquiv c1⁻¹ (inv_ne_zero hc1)) (hstep_rat (b * c1) (mul_ne_zero hb hc1) hgbc1)
  have h_step_rw : ∀ a : k,
      liftEquiv c1⁻¹ (inv_ne_zero hc1)
        (toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C a else MvPolynomial.X l) P) /
         toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C a else MvPolynomial.X l) Q)) =
      toFunc (algAx c1⁻¹ (algAx a P)) / toFunc (algAx c1⁻¹ (algAx a Q)) := fun a => by
    rw [map_div₀ (liftEquiv c1⁻¹ (inv_ne_zero hc1)), hlift_toFunc c1⁻¹ (inv_ne_zero hc1), hlift_toFunc c1⁻¹ (inv_ne_zero hc1)]
  simp only [h_step_rw c1, hf, map_mul (liftEquiv c1⁻¹ (inv_ne_zero hc1)),
      map_div₀ (liftEquiv c1⁻¹ (inv_ne_zero hc1)), hlift_toFunc c1⁻¹ (inv_ne_zero hc1), hlift_C c1⁻¹] at heq1
  simp only [h_step_rw (b * c1), hf, map_mul (liftEquiv c1⁻¹ (inv_ne_zero hc1)),
      map_div₀ (liftEquiv c1⁻¹ (inv_ne_zero hc1)), hlift_toFunc c1⁻¹ (inv_ne_zero hc1), hlift_C c1⁻¹] at heq2
  change toFunc (algAx c1⁻¹ (algAx c1 P)) / toFunc (algAx c1⁻¹ (algAx c1 Q)) =
    toFunc (MvPolynomial.C (c1 ^ d)) * (toFunc (algAx c1⁻¹ P) / toFunc (algAx c1⁻¹ Q)) at heq1
  change toFunc (algAx c1⁻¹ (algAx (b * c1) P)) / toFunc (algAx c1⁻¹ (algAx (b * c1) Q)) =
    toFunc (MvPolynomial.C ((b * c1) ^ d)) * (toFunc (algAx c1⁻¹ P) / toFunc (algAx c1⁻¹ Q)) at heq2
  rw [hcomp_ae, hcomp_ae, inv_mul_cancel₀ hc1, hid_ae, hid_ae] at heq1
  have hbc_inv : c1⁻¹ * (b * c1) = b := by rw [mul_left_comm, inv_mul_cancel₀ hc1, mul_one]
  rw [hcomp_ae, hcomp_ae, hbc_inv] at heq2
  have hinv_c : toFunc (MvPolynomial.C (c1 ^ (-d))) * toFunc (MvPolynomial.C (c1 ^ d)) = 1 := by
    rw [← toFunc_mul, ← MvPolynomial.C_mul, ← zpow_add₀ hc1, neg_add_cancel, zpow_zero, MvPolynomial.C_1, toFunc_one]
  have hX_eq : toFunc (algAx c1⁻¹ P) / toFunc (algAx c1⁻¹ Q) = toFunc (MvPolynomial.C (c1 ^ (-d))) * f := by
    rw [hf, heq1, ← mul_assoc, hinv_c, one_mul]
  rw [heq2, hX_eq, ← mul_assoc, ← toFunc_mul, ← MvPolynomial.C_mul, mul_zpow, mul_assoc (b ^ d) (c1 ^ d) (c1 ^ (-d)), ← zpow_add₀ hc1, add_neg_cancel, zpow_zero, mul_one]

private lemma scale1_ringEquiv {k : Type*} [Field k] (b : k) (hb : b ≠ 0) (j : Fin 2) :
    ∃ e : PlanePoly k ≃+* PlanePoly k,
      (∀ R : PlanePoly k,
        e R = MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C b else MvPolynomial.X l) R) ∧
      Submonoid.map e.toMonoidHom (nonZeroDivisors (PlanePoly k)) = nonZeroDivisors (PlanePoly k) := by
  let alg : PlanePoly k →ₐ[k] PlanePoly k :=
    MvPolynomial.aeval (R := k) (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C b else MvPolynomial.X l)
  let algi : PlanePoly k →ₐ[k] PlanePoly k :=
    MvPolynomial.aeval (R := k) (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C b⁻¹ else MvPolynomial.X l)
  have hid : ∀ R : PlanePoly k, alg (algi R) = R ∧ algi (alg R) = R := fun R => by
    induction R using MvPolynomial.induction_on with
    | C c0 => simp only [alg, algi, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, and_self]
    | add u v hu hv => simp only [map_add, hu.1, hv.1, hu.2, hv.2, and_self]
    | mul_X u l hu =>
      simp only [map_mul, hu.1, hu.2]
      refine ⟨?_, ?_⟩
      · congr 1; by_cases hlj : l = j
        · subst hlj
          simp only [alg, algi, ↓reduceIte, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          rw [mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hb, MvPolynomial.C_1, mul_one]
        · simp only [alg, algi, hlj, ↓reduceIte, MvPolynomial.aeval_X]
      · congr 1; by_cases hlj : l = j
        · subst hlj
          simp only [alg, algi, ↓reduceIte, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          rw [mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hb, MvPolynomial.C_1, mul_one]
        · simp only [alg, algi, hlj, ↓reduceIte, MvPolynomial.aeval_X]
  let e : PlanePoly k ≃+* PlanePoly k :=
    { alg.toRingHom with invFun := algi, left_inv := fun R => (hid R).2, right_inv := fun R => (hid R).1 }
  refine ⟨e, fun _ => rfl, ?_⟩
  ext z; constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (e.map_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hy))
  · intro hz
    refine ⟨algi z, mem_nonZeroDivisors_iff_ne_zero.mpr ?_, (hid z).1⟩
    intro h0
    apply mem_nonZeroDivisors_iff_ne_zero.mp hz
    rw [← (hid z).1, h0, map_zero]

private lemma scale01_aeval_comp {k : Type*} [Field k] (x : Fin 2 → k) (R : PlanePoly k) :
    MvPolynomial.aeval (fun l : Fin 2 => if l = 1 then MvPolynomial.X l * MvPolynomial.C (x 1) else MvPolynomial.X l)
      (MvPolynomial.aeval (fun l : Fin 2 => if l = 0 then MvPolynomial.X l * MvPolynomial.C (x 0) else MvPolynomial.X l) R) =
    MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)) R := by
  rw [← AlgHom.comp_apply]; congr 1
  apply MvPolynomial.algHom_ext; intro l
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hl with rfl | rfl
  · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ↓reduceIte, map_mul,
      show (0 : Fin 2) ≠ 1 by decide, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]

private lemma rat_mul_hom_scale2 {k : Type*} [Field k] [CharZero k] (P Q : PlanePoly k)
    (f : PlaneFunc k) (hf : f = toFunc P / toFunc Q) (d₀ d₁ : ℤ) (x : Fin 2 → k) (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0)
    (hscale_axis : ∀ (j : Fin 2) (d : ℤ),
      (∀ s : k, s ≠ 0 → MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) P =
        s ^ d * MvPolynomial.eval (fun l => if l = j then s else 1) Q) →
      ∀ b : k, b ≠ 0 →
        toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C b else MvPolynomial.X l) P) /
          toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C b else MvPolynomial.X l) Q) =
        toFunc (MvPolynomial.C (b ^ d)) * f)
    (hd₀ : ∀ s : k, s ≠ 0 → MvPolynomial.eval (fun l : Fin 2 => if l = 0 then s else 1) P =
      s ^ d₀ * MvPolynomial.eval (fun l => if l = 0 then s else 1) Q)
    (hd₁ : ∀ s : k, s ≠ 0 → MvPolynomial.eval (fun l : Fin 2 => if l = 1 then s else 1) P =
      s ^ d₁ * MvPolynomial.eval (fun l => if l = 1 then s else 1) Q) :
    toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)) P) /
      toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)) Q) =
    toFunc (MvPolynomial.C (x 0 ^ d₀ * x 1 ^ d₁)) * f := by
  obtain ⟨e1, he1, hmap1⟩ := scale1_ringEquiv (x 1) hx1 1
  let lift1 : PlaneFunc k ≃+* PlaneFunc k :=
    IsLocalization.ringEquivOfRingEquiv (T := nonZeroDivisors (PlanePoly k)) (PlaneFunc k) (PlaneFunc k) e1 hmap1
  have hl_to : ∀ R : PlanePoly k, lift1 (toFunc R) =
      toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = 1 then MvPolynomial.X l * MvPolynomial.C (x 1) else MvPolynomial.X l) R) := fun R => by
    dsimp only [lift1, toFunc]
    rw [IsLocalization.ringEquivOfRingEquiv_apply, IsLocalization.map_eq]
    exact congr_arg (algebraMap (PlanePoly k) (PlaneFunc k)) (he1 R)
  have hl_C : lift1 (toFunc (MvPolynomial.C (x 0 ^ d₀))) = toFunc (MvPolynomial.C (x 0 ^ d₀)) := by
    rw [hl_to, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have h1 := congr_arg lift1 (hscale_axis 0 d₀ hd₀ (x 0) hx0)
  rw [map_div₀, map_mul, hl_to, hl_to, hl_C] at h1
  have h2 : lift1 f = toFunc (MvPolynomial.C (x 1 ^ d₁)) * f := by
    calc lift1 f = lift1 (toFunc P) / lift1 (toFunc Q) := by rw [hf, map_div₀]
      _ = toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = 1 then MvPolynomial.X l * MvPolynomial.C (x 1) else MvPolynomial.X l) P) /
            toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = 1 then MvPolynomial.X l * MvPolynomial.C (x 1) else MvPolynomial.X l) Q) := by
          rw [hl_to, hl_to]
      _ = toFunc (MvPolynomial.C (x 1 ^ d₁)) * f := hscale_axis 1 d₁ hd₁ (x 1) hx1
  rw [scale01_aeval_comp x P, scale01_aeval_comp x Q, h2] at h1
  rw [h1, ← mul_assoc, ← toFunc_mul (MvPolynomial.C (x 0 ^ d₀)) (MvPolynomial.C (x 1 ^ d₁)), ← MvPolynomial.C_mul]

set_option maxHeartbeats 600000 in
private lemma rat_mul_hom_scale_and_point {k : Type*} [Field k] [CharZero k] {P Q : PlanePoly k}
    (_hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ_rp : IsRelPrime P Q)
    (f : PlaneFunc k) (hf : f = toFunc P / toFunc Q)
    (hmul : ∀ (P' Q' : PlanePoly k), Q' ≠ 0 → IsRelPrime P' Q' → f = toFunc P' / toFunc Q' →
      ∀ t : Fin 2 → k, t 0 ≠ 0 → t 1 ≠ 0 → MvPolynomial.eval t Q' ≠ 0 →
        toFunc (MvPolynomial.aeval (fun i => MvPolynomial.X i * MvPolynomial.C (t i)) P') /
          toFunc (MvPolynomial.aeval (fun i => MvPolynomial.X i * MvPolynomial.C (t i)) Q') =
        f * toFunc (MvPolynomial.C (MvPolynomial.eval t P' / MvPolynomial.eval t Q')))
    (hunivar_zero : ∀ r : Polynomial k, (∀ s : k, r.eval s = 0) → r = 0)
    (hAt0_of_Pt0 : ∀ t : Fin 2 → k, (∀ l : Fin 2, t l ≠ 0) → MvPolynomial.eval t Q ≠ 0 →
      MvPolynomial.eval t P = 0 → False)
    (hsc_ne : ∀ (v : Fin 2 → k) (R : PlanePoly k), v 0 ≠ 0 → v 1 ≠ 0 → R ≠ 0 →
      MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (v l)) R ≠ 0)
    (hmul_eval : ∀ t u : Fin 2 → k, t 0 ≠ 0 → t 1 ≠ 0 → MvPolynomial.eval t Q ≠ 0 →
      MvPolynomial.eval (fun l => u l * t l) P * MvPolynomial.eval u Q * MvPolynomial.eval t Q =
      MvPolynomial.eval u P * MvPolynomial.eval t P * MvPolynomial.eval (fun l => u l * t l) Q)
    (d₀ d₁ : ℤ)
    (hd₀ : ∀ s : k, s ≠ 0 → MvPolynomial.eval (fun l : Fin 2 => if l = 0 then s else 1) P =
      s ^ d₀ * MvPolynomial.eval (fun l : Fin 2 => if l = 0 then s else 1) Q)
    (hd₁ : ∀ s : k, s ≠ 0 → MvPolynomial.eval (fun l : Fin 2 => if l = 1 then s else 1) P =
      s ^ d₁ * MvPolynomial.eval (fun l : Fin 2 => if l = 1 then s else 1) Q) :
    ∀ x : Fin 2 → k, x 0 ≠ 0 → x 1 ≠ 0 → MvPolynomial.eval x Q ≠ 0 →
      MvPolynomial.eval x P = x 0 ^ d₀ * x 1 ^ d₁ * MvPolynomial.eval x Q := by
  have hscale_axis : ∀ (j : Fin 2) (d : ℤ),
      (∀ s : k, s ≠ 0 → MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) P =
        s ^ d * MvPolynomial.eval (fun l => if l = j then s else 1) Q) →
      ∀ b : k, b ≠ 0 →
        toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C b else MvPolynomial.X l) P) /
          toFunc (MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.X l * MvPolynomial.C b else MvPolynomial.X l) Q) =
        toFunc (MvPolynomial.C (b ^ d)) * f := fun j d hd b hb =>
    rat_mul_hom_scale_axis hQ hPQ_rp f hf hmul hunivar_zero hAt0_of_Pt0 j d hd b hb
  have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
  have hpoint : ∀ x : Fin 2 → k, x 0 ≠ 0 → x 1 ≠ 0 → MvPolynomial.eval x Q ≠ 0 →
      MvPolynomial.eval x P = x 0 ^ d₀ * x 1 ^ d₁ * MvPolynomial.eval x Q := fun x hx0 hx1 hxQ => by
    obtain ⟨P0, Q0, hQ0, hf0_eq0⟩ := eq_ofFrac_of_toFunc_eq f
    have hf0_eq : f = toFunc P0 / toFunc Q0 := hf0_eq0
    have hPQ_eq : P * Q0 = P0 * Q := by
      apply toFunc_injective
      have h := congr_arg (· * toFunc Q * toFunc Q0) hf0_eq
      rw [hf, div_mul_cancel₀ _ hQF] at h
      simp only [toFunc_mul]
      field_simp [toFunc_ne_zero_iff.mpr hQ0] at h ⊢
      linear_combination h
    have hQx_ne : MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)) Q ≠ 0 :=
      hsc_ne x Q hx0 hx1 hQ
    have hQ0x_ne : MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)) Q0 ≠ 0 :=
      hsc_ne x Q0 hx0 hx1 hQ0
    have hgood : ∃ y : Fin 2 → k, y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ MvPolynomial.eval y Q ≠ 0 ∧ MvPolynomial.eval y Q0 ≠ 0 ∧
        MvPolynomial.eval (fun l => y l * x l) Q ≠ 0 ∧ MvPolynomial.eval (fun l => y l * x l) Q0 ≠ 0 := by
      by_contra hno_y; push Not at hno_y
      have hprod : MvPolynomial.X 0 * MvPolynomial.X 1 * Q * Q0 *
          (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)) Q *
           MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)) Q0) = 0 := by
        refine mvPoly_eq_zero_of_eval_eq_zero _ fun y => ?_
        rw [map_mul, map_mul, map_mul, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
        by_cases hy0 : y 0 = 0
        · simp only [hy0, zero_mul]
        · by_cases hy1 : y 1 = 0
          · simp only [hy1, mul_zero, zero_mul]
          · by_cases hyQ : MvPolynomial.eval y Q = 0
            · simp only [hyQ, mul_zero, zero_mul]
            · by_cases hyQ0 : MvPolynomial.eval y Q0 = 0
              · simp only [hyQ0, mul_zero, zero_mul]
              · by_cases hxyQ : MvPolynomial.eval (fun l => y l * x l) Q = 0
                · rw [plane_hgen_sc x Q y, hxyQ]; ring
                · rw [plane_hgen_sc x Q0 y, hno_y y hy0 hy1 hyQ hyQ0 hxyQ]; ring
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)) hQ) hQ0)
        (mul_ne_zero hQx_ne hQ0x_ne) hprod
    obtain ⟨y, hy0, hy1, hyQ, hyQ0, hxyQ, hxyQ0⟩ := hgood
    let z : Fin 2 → k := fun l => y l * x l
    have hz0 : z 0 ≠ 0 := mul_ne_zero hy0 hx0
    have hz1 : z 1 ≠ 0 := mul_ne_zero hy1 hx1
    have hyP : MvPolynomial.eval y P ≠ 0 := fun h0 => hAt0_of_Pt0 y (fun l => by fin_cases l <;> assumption) hyQ h0
    have hzP : MvPolynomial.eval z P ≠ 0 := fun h0 => hAt0_of_Pt0 z (fun l => by fin_cases l <;> assumption) hxyQ h0
    have hyP0 : MvPolynomial.eval y P0 ≠ 0 := fun h0 => by
      have := congr_arg (MvPolynomial.eval y) hPQ_eq; simp only [map_mul, h0, zero_mul] at this
      exact mul_ne_zero hyP hyQ0 this
    have hzP0 : MvPolynomial.eval z P0 ≠ 0 := fun h0 => by
      have := congr_arg (MvPolynomial.eval z) hPQ_eq; simp only [map_mul, h0, zero_mul] at this
      exact mul_ne_zero hzP hxyQ0 this
    have hPtinv_id : MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) P * Q0 =
        MvPolynomial.C ((x 0)⁻¹ ^ d₀ * (x 1)⁻¹ ^ d₁) * MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) Q * P0 := by
      apply toFunc_injective
      have hQ0F : toFunc Q0 ≠ 0 := toFunc_ne_zero_iff.mpr hQ0
      have h := congr_arg (· * toFunc Q0) (rat_mul_hom_scale2 P Q f hf d₀ d₁ (fun l => (x l)⁻¹) (inv_ne_zero hx0) (inv_ne_zero hx1) hscale_axis hd₀ hd₁)
      rw [hf0_eq] at h
      have hQtinvF : toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) Q) ≠ 0 :=
        toFunc_ne_zero_iff.mpr (hsc_ne _ Q (inv_ne_zero hx0) (inv_ne_zero hx1) hQ)
      have h2 := congr_arg (· * (toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) Q) * toFunc Q0)) h
      have hL : toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) P) /
          toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) Q) * toFunc Q0 *
          (toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) Q) * toFunc Q0) =
          toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) P) * toFunc Q0 * toFunc Q0 := by
        calc _ = (toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) P) /
              toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) Q) *
              toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) Q)) * (toFunc Q0 * toFunc Q0) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hQtinvF]; ring
      have hR : toFunc (MvPolynomial.C ((x 0)⁻¹ ^ d₀ * (x 1)⁻¹ ^ d₁)) * (toFunc P0 / toFunc Q0) * toFunc Q0 *
          (toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) Q) * toFunc Q0) =
          toFunc (MvPolynomial.C ((x 0)⁻¹ ^ d₀ * (x 1)⁻¹ ^ d₁)) * toFunc P0 *
          toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) Q) * toFunc Q0 := by
        calc _ = (toFunc (MvPolynomial.C ((x 0)⁻¹ ^ d₀ * (x 1)⁻¹ ^ d₁)) * (toFunc P0 / toFunc Q0 * toFunc Q0)) *
              (toFunc (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (x l)⁻¹) Q) * toFunc Q0) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hQ0F]; ring
      rw [hL, hR] at h2
      have h1 := mul_right_cancel₀ hQ0F h2
      simpa only [toFunc_mul, mul_comm, mul_left_comm, mul_assoc] using h1
    have hev_z := congr_arg (MvPolynomial.eval z) hPtinv_id
    have hz_eq : (fun l : Fin 2 => z l * (x l)⁻¹) = y := by
      ext l; dsimp only [z]; rw [mul_assoc, mul_inv_cancel₀ (by fin_cases l <;> assumption), mul_one]
    rw [map_mul, map_mul, map_mul, MvPolynomial.eval_C, plane_hgen_sc, plane_hgen_sc, hz_eq] at hev_z
    have hmul_xy := hmul_eval x y hx0 hx1 hxQ
    have hzx_rat : MvPolynomial.eval z P * MvPolynomial.eval y Q * MvPolynomial.eval x Q =
        (MvPolynomial.eval x P / MvPolynomial.eval x Q) * MvPolynomial.eval z Q * MvPolynomial.eval y P * MvPolynomial.eval x Q := by
      have h1 : MvPolynomial.eval z P * MvPolynomial.eval y Q * MvPolynomial.eval x Q =
          MvPolynomial.eval y P * MvPolynomial.eval x P * MvPolynomial.eval z Q := hmul_xy
      rw [h1]
      calc MvPolynomial.eval y P * MvPolynomial.eval x P * MvPolynomial.eval z Q
          = MvPolynomial.eval y P * (MvPolynomial.eval z Q * MvPolynomial.eval x P) := by ring
        _ = ((MvPolynomial.eval x P / MvPolynomial.eval x Q) * MvPolynomial.eval x Q) *
            (MvPolynomial.eval z Q * MvPolynomial.eval y P) := by rw [div_mul_cancel₀ _ hxQ]; ring
        _ = (MvPolynomial.eval x P / MvPolynomial.eval x Q) * MvPolynomial.eval z Q * MvPolynomial.eval y P * MvPolynomial.eval x Q := by ring
    have hratio_zx : MvPolynomial.eval z P * MvPolynomial.eval y Q = (MvPolynomial.eval x P / MvPolynomial.eval x Q) * MvPolynomial.eval z Q * MvPolynomial.eval y P :=
      mul_right_cancel₀ hxQ hzx_rat
    have hratio_zy : MvPolynomial.eval y P * MvPolynomial.eval z Q0 = ((x 0)⁻¹ ^ d₀ * (x 1)⁻¹ ^ d₁) * MvPolynomial.eval y Q * MvPolynomial.eval z P0 := by
      rw [hev_z]
    have hPQ_z : MvPolynomial.eval z P * MvPolynomial.eval z Q0 = MvPolynomial.eval z P0 * MvPolynomial.eval z Q := by
      have := congr_arg (MvPolynomial.eval z) hPQ_eq; simpa only [map_mul] using this
    have hαc : MvPolynomial.eval y P * MvPolynomial.eval z Q0 * MvPolynomial.eval x P =
        MvPolynomial.eval z P0 * MvPolynomial.eval y Q * MvPolynomial.eval x Q := by
      have h1 : (MvPolynomial.eval y P * MvPolynomial.eval x P / (MvPolynomial.eval y Q * MvPolynomial.eval x Q)) * MvPolynomial.eval z Q * MvPolynomial.eval z Q0 =
          MvPolynomial.eval z P0 * MvPolynomial.eval z Q := by
        rw [← hPQ_z]
        field_simp [hyQ, hxQ, hxyQ]
        linear_combination -MvPolynomial.eval z Q0 * hmul_xy
      have h2 : MvPolynomial.eval y P * MvPolynomial.eval z Q0 * MvPolynomial.eval x P =
          MvPolynomial.eval z P0 * MvPolynomial.eval y Q * MvPolynomial.eval x Q := by
        have hne_z : MvPolynomial.eval z Q ≠ 0 := hxyQ
        have h1' : (MvPolynomial.eval y P * MvPolynomial.eval x P / (MvPolynomial.eval y Q * MvPolynomial.eval x Q)) * MvPolynomial.eval z Q0 =
            MvPolynomial.eval z P0 := mul_right_cancel₀ hne_z (by linear_combination h1)
        rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hyQ hxQ)] at h1'
        linear_combination h1'
      exact h2
    have hc_xP : ((x 0)⁻¹ ^ d₀ * (x 1)⁻¹ ^ d₁) * MvPolynomial.eval x P = MvPolynomial.eval x Q := by
      exact mul_left_cancel₀ (mul_ne_zero hyQ hzP0) (by linear_combination hαc - MvPolynomial.eval x P * hratio_zy)
    have hc_inv : MvPolynomial.eval x Q * (x 0 ^ d₀ * x 1 ^ d₁) = MvPolynomial.eval x P := by
      have h0 : (x 0)⁻¹ ^ d₀ * x 0 ^ d₀ = 1 := by rw [← mul_zpow, inv_mul_cancel₀ hx0, one_zpow]
      have h1' : (x 1)⁻¹ ^ d₁ * x 1 ^ d₁ = 1 := by rw [← mul_zpow, inv_mul_cancel₀ hx1, one_zpow]
      calc MvPolynomial.eval x Q * (x 0 ^ d₀ * x 1 ^ d₁)
          = ((x 0)⁻¹ ^ d₀ * (x 1)⁻¹ ^ d₁ * MvPolynomial.eval x P) * (x 0 ^ d₀ * x 1 ^ d₁) := by rw [hc_xP]
        _ = MvPolynomial.eval x P * ((x 0)⁻¹ ^ d₀ * x 0 ^ d₀) * ((x 1)⁻¹ ^ d₁ * x 1 ^ d₁) := by ring
        _ = MvPolynomial.eval x P := by rw [h0, h1', mul_one, mul_one]
    rw [← hc_inv]; ring
  exact fun x hx0 hx1 hxQ => hpoint x hx0 hx1 hxQ

private lemma rat_mul_hom_of_point {k : Type*} [Field k] [CharZero k] (P Q : PlanePoly k)
    (hQ : Q ≠ 0) (f : PlaneFunc k) (hf : f = toFunc P / toFunc Q)
    (d₀ d₁ : ℤ)
    (hpoint : ∀ x : Fin 2 → k, x 0 ≠ 0 → x 1 ≠ 0 → MvPolynomial.eval x Q ≠ 0 →
      MvPolynomial.eval x P = x 0 ^ d₀ * x 1 ^ d₁ * MvPolynomial.eval x Q) :
    ∃ (c : k) (k₀ k₁ : ℤ), f = toFunc (MvPolynomial.C c) * intPowFunc (MvPolynomial.X 0) k₀ *
      intPowFunc (MvPolynomial.X 1) k₁ := by
  have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ

  -- Now deduce `f = intPowFunc (X 0) d₀ * intPowFunc (X 1) d₁` directly from `hpoint`!
  have hX0F : toFunc (MvPolynomial.X (R := k) 0 : PlanePoly k) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero 0)
  have hX1F : toFunc (MvPolynomial.X (R := k) 1 : PlanePoly k) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero 1)
  let m₀ : ℕ := (-d₀).toNat; let m₁ : ℕ := (-d₁).toNat
  let n₀ : ℕ := d₀.toNat; let n₁ : ℕ := d₁.toNat
  let E0 : PlanePoly k := match d₀ with | Int.ofNat _ => 1 | Int.negSucc _ => MvPolynomial.X 0 ^ m₀
  let E1 : PlanePoly k := match d₁ with | Int.ofNat _ => 1 | Int.negSucc _ => MvPolynomial.X 1 ^ m₁
  have hE0_eq : toFunc (MvPolynomial.X (R := k) 0 ^ n₀ : PlanePoly k) = toFunc E0 * intPowFunc (MvPolynomial.X (R := k) 0) d₀ := by
    cases d₀ with
    | ofNat m => simp [E0, n₀, intPowFunc_ofNat, toFunc_one]
    | negSucc m =>
      simp only [E0, m₀, n₀, Int.negSucc_eq]
      have hnat : (- -(↑m + 1 : ℤ)).toNat = m + 1 := by rw [neg_neg]; exact Int.toNat_natCast (m + 1)
      have hnat0 : (-(↑m + 1 : ℤ)).toNat = 0 := by omega
      have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
      rw [hnat, hnat0, pow_zero, toFunc_one,
          ← intPowFunc_ofNat (MvPolynomial.X (R := k) 0) (m + 1), hm1, intPowFunc_neg]
      exact (mul_inv_cancel₀ (by dsimp only [intPowFunc]; exact zpow_ne_zero _ hX0F)).symm
  have hE1_eq : toFunc (MvPolynomial.X (R := k) 1 ^ n₁ : PlanePoly k) = toFunc E1 * intPowFunc (MvPolynomial.X (R := k) 1) d₁ := by
    cases d₁ with
    | ofNat m => simp [E1, n₁, intPowFunc_ofNat, toFunc_one]
    | negSucc m =>
      simp only [E1, m₁, n₁, Int.negSucc_eq]
      have hnat : (- -(↑m + 1 : ℤ)).toNat = m + 1 := by rw [neg_neg]; exact Int.toNat_natCast (m + 1)
      have hnat0 : (-(↑m + 1 : ℤ)).toNat = 0 := by omega
      have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
      rw [hnat, hnat0, pow_zero, toFunc_one,
          ← intPowFunc_ofNat (MvPolynomial.X (R := k) 1) (m + 1), hm1, intPowFunc_neg]
      exact (mul_inv_cancel₀ (by dsimp only [intPowFunc]; exact zpow_ne_zero _ hX1F)).symm
  have hE0_ne : E0 ≠ 0 := by cases d₀ <;> simp [E0, MvPolynomial.X_ne_zero]
  have hE1_ne : E1 ≠ 0 := by cases d₁ <;> simp [E1, MvPolynomial.X_ne_zero]
  let Fpoly : PlanePoly k := (E0 * E1) * P - (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁) * Q
  have hF0 : Fpoly = 0 := by
    have hprod0 : MvPolynomial.X 0 * MvPolynomial.X 1 * Q * Fpoly = 0 :=
      mvPoly_eq_zero_of_eval_eq_zero _ fun x => by
        rw [map_mul, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
        by_cases hx0 : x 0 = 0; · rw [hx0, zero_mul, zero_mul, zero_mul]
        · by_cases hx1 : x 1 = 0; · rw [hx1, mul_zero, zero_mul, zero_mul]
          · by_cases hxQ : MvPolynomial.eval x Q = 0
            · rw [hxQ, mul_zero, zero_mul]
            · simp only [Fpoly, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
              have hE0_ev : MvPolynomial.eval x E0 * x 0 ^ d₀ = x 0 ^ n₀ := by
                cases d₀ with
                | ofNat m => simp [E0, n₀]
                | negSucc m =>
                  simp only [E0, m₀, n₀, map_pow, MvPolynomial.eval_X, Int.negSucc_eq, neg_neg]
                  have hnat : (↑m + 1 : ℤ).toNat = m + 1 := by omega
                  have hnat0 : (-(↑m + 1 : ℤ)).toNat = 0 := by omega
                  have h1 : x 0 ^ ((m : ℤ) + 1) * x 0 ^ (-((m : ℤ) + 1)) = 1 := by
                    rw [← zpow_add₀ hx0, add_neg_cancel, zpow_zero]
                  rw [hnat, hnat0, pow_zero]
                  have h2 : x 0 ^ (m + 1 : ℕ) = x 0 ^ ((m : ℤ) + 1) := by rw [← zpow_natCast, Nat.cast_add, Nat.cast_one]
                  rw [h2]; exact h1
              have hE1_ev : MvPolynomial.eval x E1 * x 1 ^ d₁ = x 1 ^ n₁ := by
                cases d₁ with
                | ofNat m => simp [E1, n₁]
                | negSucc m =>
                  simp only [E1, m₁, n₁, map_pow, MvPolynomial.eval_X, Int.negSucc_eq, neg_neg]
                  have hnat : (↑m + 1 : ℤ).toNat = m + 1 := by omega
                  have hnat0 : (-(↑m + 1 : ℤ)).toNat = 0 := by omega
                  have h1 : x 1 ^ ((m : ℤ) + 1) * x 1 ^ (-((m : ℤ) + 1)) = 1 := by
                    rw [← zpow_add₀ hx1, add_neg_cancel, zpow_zero]
                  rw [hnat, hnat0, pow_zero]
                  have h2 : x 1 ^ (m + 1 : ℕ) = x 1 ^ ((m : ℤ) + 1) := by rw [← zpow_natCast, Nat.cast_add, Nat.cast_one]
                  rw [h2]; exact h1
              have hsub0 : (MvPolynomial.eval x E0 * MvPolynomial.eval x E1) * MvPolynomial.eval x P -
                  (x 0 ^ n₀ * x 1 ^ n₁) * MvPolynomial.eval x Q = 0 := by
                rw [hpoint x hx0 hx1 hxQ]
                calc (MvPolynomial.eval x E0 * MvPolynomial.eval x E1) * (x 0 ^ d₀ * x 1 ^ d₁ * MvPolynomial.eval x Q) -
                      (x 0 ^ n₀ * x 1 ^ n₁) * MvPolynomial.eval x Q
                    = (MvPolynomial.eval x E0 * x 0 ^ d₀) * (MvPolynomial.eval x E1 * x 1 ^ d₁) * MvPolynomial.eval x Q -
                      (x 0 ^ n₀ * x 1 ^ n₁) * MvPolynomial.eval x Q := by ring
                  _ = (x 0 ^ n₀ * x 1 ^ n₁) * MvPolynomial.eval x Q -
                      (x 0 ^ n₀ * x 1 ^ n₁) * MvPolynomial.eval x Q := by rw [hE0_ev, hE1_ev]
                  _ = 0 := sub_self _
              rw [hsub0, mul_zero]
    exact (mul_eq_zero.mp hprod0).resolve_left
      (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)) hQ)
  refine ⟨1, d₀, d₁, ?_⟩
  have h0 := congr_arg toFunc hF0
  rw [toFunc_zero] at h0
  simp only [Fpoly, toFunc_sub, toFunc_mul, hE0_eq, hE1_eq] at h0
  have hE01F : toFunc E0 * toFunc E1 ≠ 0 :=
    mul_ne_zero (toFunc_ne_zero_iff.mpr hE0_ne) (toFunc_ne_zero_iff.mpr hE1_ne)
  have hEq : toFunc P = toFunc Q * intPowFunc (MvPolynomial.X 0) d₀ * intPowFunc (MvPolynomial.X 1) d₁ := by
    apply mul_right_cancel₀ hE01F
    calc toFunc P * (toFunc E0 * toFunc E1)
        = (toFunc E0 * toFunc E1) * toFunc P := mul_comm _ _
      _ = (toFunc E0 * intPowFunc (MvPolynomial.X 0) d₀ * (toFunc E1 * intPowFunc (MvPolynomial.X 1) d₁)) *
          toFunc Q := sub_eq_zero.mp h0
      _ = toFunc Q * intPowFunc (MvPolynomial.X 0) d₀ * intPowFunc (MvPolynomial.X 1) d₁ * (toFunc E0 * toFunc E1) := by ring
  rw [hf, map_one, toFunc_one, one_mul, div_eq_iff hQF, hEq]; ring

set_option maxHeartbeats 1200000 in
/-- Classification of multiplicative rational functions `f : PlaneFunc k` satisfying
`f(X * t) = f(X) * f(t)` for all `t ∈ (k^*)^2` off poles of `Q`: `f = c * X 0^k₀ * X 1^k₁`. -/
lemma rat_mul_hom_eq_monom {k : Type*} [Field k] [CharZero k] (f : PlaneFunc k)
    (hmul : ∀ (P Q : PlanePoly k), Q ≠ 0 → IsRelPrime P Q → f = toFunc P / toFunc Q →
      ∀ t : Fin 2 → k, t 0 ≠ 0 → t 1 ≠ 0 → MvPolynomial.eval t Q ≠ 0 →
        toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) P) /
          toFunc (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i * MvPolynomial.C (t i)) Q) =
        f * toFunc (MvPolynomial.C (MvPolynomial.eval t P / MvPolynomial.eval t Q))) :
    ∃ (c : k) (k₀ k₁ : ℤ), f = toFunc (MvPolynomial.C c) * intPowFunc (MvPolynomial.X 0) k₀ *
      intPowFunc (MvPolynomial.X 1) k₁ := by
  classical
  by_cases hf0 : f = 0
  · exact ⟨0, 0, 0, by rw [hf0, map_zero, toFunc_zero, intPowFunc_zero, intPowFunc_zero, mul_one, mul_one]⟩
  · obtain ⟨P, Q, hQ, hf, hPQ_rp⟩ := exists_relPrime_frac f
    have hP : P ≠ 0 := fun h0 => hf0 (by rw [hf, h0, toFunc_zero, zero_div])
    have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
    have hPQ_ne : P * Q ≠ 0 := mul_ne_zero hP hQ
    have hev_mul : ∀ (R : PlanePoly k) (t y : Fin 2 → k),
        MvPolynomial.eval y (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (t l)) R) =
        MvPolynomial.eval (fun l : Fin 2 => y l * t l) R := by
      intro R t y
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | mul_X u l hu =>
        rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, map_mul, MvPolynomial.eval_X,
            MvPolynomial.eval_C, ← mul_assoc, MvPolynomial.eval_X, mul_assoc]
    have hev_u : ∀ (t : Polynomial k) (v : Fin 2 → k), MvPolynomial.eval v (univarToPlane t) = t.eval (v 1) := fun t v => by
      induction t using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb, Polynomial.eval_add]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univarToPlane_C, univarToPlane_X,
            map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    have hunivar_zero : ∀ r : Polynomial k, (∀ s : k, r.eval s = 0) → r = 0 := fun r h => by
      have hu : univarToPlane r = 0 := mvPoly_eq_zero_of_eval_eq_zero _ fun v => by rw [hev_u]; exact h (v 1)
      have hru : ∀ t : Polynomial k, univarOfPlane (univarToPlane t) = t := fun t => by
        induction t using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univarToPlane_C, univarToPlane_X,
              map_mul, map_pow, univarOfPlane_C, univarOfPlane_X1, Polynomial.C_mul_X_pow_eq_monomial]
      have h0 : univarOfPlane (univarToPlane r) = univarOfPlane (0 : PlanePoly k) := congr_arg univarOfPlane hu
      rw [hru r, map_zero] at h0; exact h0
    have hsc_ne : ∀ (v : Fin 2 → k) (R : PlanePoly k), v 0 ≠ 0 → v 1 ≠ 0 → R ≠ 0 →
        MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (v l)) R ≠ 0 := fun v R hv0 hv1 hR h0 => by
      have hcomp : MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (v l)⁻¹)
          (MvPolynomial.aeval (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (v l)) R) = R := by
        rw [← AlgHom.comp_apply]
        have hcid : (MvPolynomial.aeval (R := k) (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (v l)⁻¹)).comp
            (MvPolynomial.aeval (R := k) (fun l : Fin 2 => MvPolynomial.X l * MvPolynomial.C (v l))) = AlgHom.id k (PlanePoly k) := by
          apply MvPolynomial.algHom_ext; intro l
          simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          have hvl : v l ≠ 0 := by fin_cases l <;> assumption
          rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hvl, map_one, mul_one]
        rw [hcid]; rfl
      rw [h0, map_zero] at hcomp; exact hR hcomp.symm
    have hAt0_of_Pt0 : ∀ (t : Fin 2 → k), (∀ l : Fin 2, t l ≠ 0) → MvPolynomial.eval t Q ≠ 0 →
        MvPolynomial.eval t P = 0 → False := fun t ht htQ htP0 => by
      let σt : Fin 2 → PlanePoly k := fun l => MvPolynomial.X l * MvPolynomial.C (t l)
      have hQtF' : toFunc (MvPolynomial.aeval σt Q) ≠ 0 := toFunc_ne_zero_iff.mpr (hsc_ne t Q (ht 0) (ht 1) hQ)
      have h1 := hmul P Q hQ hPQ_rp hf t (ht 0) (ht 1) htQ
      rw [hf, htP0, zero_div, map_zero, toFunc_zero, mul_zero, div_eq_zero_iff] at h1
      have hPt0 : MvPolynomial.aeval σt P = 0 := toFunc_injective ((h1.resolve_right hQtF').trans toFunc_zero.symm)
      let σinv : Fin 2 → PlanePoly k := fun l => MvPolynomial.X l * MvPolynomial.C (t l)⁻¹
      have hP0 : MvPolynomial.aeval σinv (MvPolynomial.aeval σt P) = P := by
        rw [← AlgHom.comp_apply]
        have hcid : (MvPolynomial.aeval (R := k) σinv).comp (MvPolynomial.aeval (R := k) σt) = AlgHom.id k (PlanePoly k) := by
          apply MvPolynomial.algHom_ext; intro l
          simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, σinv, σt, map_mul,
            MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          rw [mul_assoc, ← map_mul, inv_mul_cancel₀ (ht l), map_one, mul_one]
        rw [hcid]; rfl
      rw [hPt0, map_zero] at hP0; exact hP hP0.symm
    have hmul_eval : ∀ (t u : Fin 2 → k), t 0 ≠ 0 → t 1 ≠ 0 → MvPolynomial.eval t Q ≠ 0 →
        MvPolynomial.eval (fun l => u l * t l) P * MvPolynomial.eval u Q * MvPolynomial.eval t Q =
        MvPolynomial.eval u P * MvPolynomial.eval t P * MvPolynomial.eval (fun l => u l * t l) Q := fun t u ht0 ht1 htQ => by
      let σt : Fin 2 → PlanePoly k := fun l => MvPolynomial.X l * MvPolynomial.C (t l)
      have hPtQ : MvPolynomial.aeval σt P * Q =
          MvPolynomial.C (MvPolynomial.eval t P / MvPolynomial.eval t Q) * P * MvPolynomial.aeval σt Q :=
        plane_hPtQ_poly hQ hPQ_rp f hf hmul t ht0 ht1 htQ
      have hev := congr_arg (MvPolynomial.eval u) hPtQ
      rw [map_mul, map_mul, map_mul, MvPolynomial.eval_C, hev_mul P t u, hev_mul Q t u] at hev
      calc MvPolynomial.eval (fun l => u l * t l) P * MvPolynomial.eval u Q * MvPolynomial.eval t Q
          = ((MvPolynomial.eval t P / MvPolynomial.eval t Q) * MvPolynomial.eval u P *
              MvPolynomial.eval (fun l => u l * t l) Q) * MvPolynomial.eval t Q := congr_arg (· * MvPolynomial.eval t Q) hev
        _ = MvPolynomial.eval u P * ((MvPolynomial.eval t P / MvPolynomial.eval t Q) * MvPolynomial.eval t Q) *
              MvPolynomial.eval (fun l => u l * t l) Q := by ring
        _ = MvPolynomial.eval u P * MvPolynomial.eval t P * MvPolynomial.eval (fun l => u l * t l) Q := by
            rw [div_mul_cancel₀ _ htQ]
    let A : Fin 2 → PlanePoly k := fun j => MvPolynomial.pderiv j P * Q - P * MvPolynomial.pderiv j Q
    let uj : Fin 2 → PlanePoly k →ₐ[k] PlanePoly k := fun j =>
      MvPolynomial.aeval (fun l : Fin 2 => if l = j then MvPolynomial.C (1 : k) * MvPolynomial.X 1 else MvPolynomial.C 1)
    have hev_uj_gen : ∀ (j : Fin 2) (R : PlanePoly k) (y : Fin 2 → k),
        MvPolynomial.eval y (uj j R) = MvPolynomial.eval (fun l : Fin 2 => if l = j then y 1 else 1) R := fun j R y => by
      induction R using MvPolynomial.induction_on with
      | C c => simp [uj]
      | add u v hu hv => simp only [map_add, hu, hv]
      | mul_X u l hu =>
        rw [map_mul, map_mul, map_mul, hu]; dsimp only [uj]; simp only [MvPolynomial.aeval_X]
        fin_cases l <;> fin_cases j <;> simp [Fin.mk_one, mul_one]
    have hev_uop : ∀ (p : PlanePoly k) (s : k), (univarOfPlane p).eval s = MvPolynomial.eval ![0, s] p := fun p s => by
      induction p using MvPolynomial.induction_on with
      | C c => simp [univarOfPlane_C]
      | add u v hu hv => rw [map_add, Polynomial.eval_add, map_add, hu, hv]
      | mul_X u l hu =>
        rw [map_mul, Polynomial.eval_mul, map_mul, hu]; fin_cases l
        · simp [univarOfPlane_X0, MvPolynomial.eval_X]
        · simp [univarOfPlane_X1, MvPolynomial.eval_X]
    have hev_σ1 : ∀ (j : Fin 2) (R : PlanePoly k) (s : k), (univarOfPlane (uj j R)).eval s =
        MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) R := fun j R s => by
      rw [hev_uop, hev_uj_gen]; simp
    have haxis_1d : ∀ (p q : Polynomial k), q ≠ 0 → p ≠ 0 →
        (∀ r s : k, r ≠ 0 → s ≠ 0 → q.eval r ≠ 0 → q.eval s ≠ 0 → q.eval (r * s) ≠ 0 →
          p.eval (r * s) * q.eval r * q.eval s = p.eval r * p.eval s * q.eval (r * s)) →
        ∃ d : ℤ, ∀ s : k, s ≠ 0 → s ^ d * p.eval s = q.eval s := fun p q hq hp h1 =>
      univar_mul_hom_eq_zpow hunivar_zero p q hq hp h1
    have h1d_coord : ∀ (j : Fin 2), A j ≠ 0 →
        ∃ d : ℤ, ∀ s : k, s ≠ 0 →
          s ^ d * MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) P =
          MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) Q := fun j hAj => by
      let p : Polynomial k := univarOfPlane (uj j P)
      let q : Polynomial k := univarOfPlane (uj j Q)
      have hq_ne : q ≠ 0 := fun h0 => by
        obtain ⟨s, _, hs⟩ := plane_mul_hom_exists_line_one hQ hPQ_rp f hf hmul hunivar_zero j
        have := congr_arg (Polynomial.eval s) h0; rw [hev_σ1, Polynomial.eval_zero] at this; exact hs this
      have hp_ne : p ≠ 0 := fun h0 => by
        obtain ⟨s, hs0, hs⟩ := plane_mul_hom_exists_line_one hQ hPQ_rp f hf hmul hunivar_zero j
        have hPs : MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) P = 0 := by
          have := congr_arg (Polynomial.eval s) h0; rw [hev_σ1, Polynomial.eval_zero] at this; exact this
        exact hAt0_of_Pt0 (fun l => if l = j then s else 1) (fun l => by split_ifs <;> [exact hs0; exact one_ne_zero]) hs hPs
      have hmul1 : ∀ r s : k, r ≠ 0 → s ≠ 0 → q.eval r ≠ 0 → q.eval s ≠ 0 → q.eval (r * s) ≠ 0 →
          p.eval (r * s) * q.eval r * q.eval s = p.eval r * p.eval s * q.eval (r * s) := fun r s hr0 hs0 hqr hqs hqrs => by
        dsimp only [p, q] at hqr hqs hqrs ⊢; simp only [hev_σ1] at hqr hqs hqrs ⊢
        have ht_ne : ∀ a : k, a ≠ 0 → ∀ l : Fin 2, (if l = j then a else (1 : k)) ≠ 0 := fun a ha l => by split_ifs <;> [exact ha; exact one_ne_zero]
        have h1 := hmul_eval (fun l => if l = j then r else 1) (fun l => if l = j then s else 1) (ht_ne r hr0 0) (ht_ne r hr0 1) hqr
        have hprod_eq : (fun l : Fin 2 => (if l = j then s else 1) * if l = j then r else 1) = (fun l : Fin 2 => if l = j then r * s else 1) := by
          ext l; split_ifs <;> ring
        rw [hprod_eq] at h1; linear_combination h1
      obtain ⟨d, hd⟩ := haxis_1d p q hq_ne hp_ne hmul1
      exact ⟨d, fun s hs => by have h1 := hd s hs; dsimp only [p, q] at h1; simpa only [hev_σ1] using h1⟩
    have hpderiv_dep : ∀ (i : Fin 2) (R : PlanePoly k), MvPolynomial.pderiv i R = 0 →
        ∀ x y : Fin 2 → k, (∀ l : Fin 2, l ≠ i → x l = y l) → MvPolynomial.eval x R = MvPolynomial.eval y R := fun i R hR x y hxy => by
      have hcoeff : ∀ s ∈ R.support, s i = 0 := fun s hs => by
        have hc := congr_arg (fun p : PlanePoly k => p.coeff (s - Finsupp.single i 1)) hR
        rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
        by_contra hne
        have hsub := finsupp_add_sub_single_plane2 i s (by omega)
        have h1s : ((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i) + 1 = s i := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) hsub.2
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at this; exact this
        have hcast : ((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : k) + 1 = (s i : k) := by exact_mod_cast h1s
        rw [hsub.2, hcast] at hc
        exact (mul_eq_zero.mp hc).elim (MvPolynomial.mem_support_iff.mp hs) (fun h0 => Nat.cast_ne_zero.mpr (by omega) h0)
      conv_lhs => rw [R.as_sum]
      conv_rhs => rw [R.as_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsi : s i = 0 := hcoeff s hs
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, Fin.prod_univ_two]
      have hj : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hj with rfl | rfl
      · simp [hsi, hxy 1 (by decide)]
      · simp [hsi, hxy 0 (by decide)]
    have haxis : ∀ j : Fin 2, ∃ dj : ℤ, ∀ s : k, s ≠ 0 →
        MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) P =
        s ^ dj * MvPolynomial.eval (fun l : Fin 2 => if l = j then s else 1) Q := fun j => by
      by_cases hAj : A j = 0
      · obtain ⟨b0, hb0, hbQ⟩ := plane_mul_hom_exists_line_one hQ hPQ_rp f hf hmul hunivar_zero j
        have heq_j : MvPolynomial.pderiv j P * Q = P * MvPolynomial.pderiv j Q := sub_eq_zero.mp hAj
        have hpj : MvPolynomial.pderiv j P = 0 :=
          mvPoly_pderiv_eq_zero_of_dvd_self j (IsRelPrime.dvd_of_dvd_mul_right hPQ_rp ⟨MvPolynomial.pderiv j Q, heq_j⟩)
        have hqj : MvPolynomial.pderiv j Q = 0 :=
          mvPoly_pderiv_eq_zero_of_dvd_self j (IsRelPrime.dvd_of_dvd_mul_right (isRelPrime_symm_plane2 hPQ_rp) ⟨MvPolynomial.pderiv j P, by linear_combination -heq_j⟩)
        have h1Q : MvPolynomial.eval (fun l : Fin 2 => if l = j then 1 else 1) Q ≠ 0 := by
          rw [hpderiv_dep j Q hqj _ (fun l => if l = j then b0 else 1) (fun l hl => by simp [hl])]; exact hbQ
        have h1P_eq : MvPolynomial.eval (fun l : Fin 2 => if l = j then 1 else 1) P =
            MvPolynomial.eval (fun l : Fin 2 => if l = j then 1 else 1) Q := by
          have ht_ne : ∀ l : Fin 2, (if l = j then b0 else (1 : k)) ≠ 0 := fun l => by split_ifs <;> [exact hb0; exact one_ne_zero]
          have hev := hmul_eval (fun l : Fin 2 => if l = j then b0 else 1) (fun _ => (1 : k)) (ht_ne 0) (ht_ne 1) hbQ
          have h1t : (fun l : Fin 2 => 1 * if l = j then b0 else 1) = (fun l : Fin 2 => if l = j then b0 else 1) := by ext l; ring
          have h1_one : (fun _ : Fin 2 => (1 : k)) = (fun l : Fin 2 => if l = j then 1 else 1) := by ext l; split_ifs <;> rfl
          have h1P : MvPolynomial.eval (fun l : Fin 2 => if l = j then b0 else 1) P =
              MvPolynomial.eval (fun l : Fin 2 => if l = j then 1 else 1) P := by
            simpa using hpderiv_dep j P hpj _ _ (fun l hl => by simp [hl])
          have h1Q_eq : MvPolynomial.eval (fun l : Fin 2 => if l = j then b0 else 1) Q =
              MvPolynomial.eval (fun l : Fin 2 => if l = j then 1 else 1) Q := by
            simpa using hpderiv_dep j Q hqj _ _ (fun l hl => by simp [hl])
          have hbP : MvPolynomial.eval (fun l : Fin 2 => if l = j then b0 else 1) P ≠ 0 := fun hP0 =>
            hAt0_of_Pt0 (fun l => if l = j then b0 else 1) ht_ne hbQ hP0
          have h1P_ne : MvPolynomial.eval (fun l : Fin 2 => if l = j then 1 else 1) P ≠ 0 := by rw [← h1P]; exact hbP
          rw [h1t, h1_one, h1P, h1Q_eq] at hev
          exact (mul_left_cancel₀ h1P_ne (mul_right_cancel₀ h1Q (by linear_combination hev))).symm
        exact ⟨0, fun s _ => by
          rw [zpow_zero, one_mul,
              hpderiv_dep j P hpj _ (fun l => if l = j then 1 else 1) (fun l hl => by simp [hl]),
              hpderiv_dep j Q hqj _ (fun l => if l = j then 1 else 1) (fun l hl => by simp [hl]),
              h1P_eq]⟩
      · obtain ⟨d, hd⟩ := h1d_coord j hAj
        exact ⟨-d, fun s hs => by have h1 := hd s hs; rw [zpow_neg]; exact (eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero d hs)).mpr h1⟩
    -- 1D multiplicative classification returning a polynomial-valid identity for ALL `s ≠ 0` (even if `q(s) = 0`!):
    -- `∃ d : ℤ, ∀ s ≠ 0, s ^ d * p.eval s = q.eval s`.
    obtain ⟨d₀, d₁, hd₀, hd₁⟩ : ∃ d₀ d₁ : ℤ,
        (∀ s : k, s ≠ 0 → MvPolynomial.eval (fun l : Fin 2 => if l = 0 then s else 1) P = s ^ d₀ * MvPolynomial.eval (fun l : Fin 2 => if l = 0 then s else 1) Q) ∧
        (∀ s : k, s ≠ 0 → MvPolynomial.eval (fun l : Fin 2 => if l = 1 then s else 1) P = s ^ d₁ * MvPolynomial.eval (fun l : Fin 2 => if l = 1 then s else 1) Q) := by
      obtain ⟨d₀, hd₀⟩ := haxis 0; obtain ⟨d₁, hd₁⟩ := haxis 1; exact ⟨d₀, d₁, hd₀, hd₁⟩
    have hpoint := rat_mul_hom_scale_and_point hP hQ hPQ_rp f hf hmul hunivar_zero hAt0_of_Pt0 hsc_ne hmul_eval d₀ d₁ hd₀ hd₁
    exact rat_mul_hom_of_point P Q hQ f hf d₀ d₁ hpoint

/-- Helper: a univariate polynomial `p ∈ k[X]` such that `p ∣ p(2 X)` in characteristic zero
is a monomial `C c * X ^ d`. -/
lemma univar_eq_monom_of_dvd_scale_two {k : Type*} [Field k] [CharZero k] {p : Polynomial k}
    (hp : p ≠ 0) (hdvd : p ∣ Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) p) :
    ∃ (c : k) (d : ℕ), c ≠ 0 ∧ p = Polynomial.C c * Polynomial.X ^ d := by
  let q : Polynomial k := Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) p
  have hq_eq : q = p.comp (Polynomial.C (2 : k) * Polynomial.X) := by
    clear hp hdvd
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [q, Polynomial.comp, Polynomial.eval₂_add, map_add] at ha hb ⊢
      rw [ha, hb]
    | monomial n c =>
      simp only [q, Polynomial.comp, Polynomial.eval₂_monomial, Polynomial.aeval_monomial,
        mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.algebraMap_eq]
  have hq_deg : q.natDegree = p.natDegree := by
    rw [hq_eq, Polynomial.natDegree_comp]
    have h2 : (Polynomial.C (2 : k) * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul (by norm_num : (2 : k) ≠ 0), Polynomial.natDegree_X]
    rw [h2, mul_one]
  obtain ⟨r, hr⟩ := hdvd
  change q = p * r at hr
  have hr0 : r ≠ 0 := by
    intro h0
    have hq0 : q = 0 := by rw [hr, h0, mul_zero]
    have hpdeg0 : p.natDegree = 0 := by rw [← hq_deg, hq0, Polynomial.natDegree_zero]
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hpdeg0
    have h0c : p.coeff 0 = 0 := by
      have h1 : q.coeff 0 = (2 : k) ^ 0 * p.coeff 0 := univar_scale_coeff p 2 0
      rw [hq0, Polynomial.coeff_zero, pow_zero, one_mul] at h1
      exact h1.symm
    exact hp (by rw [hpC, h0c, map_zero])
  have hdeg_sum : q.natDegree = p.natDegree + r.natDegree := by
    rw [hr, Polynomial.natDegree_mul hp hr0]
  have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  let u : k := r.coeff 0
  have hu : u ≠ 0 := by
    intro h0; change r.coeff 0 = 0 at h0; apply hr0; rw [hrC, h0, map_zero]
  have hcoeff_eq : ∀ d : ℕ, (2 : k) ^ d * p.coeff d = u * p.coeff d := by
    intro d
    have h1 : q.coeff d = (2 : k) ^ d * p.coeff d := univar_scale_coeff p 2 d
    have h2 : q.coeff d = u * p.coeff d := by
      rw [hr, hrC, Polynomial.coeff_mul_C]; simp [u, mul_comm]
    rw [← h1, h2]
  have hu_eq : u = (2 : k) ^ p.natDegree := by
    have hlead : (2 : k) ^ p.natDegree * p.leadingCoeff = u * p.leadingCoeff := hcoeff_eq p.natDegree
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    exact mul_left_cancel₀ hlc (by rw [mul_comm p.leadingCoeff u, ← hlead, mul_comm])
  refine ⟨p.leadingCoeff, p.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hp, ?_⟩
  ext d
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d = p.natDegree
  · subst hd; simp
  · simp only [hd, ↓reduceIte]
    by_cases hlt : d < p.natDegree
    · have hne : (2 : k) ^ d ≠ u := by
        rw [hu_eq]; intro heq
        have hnat : d = p.natDegree := by
          have h2 : ((2 ^ d : ℕ) : k) = ((2 ^ p.natDegree : ℕ) : k) := by
            rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; exact heq
          exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (Nat.cast_injective h2)
        omega
      have h0 : ((2 : k) ^ d - u) * p.coeff d = 0 := by rw [sub_mul, hcoeff_eq d, sub_self]
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
    · have hgt : p.natDegree < d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Dominance of the `X₁`-scaling map `(X₀, t * X₁)`. -/
lemma scaleX1_dom {k : Type*} [Field k] (t : k) (ht : t ≠ 0) :
    jacobian (toFunc (MvPolynomial.X (0 : Fin 2)),
              toFunc (MvPolynomial.C t * MvPolynomial.X (1 : Fin 2))) ≠ 0 := by
  unfold jacobian
  rw [pderivFunc_toFunc, pderivFunc_toFunc, pderivFunc_toFunc, pderivFunc_toFunc]
  simp [MvPolynomial.pderiv_X, toFunc_one, toFunc_zero, toFunc_C, ht]

/-- A univariate rational function `w(X₁)` satisfying `w(t⁻¹ X₁) = t * w(X₁)`
for all `t ∈ k^*` is a monomial `c * X₁ ^ m` (used for the `𝔾_a × 𝔾_m` case). -/
lemma univar_add_mul_eq_monom {k : Type*} [Field k] [CharZero k] (w : PlaneFunc k)
    (hw0 : pderivFunc 0 w = 0)
    (hmul : ∀ (t : k) (ht : t ≠ 0),
      ratPullback (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.C t⁻¹ * MvPolynomial.X 1))
        (scaleX1_dom (k := k) t⁻¹ (inv_ne_zero ht)) w =
        toFunc (MvPolynomial.C t) * w) :
    ∃ (c : k) (m : ℤ), w = toFunc (MvPolynomial.C c) * intPowFunc (MvPolynomial.X 1) m := by
  by_cases hw_zero : w = 0
  · exact ⟨0, 0, by simp [hw_zero, intPowFunc_zero, toFunc_zero]⟩
  · obtain ⟨p, q, hq, hcop, hw_eq⟩ := planeFunc_pderiv0_zero_iff_univar w hw0
    have hp : p ≠ 0 := by
      intro h0; apply hw_zero; rw [hw_eq, h0]; simp only [map_zero, toFunc_zero, zero_div]
    let P : PlanePoly k := univarToPlane p
    let Q : PlanePoly k := univarToPlane q
    have hround_u : ∀ r : Polynomial k, univarOfPlane (univarToPlane r) = r := by
      intro r
      induction r using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univarToPlane_C, univarToPlane_X,
            map_mul, map_pow, univarOfPlane_C, univarOfPlane_X1, Polynomial.C_mul_X_pow_eq_monomial]
    have hQ : Q ≠ 0 := by
      intro h0; exact hq (by rw [← hround_u q]; change univarOfPlane Q = 0; rw [h0, map_zero])
    have hpoly : ∀ t : k, t ≠ 0 →
        Polynomial.aeval (Polynomial.C t * Polynomial.X) p * q =
        Polynomial.C t⁻¹ * p * Polynomial.aeval (Polynomial.C t * Polynomial.X) q := by
      intro t ht
      have h1 := hmul t⁻¹ (inv_ne_zero ht)
      simp only [inv_inv] at h1
      have hL : ratPullback (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.C t * MvPolynomial.X 1))
          (scaleX1_dom (k := k) t ht) w =
          toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
            if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X i) P) /
          toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
            if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X i) Q) := by
        have hsub : ∀ r : Polynomial k,
            ratPullback (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.C t * MvPolynomial.X 1))
              (scaleX1_dom (k := k) t ht) (toFunc (univarToPlane r)) =
            toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
              if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X i) (univarToPlane r)) := by
          intro r
          induction r using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, toFunc_add, map_add, map_add, ha, hb, toFunc_add]
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univarToPlane_C, univarToPlane_X]
            have hC : ratPullback (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.C t * MvPolynomial.X 1))
                (scaleX1_dom (k := k) t ht) (toFunc (MvPolynomial.C c)) = toFunc (MvPolynomial.C c) := by
              rw [ratPullback_toFunc, aevalRat_C, toFunc_C]
            have hX : ratPullback (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.C t * MvPolynomial.X 1))
                (scaleX1_dom (k := k) t ht) (toFunc (MvPolynomial.X (1 : Fin 2))) =
                toFunc (MvPolynomial.C t * MvPolynomial.X (1 : Fin 2)) := by
              rw [ratPullback_toFunc]; simp [aevalRat, ratTuple]
            rw [ratPullback_toFunc]
            rw [show aevalRat (toFunc (MvPolynomial.X 0), toFunc (MvPolynomial.C t * MvPolynomial.X 1))
                (MvPolynomial.C c * MvPolynomial.X 1 ^ n) =
                toFunc (MvPolynomial.C c) * (toFunc (MvPolynomial.C t * MvPolynomial.X 1)) ^ n by
              simp [aevalRat, ratTuple, toFunc_mul, toFunc_C]]
            rw [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
            simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, MvPolynomial.algebraMap_eq,
              toFunc_mul, toFunc_pow]
        rw [hw_eq, map_div₀, hsub p, hsub q]
      rw [hL, hw_eq] at h1
      have hQF : toFunc Q ≠ 0 := toFunc_ne_zero_iff.mpr hQ
      have hQtF : toFunc (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X i) Q) ≠ 0 := by
        refine toFunc_ne_zero_iff.mpr ?_
        intro h0
        have hcomp : MvPolynomial.aeval (fun i : Fin 2 =>
            if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t⁻¹ * MvPolynomial.X i)
            (MvPolynomial.aeval (fun i : Fin 2 =>
              if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X i) Q) = Q := by
          rw [← AlgHom.comp_apply]
          have heq : (MvPolynomial.aeval (fun i : Fin 2 =>
              if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t⁻¹ * MvPolynomial.X i)).comp
              (MvPolynomial.aeval (fun i : Fin 2 =>
                if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X i)) =
              AlgHom.id k (PlanePoly k) := by
            apply MvPolynomial.algHom_ext; intro i
            have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
            rcases hi with rfl | rfl
            · simp
            · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply,
                show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
              simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, show (1 : Fin 2) ≠ 0 by decide,
                ↓reduceIte, MvPolynomial.algebraMap_eq]
              rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
          rw [heq]; rfl
        rw [h0, map_zero] at hcomp; exact hQ hcomp.symm
      rw [← mul_div_assoc, div_eq_div_iff hQtF hQF] at h1
      have hP_id : MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X i) P * Q =
        MvPolynomial.C t⁻¹ * P * MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X i) Q :=
        toFunc_injective (by rw [toFunc_mul, toFunc_mul, toFunc_mul]; exact h1)
      have h2 := congr_arg (univarOfPlane (k := k)) hP_id
      have hP_shift : ∀ r : Polynomial k,
          univarOfPlane (MvPolynomial.aeval (fun i : Fin 2 =>
            if i = 0 then MvPolynomial.X 0 else MvPolynomial.C t * MvPolynomial.X i) (univarToPlane r)) =
          Polynomial.aeval (Polynomial.C t * Polynomial.X) r := by
        intro r
        induction r using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, univarToPlane_C, univarToPlane_X]
          rw [map_mul, map_pow, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, MvPolynomial.algebraMap_eq]
          rw [map_mul, mul_pow, map_mul, map_pow, univarOfPlane_C, univarOfPlane_C, univarOfPlane_X1,
              Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq,
              mul_pow, ← Polynomial.C_pow, ← mul_assoc]
      rw [map_mul, map_mul, map_mul, hP_shift, hP_shift, hround_u, hround_u, univarOfPlane_C] at h2
      exact h2
    have h2 := hpoly 2 (by norm_num)
    have hdvd_p : p ∣ Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) p := by
      refine hcop.dvd_of_dvd_mul_left
        ⟨Polynomial.C (2 : k)⁻¹ * Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) q, ?_⟩
      rw [mul_comm q, ← mul_assoc, h2]
      ring
    obtain ⟨a, r, ha, hp_eq⟩ := univar_eq_monom_of_dvd_scale_two hp hdvd_p
    have hq_scale : q = Polynomial.C ((2 : k) ^ (r + 1))⁻¹ *
        Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) q := by
      have h2' : Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) p * q =
          Polynomial.C (2 : k)⁻¹ * p * Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) q := h2
      rw [hp_eq, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_pow,
          Polynomial.algebraMap_eq] at h2'
      have h2r : (2 : k) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
      have hLne : Polynomial.C (a * (2 : k) ^ r) * Polynomial.X ^ r ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero ha h2r)) (pow_ne_zero r Polynomial.X_ne_zero)
      apply mul_left_cancel₀ hLne
      have hcoeff_C : Polynomial.C (a * (2 : k) ^ r * ((2 : k) ^ (r + 1))⁻¹) =
          Polynomial.C (2 : k)⁻¹ * Polynomial.C a := by
        rw [← Polynomial.C_mul]
        congr 1
        rw [pow_succ, mul_inv_rev]
        field_simp [h2r, (by norm_num : (2 : k) ≠ 0)]
      calc Polynomial.C (a * (2 : k) ^ r) * Polynomial.X ^ r * q
          = Polynomial.C a * (Polynomial.C 2 ^ r * Polynomial.X ^ r) * q := by
              rw [Polynomial.C_mul, Polynomial.C_pow]; ring
        _ = Polynomial.C 2⁻¹ * (Polynomial.C a * Polynomial.X ^ r) *
              Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) q := by
              rw [h2']
        _ = (Polynomial.C (2 : k)⁻¹ * Polynomial.C a) * Polynomial.X ^ r *
              Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) q := by ring
        _ = Polynomial.C (a * (2 : k) ^ r * ((2 : k) ^ (r + 1))⁻¹) * Polynomial.X ^ r *
              Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) q := by
              rw [hcoeff_C]
        _ = Polynomial.C (a * (2 : k) ^ r) * Polynomial.X ^ r *
              (Polynomial.C ((2 : k) ^ (r + 1))⁻¹ *
                Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) q) := by
              rw [Polynomial.C_mul, Polynomial.C_mul]; ring
    have hdvd_q : q ∣ Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X) q := by
      refine ⟨Polynomial.C ((2 : k) ^ (r + 1)), ?_⟩
      have h2ne : (2 : k) ^ (r + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hmul := congr_arg (Polynomial.C ((2 : k) ^ (r + 1)) * ·) hq_scale
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h2ne, map_one, one_mul] at hmul
      exact hmul.symm.trans (mul_comm _ _)
    obtain ⟨b, d, hb, hq_eq⟩ := univar_eq_monom_of_dvd_scale_two hq hdvd_q
    have hP_eq : P = MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) ^ r := by
      show univarToPlane p = _; rw [hp_eq, map_mul, map_pow, univarToPlane_C, univarToPlane_X]
    have hQ_eq : Q = MvPolynomial.C b * MvPolynomial.X (1 : Fin 2) ^ d := by
      show univarToPlane q = _; rw [hq_eq, map_mul, map_pow, univarToPlane_C, univarToPlane_X]
    refine ⟨a / b, (r : ℤ) - (d : ℤ), ?_⟩
    rw [hw_eq]
    show toFunc P / toFunc Q = _
    rw [hP_eq, hQ_eq, toFunc_mul, toFunc_mul, toFunc_C, toFunc_C, toFunc_pow, toFunc_pow]
    have h1 : intPowFunc (k := k) (MvPolynomial.X (1 : Fin 2)) ((r : ℤ) - (d : ℤ)) =
        toFunc (MvPolynomial.X 1) ^ r / toFunc (MvPolynomial.X 1) ^ d := by
      rw [intPowFunc_sub (MvPolynomial.X_ne_zero 1), intPowFunc_ofNat, intPowFunc_ofNat,
          toFunc_pow, toFunc_pow, div_eq_mul_inv]
    have hdiv : toFunc (MvPolynomial.C (a / b) : PlanePoly k) =
        toFunc (MvPolynomial.C a) / toFunc (MvPolynomial.C b) := by
      rw [toFunc_C, toFunc_C, toFunc_C, map_div₀]
    rw [h1, hdiv]
    have haF : toFunc (MvPolynomial.C a : PlanePoly k) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr ha)
    have hbF : toFunc (MvPolynomial.C b : PlanePoly k) ≠ 0 := toFunc_ne_zero_iff.mpr (MvPolynomial.C_ne_zero.mpr hb)
    have hX1F : (toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly k)) ^ d ≠ 0 :=
      pow_ne_zero d (toFunc_ne_zero_iff.mpr (MvPolynomial.X_ne_zero 1))
    simp only [toFunc_C] at haF hbF ⊢; field_simp [haF, hbF, hX1F]

/-- Line-restriction helper: evaluating `F : PlanePoly k` along `t ↦ z + t • (w - z)`. -/
noncomputable def mvPolyLineRestr {k : Type*} [CommRing k] (F : PlanePoly k) (z w : Fin 2 → k) :
    Polynomial k :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    Polynomial.C (z i) + Polynomial.C (w i - z i) * Polynomial.X) F

lemma mvPolyLineRestr_eval {k : Type*} [CommRing k] (F : PlanePoly k) (z w : Fin 2 → k) (t : k) :
    (mvPolyLineRestr F z w).eval t =
      MvPolynomial.eval (fun i : Fin 2 => z i + (w i - z i) * t) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [mvPolyLineRestr]
  | add p q hp hq =>
    have h : mvPolyLineRestr (p + q) z w = mvPolyLineRestr p z w + mvPolyLineRestr q z w := by
      unfold mvPolyLineRestr; rw [map_add]
    rw [h, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    have h : mvPolyLineRestr (p * MvPolynomial.X i) z w =
        mvPolyLineRestr p z w * (Polynomial.C (z i) + Polynomial.C (w i - z i) * Polynomial.X) := by
      unfold mvPolyLineRestr; rw [map_mul, MvPolynomial.aeval_X]
    rw [h, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_C, Polynomial.eval_X, hp, map_mul, MvPolynomial.eval_X]

lemma mvPoly_exists_ne_zero_finset_any {k : Type*} [Field k] [CharZero k] {ι : Type*}
    (I : Finset ι) (c : ι → PlanePoly k) (hne : ∀ i ∈ I, c i ≠ 0)
    (h_dense : ∀ F : PlanePoly k, F ≠ 0 → ∃ v : Fin 2 → k, MvPolynomial.eval v F ≠ 0) :
    ∃ z : Fin 2 → k, ∀ i ∈ I, MvPolynomial.eval z (c i) ≠ 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert i₀ s hi₀ ih =>
    obtain ⟨z, hz⟩ := ih (fun i hi => hne i (Finset.mem_insert_of_mem hi))
    obtain ⟨w, hw⟩ := h_dense (c i₀) (hne i₀ (Finset.mem_insert_self i₀ s))
    let P : Polynomial k := ∏ i ∈ insert i₀ s, mvPolyLineRestr (c i) z w
    have hPne : P ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      intro h0
      have h0z : (mvPolyLineRestr (c i) z w).eval 0 = 0 := by rw [h0]; simp
      have h1w : (mvPolyLineRestr (c i) z w).eval 1 = 0 := by rw [h0]; simp
      rw [mvPolyLineRestr_eval] at h0z h1w
      simp only [mul_zero, add_zero, mul_one] at h0z h1w
      have hw_eq : (fun j : Fin 2 => z j + (w j - z j)) = w := by ext j; ring
      rw [hw_eq] at h1w
      by_cases hii₀ : i = i₀
      · subst hii₀; exact hw h1w
      · have hmem : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hii₀
        exact hz i hmem h0z
    have huniv : ∀ F : Polynomial k, F ≠ 0 → ∃ t : k, F.eval t ≠ 0 := by
      intro F hF
      by_contra hall; push Not at hall
      exact hF (univar_eq_zero_of_infinite F Set.univ Set.infinite_univ (fun t _ => hall t))
    obtain ⟨t, ht⟩ := huniv P hPne
    refine ⟨fun j : Fin 2 => z j + (w j - z j) * t, fun i hi => ?_⟩
    rw [← mvPolyLineRestr_eval]
    intro h0
    apply ht
    simp only [P, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hi h0

/-- Zariski-density vanishing over ANY field `k` (no linear order needed): a finite family of
polynomials in `k[X₀, X₁]` vanishing on a Zariski-dense subset `S ⊆ k²` must all vanish identically. -/
lemma mvPoly_finset_sum_sq_eq_zero {k : Type*} [Field k] {ι : Type*}
    (I : Finset ι) (c : ι → PlanePoly k) (S : Set (Fin 2 → k))
    (h_dense : ∀ F : PlanePoly k, F ≠ 0 → ∃ v ∈ S, MvPolynomial.eval v F ≠ 0)
    (h_van : ∀ v ∈ S, ∀ i ∈ I, MvPolynomial.eval v (c i) = 0) :
    ∀ i ∈ I, c i = 0 := by
  classical
  have hcard : ∀ (n : ℕ) (J : Finset ι) (S₀ : Set (Fin 2 → k)),
      J.card = n →
      (∀ F : PlanePoly k, F ≠ 0 → ∃ v ∈ S₀, MvPolynomial.eval v F ≠ 0) →
      (∀ v ∈ S₀, ∀ i ∈ J, MvPolynomial.eval v (c i) = 0) →
      ∀ i ∈ J, c i = 0 := by
    intro n
    induction n with
    | zero =>
      intro J S₀ hJ _ _ i hi
      rw [Finset.card_eq_zero.mp hJ] at hi
      exact absurd hi (Finset.notMem_empty i)
    | succ m ihm =>
      intro J S₀ hJ hd₀ hv₀
      have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hJne
      let s := J.erase i₀
      have hs_card : s.card = m := by rw [Finset.card_erase_of_mem hi₀, hJ]; rfl
      intro i hi
      by_cases hii₀ : i = i₀
      · subst hii₀
        by_contra hne
        let S' : Set (Fin 2 → k) := {v ∈ S₀ | MvPolynomial.eval v (c i) ≠ 0}
        by_cases hd' : ∀ G : PlanePoly k, G ≠ 0 → ∃ v ∈ S', MvPolynomial.eval v G ≠ 0
        · obtain ⟨v, hvS, hvne⟩ := hd₀ (c i) hne
          exact hvne (hv₀ v hvS i hi₀)
        · push Not at hd'
          obtain ⟨G, hGne, hGvan⟩ := hd'
          have hprod_van : ∀ v ∈ S₀, MvPolynomial.eval v (c i * G) = 0 := by
            intro v hvS
            rw [map_mul]
            by_cases h0 : MvPolynomial.eval v (c i) = 0
            · rw [h0, zero_mul]
            · rw [hGvan v ⟨hvS, h0⟩, mul_zero]
          obtain ⟨v, hvS, hvne⟩ := hd₀ (c i * G) (mul_ne_zero hne hGne)
          exact hvne (hprod_van v hvS)
      · have his : i ∈ s := Finset.mem_erase.mpr ⟨hii₀, hi⟩
        let S' : Set (Fin 2 → k) := {v ∈ S₀ | MvPolynomial.eval v (c i₀) ≠ 0}
        by_cases hc₀ : c i₀ = 0
        · exact ihm s S₀ hs_card hd₀ (fun v hv j hj => hv₀ v hv j (Finset.mem_of_mem_erase hj)) i his
        · by_cases hd' : ∀ G : PlanePoly k, G ≠ 0 → ∃ v ∈ S', MvPolynomial.eval v G ≠ 0
          · exact ihm s S' hs_card hd' (fun v hv j hj => hv₀ v hv.1 j (Finset.mem_of_mem_erase hj)) i his
          · push Not at hd'
            obtain ⟨G, hGne, hGvan⟩ := hd'
            have hc₀' : c i₀ = 0 := by
              by_contra hne
              have hprod_van : ∀ v ∈ S₀, MvPolynomial.eval v (c i₀ * G) = 0 := by
                intro v hvS; rw [map_mul]
                by_cases h0 : MvPolynomial.eval v (c i₀) = 0
                · rw [h0, zero_mul]
                · rw [hGvan v ⟨hvS, h0⟩, mul_zero]
              obtain ⟨v, hvS, hvne⟩ := hd₀ (c i₀ * G) (mul_ne_zero hne hGne)
              exact hvne (hprod_van v hvS)
            exact absurd hc₀' hc₀
  exact hcard I.card I S rfl h_dense h_van

/-- A `PlanePoly k` vanishing at all points of `k²` is zero (`MvPolynomial.funext`). -/
lemma planePoly_eq_zero_of_eval_univ {k : Type*} [Field k] [CharZero k] (P : PlanePoly k)
    (h : ∀ v : Fin 2 → k, MvPolynomial.eval v P = 0) : P = 0 :=
  MvPolynomial.funext fun v => by rw [h v, map_zero]

end AlgebraicDichotomy
