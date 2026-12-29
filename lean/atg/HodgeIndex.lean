import SurfaceIntersectionPairing
import EffectivePrimePresentation
import AmpleIntersection
import PositiveCurve
import ProperCut
import PrimeIntersectionSign
import NumericCurvePull
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import KodairaHOneVanish

/-!
# Hodge Index Theorem for Smooth Projective Surfaces

Constructs the symmetric bilinear intersection pairing on `NOne X`, proves the
Hodge Index Theorem `hodge_index`, and deduces the linear-independence bound
`finrank_lt_of_disjoint_negative` for pairwise disjoint negative prime curves.
-/

@[expose] public noncomputable section

namespace DML.HodgeIndex

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Vojta.Geometry.OpenHeight DML.Ramification DML.Picard

/-! ## Part 1: The symmetric bilinear intersection form on `NOne X` -/

section IntersectionForm

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)

attribute [local instance] IsProjective.of_isClosedImmersion

/-- Test curve associated to a height-1 point of a surface. -/
noncomputable def primeTest (z : X) (hz : Order.height z = 1) : Test X :=
  ⟨locus z, inferInstance, locus_dim z hz, incl z, inferInstance⟩

/-- Linear functional on `NOne X` given by a prime presentation. -/
noncomputable def evalPresentation {L : X.Line} (P : PrimePresentation L) :
    NOne X →ₗ[ℝ] ℝ :=
  ∑ z ∈ P.F.attach,
    (P.a z.1 : ℝ) • ((LinearMap.proj (primeTest z.1 (P.prime z.1 z.2))).comp (NOne X).subtype)

omit [CharZero K] in
lemma evalPresentation_numClass {L : X.Line} (P : PrimePresentation L) (M : X.Line) :
    evalPresentation P (numClass M) = (intersection π dim L M : ℝ) := by
  classical
  rw [intersection_eq_of_presentation π dim P M]
  simp only [evalPresentation, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Submodule.coe_subtype, LinearMap.proj_apply, smul_eq_mul]
  change ∑ z ∈ P.F.attach, (P.a z.1 : ℝ) * (weight M z.1 : ℝ) =
    ((∑ z ∈ P.F, P.a z * weight M z : ℤ) : ℝ)
  rw [Int.cast_sum, ← Finset.sum_attach P.F fun z => ((P.a z * weight M z : ℤ) : ℝ)]
  refine Finset.sum_congr rfl fun z _ => ?_
  push_cast
  rfl

/-- Linear functional on `NOne X` given by intersecting with `L`. -/
noncomputable def numClassPair (L : X.Line) : NOne X →ₗ[ℝ] ℝ :=
  evalPresentation (primePresentation π dim L)

omit [CharZero K] in
lemma numClassPair_numClass (L M : X.Line) :
    numClassPair π dim L (numClass M) = (intersection π dim L M : ℝ) :=
  evalPresentation_numClass π dim (primePresentation π dim L) M

omit [AlgebraicGeometry.IsIntegral X] in
lemma NOne_ind {P : NOne X → Prop}
    (mem : ∀ L : X.Line, P (numClass L))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ℝ) x, P x → P (c • x)) (x : NOne X) : P x := by
  have hx : x.val ∈ Submodule.span ℝ (Set.range (degrees (X := X))) := x.2
  refine Submodule.span_induction
    (p := fun v (hv : v ∈ NOne X) => P ⟨v, hv⟩)
    (fun a ha => by
      obtain ⟨L, rfl⟩ := ha
      exact mem L)
    zero
    (fun a b ha hb ih_a ih_b => add ⟨a, ha⟩ ⟨b, hb⟩ ih_a ih_b)
    (fun c a ha ih_a => smul c ⟨a, ha⟩ ih_a)
    hx

omit [AlgebraicGeometry.IsIntegral X] [CharZero K] in
lemma NOne_linearMap_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f g : NOne X →ₗ[ℝ] V} (h : ∀ L : X.Line, f (numClass L) = g (numClass L)) (x : NOne X) :
    f x = g x :=
  NOne_ind (P := fun y => f y = g y) (fun L => h L) (by simp)
    (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    (fun c a ha => by rw [map_smul, map_smul, ha]) x

omit [CharZero K] in
lemma numClassPair_mul (L M : X.Line) :
    numClassPair π dim (L * M) = numClassPair π dim L + numClassPair π dim M := by
  ext y
  refine NOne_linearMap_eq (fun N => ?_) y
  simp only [LinearMap.add_apply, numClassPair_numClass,
    intersection_comm π dim (L * M) N, intersection_mul,
    intersection_comm π dim L N, intersection_comm π dim M N, Int.cast_add]

omit [CharZero K] in
lemma numClassPair_eq_zero_of_degrees {L : X.Line} (h : degrees L = 0) :
    numClassPair π dim L = 0 := by
  ext y
  refine NOne_linearMap_eq (fun M => ?_) y
  simp only [LinearMap.zero_apply, numClassPair_numClass]
  have h0 : intersection π dim L M = 0 := by
    rw [intersection_comm, intersection_numeric π dim L 1 M (fun z hz => by
      have hz' : degrees L (primeTest z hz) = 0 := congrFun h (primeTest z hz)
      change (weight L z : ℝ) = 0 at hz'
      have hL0 : weight L z = 0 := by exact_mod_cast hz'
      have h10 : weight (1 : X.Line) z = 0 := by
        have := weight_mul_prime π hz (1 : X.Line) 1
        rw [one_mul] at this
        omega
      rw [hL0, h10])]
    have h1 := intersection_mul π dim M (1 : X.Line) 1
    rw [show (1 : X.Line) * 1 = 1 from mul_one 1] at h1
    omega
  simp [h0]

omit [CharZero K] in
lemma exists_linear_right (y : NOne X) :
    ∃ F : NOne X →ₗ[ℝ] ℝ, ∀ L : X.Line, F (numClass L) = numClassPair π dim L y := by
  let d : Additive X.Line →+ ℝ :=
    AddMonoidHom.mk' (fun L => numClassPair π dim (Additive.toMul L) y) (fun L M => by
      rw [toMul_add, numClassPair_mul π dim, LinearMap.add_apply])
  exact Numerical.extends_linear (degrees_mul π) d (fun L hL => by
    change numClassPair π dim (Additive.toMul (Additive.ofMul L)) y = 0
    rw [toMul_ofMul, numClassPair_eq_zero_of_degrees π dim hL]; rfl)

/-- Symmetric bilinear intersection pairing on `NOne X`. -/
noncomputable def intersectionBilinear (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) : NOne X →ₗ[ℝ] NOne X →ₗ[ℝ] ℝ :=
  let F : NOne X → (NOne X →ₗ[ℝ] ℝ) := fun y => (exists_linear_right π dim y).choose
  have hF : ∀ y : NOne X, ∀ L : X.Line, F y (numClass L) = numClassPair π dim L y := fun y =>
    (exists_linear_right π dim y).choose_spec
  have hF_lin : ∀ x y₁ y₂ : NOne X, F (y₁ + y₂) x = F y₁ x + F y₂ x := fun x y₁ y₂ =>
    NOne_linearMap_eq (f := F (y₁ + y₂)) (g := F y₁ + F y₂)
      (fun M => by rw [hF, LinearMap.add_apply, hF, hF, map_add]) x
  LinearMap.mk₂ ℝ
    (fun x y => F y x)
    (fun x₁ x₂ y => by simp)
    (fun c x y => by simp)
    (fun x y₁ y₂ => hF_lin x y₁ y₂)
    (fun c x y => by
      have h := NOne_linearMap_eq (f := F (c • y)) (g := c • F y)
        (fun M => by rw [hF, LinearMap.smul_apply, hF, map_smul, smul_eq_mul]) x
      exact h)

omit [CharZero K] in
theorem intersectionBilinear_numClass_left (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (L : X.Line) (x : NOne X) :
    intersectionBilinear π dim (numClass L) x =
      ∑ z ∈ (primePresentation π dim L).F.attach,
        ((primePresentation π dim L).a z.1 : ℝ) *
          x.val (primeTest z.1 ((primePresentation π dim L).prime z.1 z.2)) := by
  classical
  have h1 : intersectionBilinear π dim (numClass L) x = numClassPair π dim L x :=
    (exists_linear_right π dim x).choose_spec L
  rw [h1]
  simp only [numClassPair, evalPresentation, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply, smul_eq_mul]

omit [CharZero K] in
theorem intersectionBilinear_numClass (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (L M : X.Line) :
    intersectionBilinear π dim (numClass L) (numClass M) = (intersection π dim L M : ℝ) :=
  ((exists_linear_right π dim (numClass M)).choose_spec L).trans (numClassPair_numClass π dim L M)

omit [CharZero K] in
lemma intersectionBilinear_eq_sum (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) {L : X.Line} (P : PrimePresentation L) (x : NOne X) :
    intersectionBilinear π dim (numClass L) x =
      ∑ z ∈ P.F.attach, (P.a z.1 : ℝ) * x.val (primeTest z.1 (P.prime z.1 z.2)) := by
  have hlin : intersectionBilinear π dim (numClass L) = evalPresentation P := by
    refine LinearMap.ext fun y => NOne_linearMap_eq (fun M => ?_) y
    rw [intersectionBilinear_numClass π dim, evalPresentation_numClass π dim]
  simpa only [evalPresentation, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply, smul_eq_mul] using
    congrArg (fun f : NOne X →ₗ[ℝ] ℝ => f x) hlin

omit [CharZero K] in
theorem intersectionBilinear_symm (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (x y : NOne X) :
    intersectionBilinear π dim x y = intersectionBilinear π dim y x :=
  NOne_ind (X := X)
    (P := fun z => intersectionBilinear π dim z y = intersectionBilinear π dim y z)
    (fun L => NOne_linearMap_eq (f := intersectionBilinear π dim (numClass L))
      (g := (intersectionBilinear π dim).flip (numClass L))
      (fun M => by
        change intersectionBilinear π dim (numClass L) (numClass M) =
          intersectionBilinear π dim (numClass M) (numClass L)
        rw [intersectionBilinear_numClass, intersectionBilinear_numClass, intersection_comm]) y)
    (by simp)
    (fun a₁ a₂ ha₁ ha₂ => by rw [map_add, map_add, LinearMap.add_apply, ha₁, ha₂])
    (fun c a ha => by rw [map_smul, map_smul, LinearMap.smul_apply, ha]) x

omit [CharZero K] in
theorem intersectionBilinear_numClass_right (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (x : NOne X) (L : X.Line) :
    intersectionBilinear π dim x (numClass L) =
      ∑ z ∈ (primePresentation π dim L).F.attach,
        ((primePresentation π dim L).a z.1 : ℝ) *
          x.val (primeTest z.1 ((primePresentation π dim L).prime z.1 z.2)) := by
  rw [intersectionBilinear_symm, intersectionBilinear_numClass_left]

omit [CharZero K] in
theorem intersectionBilinear_prime {z : X} (hz : Order.height z = 1) (x : NOne X) :
    intersectionBilinear π dim (numClass (primeLine z)) x = x.val (primeTest z hz) := by
  classical
  let P : PrimePresentation (primeLine z) :=
    ⟨{z}, fun _ => 1, by simpa using hz, by simp; exact .refl _⟩
  rw [intersectionBilinear_eq_sum π dim P x]
  let z₀ : {w // w ∈ P.F} := ⟨z, Finset.mem_singleton_self z⟩
  rw [Finset.sum_eq_single z₀]
  · simp [P, z₀]
  · intro b _ hb
    exfalso
    apply hb
    exact Subtype.ext (Finset.mem_singleton.mp b.2)
  · intro h
    exact (h (Finset.mem_attach _ _)).elim

omit [CharZero K] in
/-- Intersection with an ample line bundle is nonnegative on the pseudoeffective cone. -/
theorem intersectionBilinear_nonneg_of_ample_pseudoeffective {A : X.Line} (hA : A.IsAmple)
    {y : NOne X} (hy : y ∈ pseudoeffective X) :
    0 ≤ intersectionBilinear π dim (numClass A) y := by
  classical
  have heff_nonneg : ∀ (M : X.Line), Eff M → 0 ≤ intersection π dim M A := by
    intro M ⟨s, hs, x₀, hx₀⟩
    have hsne : s ≠ 0 := fun e => hx₀.ne_zero (congrFun e x₀)
    obtain ⟨P, hP⟩ := effective_prime_presentation π dim hs hsne
    calc 0 ≤ ∑ w ∈ P.F, P.a w * weight A w := by
          refine Finset.sum_nonneg fun w hw => ?_
          exact mul_nonneg ((hP w (P.prime w hw)).2 hw).le (weight_pos w π (P.prime w hw) hA).le
      _ = intersection π dim M A := (intersection_eq_of_presentation π dim P A).symm
  rw [intersectionBilinear_symm]
  let F : NOne X →ₗ[ℝ] ℝ := (intersectionBilinear π dim).flip (numClass A)
  refine Numerical.nonneg_of_pseudoeffective (F := F) (fun N hN => ?_) hy
  change 0 ≤ intersectionBilinear π dim (numClass N) (numClass A)
  rw [intersectionBilinear_numClass]
  exact_mod_cast heff_nonneg N hN

end IntersectionForm

private lemma eff_pow {Z : Scheme.{0}} [Nonempty Z] [IrreducibleSpace Z]
    {A : Z.Line} (hA : Eff A) (n : ℕ) : Eff (A ^ (n : ℤ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zpow_zero]
    exact eff_one
  | succ n ih =>
    rw [Nat.cast_succ, zpow_add, zpow_one]
    exact ih.mul hA

private lemma exists_eff_mul_zpow {K : Type} [Field K] {Z : Scheme.{0}} [Nonempty Z]
    (ρ : Z ⟶ Sp K) [IsProjective ρ]
    {A : Z.Line} (ha : A.IsAmple) (V : Z.Line) (s : ℤ) :
    ∃ c : ℕ, Eff (A ^ (c : ℤ) * V ^ s) := by
  have := IsProjective.isProper ρ
  obtain ⟨n, hn⟩ := (ha.eventually_isVeryAmple_mul (V ^ s) ρ).exists
  obtain ⟨t, ht, x, hx⟩ := hn.globallyGenerated.eff
  exact ⟨n, by simpa [zpow_natCast] using ⟨t, ht, x, hx⟩⟩

private lemma sum_range_upper_bound (A v : ℤ) (hv : 0 < v) :
    let M := (A / v).toNat
    2 * v * (∑ m ∈ Finset.range (M + 1), (A + 1 - (m : ℤ) * v)) ≤ (A + v) * (A + v + 2) := by
  intro M
  by_cases hA : 0 ≤ A
  · have hdiv0 : 0 ≤ A / v := Int.ediv_nonneg hA hv.le
    have hM_eq : (M : ℤ) = A / v := Int.toNat_of_nonneg hdiv0
    have hM_le : (M : ℤ) * v ≤ A := by
      have hdiv := Int.ediv_mul_add_emod A v
      have hmod0 := Int.emod_nonneg A (ne_of_gt hv)
      rw [hM_eq]
      nlinarith
    have hM_gt : A < ((M : ℤ) + 1) * v := by
      have hdiv := Int.ediv_mul_add_emod A v
      have hmod_lt := Int.emod_lt_of_pos A hv
      rw [hM_eq]
      nlinarith
    have hsum_id : 2 * ∑ m ∈ Finset.range (M + 1), (A + 1 - (m : ℤ) * v) =
        ((M : ℤ) + 1) * (2 * A + 2 - (M : ℤ) * v) := by
      have hsum : ∀ n : ℕ,
          2 * ∑ m ∈ Finset.range (n + 1), (A + 1 - (m : ℤ) * v) =
            ((n : ℤ) + 1) * (2 * A + 2 - (n : ℤ) * v) := by
        intro n
        induction n with
        | zero => simp; ring
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          push_cast
          ring
      exact hsum M
    let r : ℤ := A - (M : ℤ) * v
    have hr0 : 0 ≤ r := sub_nonneg.mpr hM_le
    have hrv : r < v := by dsimp [r]; linarith only [hM_gt]
    have hA_eq : A = (M : ℤ) * v + r := by dsimp [r]; ring
    have hpoly : (A + v) * (A + v + 2) - v * (((M : ℤ) + 1) * (2 * A + 2 - (M : ℤ) * v)) =
        v * A + (v - r) * v + r * (r + 2) := by
      have h1 : (M : ℤ) * v = A - r := by dsimp [r]; ring
      have h2 : v * (((M : ℤ) + 1) * (2 * A + 2 - (M : ℤ) * v)) =
          ((M : ℤ) * v + v) * (2 * A + 2 - (M : ℤ) * v) := by ring
      rw [h2, h1]
      ring
    have hnn : 0 ≤ v * A + (v - r) * v + r * (r + 2) := by
      have h4 : 0 ≤ 4 * (v * A + (v - r) * v + r * (r + 2)) := by
        have hid : 4 * (v * A + (v - r) * v + r * (r + 2)) =
            4 * v * A + (2 * v - r) ^ 2 + 3 * r ^ 2 + 8 * r := by ring
        rw [hid]
        have h4a : 0 ≤ 4 * v * A := mul_nonneg (by omega) hA
        have h4b : 0 ≤ (2 * v - r) ^ 2 := sq_nonneg _
        have h4c : 0 ≤ 3 * r ^ 2 := mul_nonneg (by norm_num) (sq_nonneg r)
        omega
      linarith only [h4]
    calc 2 * v * (∑ m ∈ Finset.range (M + 1), (A + 1 - (m : ℤ) * v))
        = v * (2 * ∑ m ∈ Finset.range (M + 1), (A + 1 - (m : ℤ) * v)) := by ring
      _ = v * (((M : ℤ) + 1) * (2 * A + 2 - (M : ℤ) * v)) := by rw [hsum_id]
      _ ≤ (A + v) * (A + v + 2) := by linarith only [hpoly, hnn]
  · push Not at hA
    have hdiv_neg : A / v < 0 := by
      by_contra hge
      push Not at hge
      have h1 : 0 ≤ A / v * v := mul_nonneg hge hv.le
      have hdiv := Int.ediv_mul_add_emod A v
      have hmod0 := Int.emod_nonneg A (ne_of_gt hv)
      nlinarith
    have hM0 : M = 0 := by
      dsimp [M]
      omega
    rw [hM0, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have hdiff : (A + v) * (A + v + 2) - 2 * v * (A + 1) = A ^ 2 + 2 * A + v ^ 2 := by ring
    have hnn : 0 ≤ A ^ 2 + 2 * A + v ^ 2 := by
      have hv1 : 1 ≤ v := by omega
      by_cases hA1 : A = -1
      · subst hA1; nlinarith
      · have hA2 : A ≤ -2 := by omega
        nlinarith
    linarith only [hdiff, hnn]

/-! ## Part 2: Hyperplane geometry, connectedness, and leading Hilbert terms -/

section HyperplaneGeometry

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)

attribute [local instance] IsProjective.of_isClosedImmersion

omit [AlgebraicGeometry.IsIntegral X] in
private lemma acyclic_of_iso {A B : X.Line} (e : A.Isomorphic B) (ha : A.toMod.Acyclic) :
    B.toMod.Acyclic := by
  obtain ⟨u, hu⟩ := e
  let g := LineBundle.equivOfPrincipal u hu
  intro n hn
  have := ha n hn
  exact (g.toHom.bijective_H (fun x => (g.stalk x).bijective) n).surjective.subsingleton

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] [Smooth π] in
private lemma vanishing_high {A : X.Line} (ha : A.IsVeryAmple π) (L : X.Line) :
    ∀ᶠ n : ℤ in atTop, (A ^ n * L).toMod.Acyclic := by
  have := IsProjective.isProper π
  obtain ⟨ι, _, g, _, e⟩ := ha.exists_closed
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (PeriodRelations.Proper.Twists.vanishing_affine π g L.fp)
  filter_upwards [eventually_ge_atTop (m : ℤ)] with n hn
  rw [← Int.toNat_of_nonneg (show 0 ≤ n by omega), zpow_natCast]
  exact acyclic_of_iso ((e.pow _).mul (.refl L)) (hm _ (by omega))

omit [CharZero K] [Smooth π] in
/-- On a smooth integral projective surface over an algebraically closed field,
`hd π 1 = 1`. -/
private lemma hd_one_eq_one : hd π 1 = 1 := by
  have : Module.Finite K (S π (1 : X.Line).toMod) := finite_S π (1 : X.Line).fp
  let : Algebra K X.Fn := π.spFn.toAlgebra
  let : Module K X.Fn := Algebra.toModule
  let ev : S π (1 : X.Line).toMod →ₗ[K] X.Fn :=
    { toFun := fun s => s.app (genericPoint X) ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro s₁ s₂ h
    have hs₁ := (1 : X.Line).reg_sections s₁
    have hs₂ := (1 : X.Line).reg_sections s₂
    have hext : ∀ (a b : (1 : X.Line).toMod.Sections), (∀ x, a.app x () = b.app x ()) → a = b := by
      intro a b hab
      exact Sheets.Hom.ext (funext fun x => funext fun _ => hab x)
    refine hext s₁ s₂ fun x => ?_
    have hgen : s₁.app (genericPoint X) () = s₂.app (genericPoint X) () := by
      apply X.toFn_injective (genericPoint X)
      rw [Scheme.toFn_genericPoint, Scheme.toFn_genericPoint]
      exact h
    have h1 : X.toFn x (s₁.app x ()) = X.toFn x (s₂.app x ()) := by
      rw [(hs₁ x).toFn, (hs₂ x).toFn]
      change (1 : X.Line).coeff x * X.atGen (fun y => s₁.app y ()) =
        (1 : X.Line).coeff x * X.atGen (fun y => s₂.app y ())
      rw [show X.atGen (fun y => s₁.app y ()) = X.atGen (fun y => s₂.app y ()) from hgen]
    exact X.toFn_injective x h1
  have hrange : LinearMap.range ev = LinearMap.range (Algebra.linearMap K X.Fn) := by
    apply le_antisymm
    · rintro _ ⟨s, rfl⟩
      let f : X.Raw := fun x => s.app x ()
      have hf : (1 : X.Line).Reg f := (1 : X.Line).reg_sections s
      have hfn : ∀ n : ℕ, (1 : X.Line).Reg (f ^ n) := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero]
          exact LineBundle.reg_one _
        | succ n ih =>
          rw [pow_succ]
          have hmul : (1 * 1 : X.Line).Reg (f ^ n * f) := ih.mul hf
          rwa [mul_one] at hmul
      let a : X.Fn := ev s
      have hsub : ∀ n : ℕ, a ^ n ∈ LinearMap.range ev := by
        intro n
        refine ⟨(1 : X.Line).sectionOfReg (f ^ n) (hfn n), ?_⟩
        change ((1 : X.Line).sectionOfReg (f ^ n) (hfn n)).app (genericPoint X) () = a ^ n
        rw [(1 : X.Line).sectionOfReg_apply]
        change (f (genericPoint X)) ^ n = a ^ n
        rfl
      have hle : Submodule.span K (Set.range (fun n : ℕ => a ^ n)) ≤ LinearMap.range ev := by
        rw [Submodule.span_le]
        rintro _ ⟨n, rfl⟩
        exact hsub n
      let A : Subalgebra K X.Fn :=
        { carrier := Submodule.span K (Set.range (fun n : ℕ => a ^ n))
          mul_mem' := fun {x y} hx hy => by
            refine Submodule.span_induction
              (p := fun u hu => u * y ∈ Submodule.span K (Set.range (fun n : ℕ => a ^ n)))
              (fun u hu => by
                obtain ⟨i, rfl⟩ := hu
                refine Submodule.span_induction
                  (p := fun v hv => a ^ i * v ∈ Submodule.span K (Set.range (fun n : ℕ => a ^ n)))
                  (fun v hv => by
                    obtain ⟨j, rfl⟩ := hv
                    rw [← pow_add]
                    exact Submodule.subset_span ⟨i + j, rfl⟩)
                  (by simp)
                  (fun v₁ v₂ _ _ ih₁ ih₂ => by rw [mul_add]; exact add_mem ih₁ ih₂)
                  (fun c v _ ihv => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihv) hy)
              (by simp)
              (fun u₁ u₂ _ _ ih₁ ih₂ => by rw [add_mul]; exact add_mem ih₁ ih₂)
              (fun c u _ ihu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihu) hx
          one_mem' := Submodule.subset_span ⟨0, pow_zero a⟩
          add_mem' := add_mem
          zero_mem' := zero_mem _
          algebraMap_mem' := fun c => by
            have : algebraMap K X.Fn c = c • a ^ 0 := by rw [pow_zero, Algebra.smul_def, mul_one]
            rw [this]
            exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩) }
      have hfinA : Module.Finite K A :=
        Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      have hintA : Algebra.IsIntegral K A := Algebra.IsIntegral.of_finite K A
      let aA : A := ⟨a, Submodule.subset_span ⟨1, pow_one a⟩⟩
      have hint_a : _root_.IsIntegral K a := by
        obtain ⟨p, hp_monic, hp_eval⟩ := hintA.isIntegral aA
        refine ⟨p, hp_monic, ?_⟩
        have hmap := Polynomial.aeval_algHom_apply (Subalgebra.val A) aA p
        have h0 : (Polynomial.aeval aA) p = 0 := (Polynomial.aeval_def aA p).trans hp_eval
        have h1 : (Polynomial.aeval (Subalgebra.val A aA)) p = 0 := by
          rw [hmap, h0, map_zero]
        exact h1
      have halg : IsAlgebraic K a := hint_a.isAlgebraic
      have hmem : a ∈ algebraicClosure K X.Fn := mem_algebraicClosure_iff.mpr halg
      rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K X.Fn)] at hmem
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
      exact ⟨c, hc⟩
    · rintro _ ⟨c, rfl⟩
      exact ⟨π.spSections c, rfl⟩
  have h1 : Module.finrank K (LinearMap.range (Algebra.linearMap K X.Fn)) = 1 := by
    have e := LinearEquiv.ofInjective (Algebra.linearMap K X.Fn) π.spFn.injective
    rw [← e.finrank_eq, Module.finrank_self]
  change (Module.finrank K (S π (1 : X.Line).toMod) : ℤ) = 1
  rw [(LinearEquiv.ofInjective ev hinj).finrank_eq,
    LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hrange), h1, Nat.cast_one]

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] [IsProjective π] in
private lemma hd_one_pos_of_clopen {Z : Scheme.{0}}
    (ρ : Z ⟶ Sp K) [IsProjective ρ] [Smooth ρ]
    (U V : Z.Opens) [Nonempty U] [Nonempty V]
    (hU : IsClosed (U : Set Z)) (hV : IsClosed (V : Set Z))
    (hcomp : Set.range V.ι = (Set.range U.ι)ᶜ) (h1 : hd ρ 1 ≤ 1) : False := by
  have hpos : ∀ {W : Scheme.{0}} [Nonempty W] (σ : W ⟶ Sp K) [IsProjective σ] [Smooth σ],
      1 ≤ hd σ 1 := by
    intro W _ σ _ _
    have : Module.Finite K (S σ (1 : W.Line).toMod) := finite_S σ (1 : W.Line).fp
    by_contra hlt
    push Not at hlt
    have hfin0 : Module.finrank K (S σ (1 : W.Line).toMod) = 0 := by
      change (Module.finrank K (S σ (1 : W.Line).toMod) : ℤ) < 1 at hlt
      omega
    have hsub : Subsingleton (S σ (1 : W.Line).toMod) :=
      Module.finrank_zero_iff.mp hfin0
    let s₁ : S σ (1 : W.Line).toMod := 0
    let s₂ : S σ (1 : W.Line).toMod := (1 : W.Line).sectionOfReg (1 : W.Raw) (LineBundle.reg_one _)
    have hseq : s₁ = s₂ := Subsingleton.elim s₁ s₂
    let w : W := Classical.arbitrary W
    let s1w : W.Os w := s₁.app w ()
    let s2w : W.Os w := s₂.app w ()
    have hval : s1w = s2w :=
      congrArg (fun m : S σ (1 : W.Line).toMod => (m.app w () : W.Os w)) hseq
    have hs1 : s1w = 0 := by
      have h := congrArg (fun m : S σ (1 : W.Line).toMod => (m.app w () : W.Os w))
        (show (0 : S σ (1 : W.Line).toMod) + 0 = 0 from add_zero 0)
      exact add_left_cancel (h.trans (add_zero _).symm)
    have hs2 : s2w = 1 := by
      change ((1 : W.Line).sectionOfReg (1 : W.Raw) (LineBundle.reg_one _)).app w () = (1 : W.Os w)
      rw [(1 : W.Line).sectionOfReg_apply]
      rfl
    have h01 : (0 : W.Os w) = 1 := hs1.symm.trans (hval.trans hs2)
    exact one_ne_zero h01.symm
  have : IsClosedImmersion U.ι :=
    ⟨⟨U.ι.isOpenEmbedding.isEmbedding, U.range_ι.symm ▸ hU⟩⟩
  have : IsClosedImmersion V.ι :=
    ⟨⟨V.ι.isOpenEmbedding.isEmbedding, V.range_ι.symm ▸ hV⟩⟩
  have : IsProjective (U.ι ≫ ρ) := IsProjective.comp U.ι ρ
  have : IsProjective (V.ι ≫ ρ) := IsProjective.comp V.ι ρ
  have : Smooth (U.ι ≫ ρ) := inferInstance
  have : Smooth (V.ι ≫ ρ) := inferInstance
  have hsplit := hd_split (π := ρ) U.ι V.ι hcomp (1 : Z.Line)
  rw [map_one, map_one] at hsplit
  have hU1 : 1 ≤ hd (U.ι ≫ ρ) 1 := hpos (U.ι ≫ ρ)
  have hV1 : 1 ≤ hd (V.ι ≫ ρ) 1 := hpos (V.ι ≫ ρ)
  omega

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] [IsProjective π] in
/-- If a smooth projective scheme `Z` has `hd ρ 1 ≤ 1`, then `Z` is connected. -/
private lemma connected_of_hd_one_le {Z : Scheme.{0}} [Nonempty Z]
    (ρ : Z ⟶ Sp K) [IsProjective ρ] [Smooth ρ] (h1 : hd ρ 1 ≤ 1) : ConnectedSpace Z := by
  have : PreconnectedSpace Z := by
    refine ⟨by_contra fun hnc => ?_⟩
    have hnc' : ¬ PreconnectedSpace Z := fun h => hnc isPreconnected_univ
    rw [preconnectedSpace_iff_clopen] at hnc'
    push Not at hnc'
    obtain ⟨U, hU, hUne, hUcne⟩ := hnc'
    let UO : Z.Opens := ⟨U, hU.isOpen⟩
    let VO : Z.Opens := ⟨Uᶜ, hU.compl.isOpen⟩
    have : Nonempty UO := ⟨⟨hUne.some, hUne.some_mem⟩⟩
    obtain ⟨x₂, hx₂⟩ := Set.nonempty_compl.mpr hUcne
    have : Nonempty VO := ⟨⟨x₂, hx₂⟩⟩
    have hcomp : Set.range VO.ι = (Set.range UO.ι)ᶜ := by
      rw [VO.range_ι, UO.range_ι]; rfl
    exact hd_one_pos_of_clopen ρ UO VO hU.isClosed hU.compl.isClosed hcomp h1
  exact ⟨⟨Classical.arbitrary Z⟩⟩

omit [AlgebraicGeometry.IsIntegral X] in
private lemma acyclic_of_eq_line {A B : X.Line} (h : A = B) (ha : A.toMod.Acyclic) :
    B.toMod.Acyclic := by
  subst h
  exact ha

/-- Existence of a smooth integral hyperplane section of `B = L^t * M` for large `t`. -/
private lemma exists_integral_hyperplane (dim : topologicalKrullDim X = 2) {L M : X.Line}
    (hL : L.IsVeryAmple π) (hM : M.IsVeryAmple π) (hp : Pure π 2) :
    ∃ (t : ℕ) (Z : Scheme.{0}) (_ : Nonempty Z) (_ : AlgebraicGeometry.IsIntegral Z)
      (j : Z ⟶ X) (_ : IsClosedImmersion j) (_ : Smooth (j ≫ π))
      (_ : Pure (j ≫ π) 1) (s : X.Raw),
      1 ≤ t ∧ (L ^ (t : ℤ) * M).IsVeryAmple π ∧ Cut j (L ^ (t : ℤ) * M) s := by
  have _ := hM
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((ample_of_very hL).eventually_isVeryAmple_mul M π)
  let t : ℕ := max 1 m
  have ht1 : 1 ≤ t := le_max_left 1 m
  have hmt : m ≤ t := le_max_right 1 m
  have ht_va : (L ^ (t : ℤ) * M).IsVeryAmple π := hm t hmt
  have : Nontrivial X := nontrivial_of_dim (by rw [dim]; decide)
  obtain ⟨Z, hne, j, hcl, _, hsm, hpZ, s, hc⟩ := hyperplane ht_va hp
  have := hcl
  have := hsm
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j π
  have hrest : hd π 1 - hd π (1 / (L ^ (t : ℤ) * M)) = hd (j ≫ π) 1 := by
    let B : X.Line := L ^ (t : ℤ) * M
    let L1 : Z.Line := j.lineMap (1 : X.Line)
    let v : (1 : X.Line).toMod.Hom (j.map𝒪.pushMod L1.toMod) :=
      (j.map𝒪.mapLine (1 : X.Line)).transpose
    have hcounit (y : Z) (a : X.Os (j y)) :
        j.map𝒪.counitMod L1.toMod y (v (j y) a) = j.mapOs y a :=
      (j.map𝒪.mapLine (1 : X.Line)).counitMod_transpose y a
    have hbij (y : Z) : Bijective (j.map𝒪.counitMod L1.toMod y) :=
      (j.map𝒪.isPush_counitMod L1.toMod).bijective_of_isInducing
        (IsClosedImmersion.isClosedEmbedding j).isInducing y
    have hsub {x : X} (hx : x ∉ Set.range j) :
        Subsingleton (j.map𝒪.pushMod L1.toMod x) :=
      ((ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding j)).mp
        (j.map𝒪.isPush_counitMod L1.toMod)).2 x hx
    have hsurj (x : X) : Surjective (v x) := by
      by_cases hx : x ∈ Set.range j
      · obtain ⟨y, rfl⟩ := hx
        intro b
        obtain ⟨a, ha⟩ := j.stalkMap_surjective y (j.map𝒪.counitMod L1.toMod y b)
        exact ⟨a, (hbij y).1 ((hcounit y a).trans ha)⟩
      · exact fun _ => ⟨0, (hsub hx).allEq _ _⟩
    have hsupp : (j.ker.support : Set X) = Set.range j :=
      j.support_ker.trans (IsClosedImmersion.isClosedEmbedding j).isClosed_range.closure_eq
    have hv0 (x : X) (a : X.Os x) : v x a = 0 ↔ a ∈ j.ker.stalk x := by
      by_cases hx : x ∈ Set.range j
      · obtain ⟨y, rfl⟩ := hx
        rw [← (hbij y).1.eq_iff, hcounit, map_zero, j.stalk_ker]
        rfl
      · have hsubx := hsub hx
        rw [← hsupp] at hx
        have htop : j.ker.stalk x = ⊤ := not_ne_iff.mp
          (mt j.ker.mem_support_iff_stalk_ne_top.mpr hx)
        rw [htop]
        exact ⟨fun _ => trivial, fun _ => Subsingleton.elim ..⟩
    have hreg : ((1 / B)⁻¹ * 1).Reg s := by
      rw [inv_div, div_mul_cancel]
      exact hc.reg
    let u : (1 / B).toMod.Hom (1 : X.Line).toMod :=
      ModSh.homOfLine s (fun x _ => hreg x)
    have hses : ModSh.ShortExact u v := by
      refine ⟨fun x => (hc.regular x).right, fun x a => ?_, hsurj⟩
      rw [hv0, hc.stalk, Ideal.mem_span_singleton']
      rfl
    have := IsProjective.isProper π
    have := LocallyOfFiniteType.isLocallyNoetherian π
    have hsub_inv : Subsingleton ((1 / B).toMod.H 1) :=
      DML.KodairaHOneVanish.subsingleton_H_one_inv_of_isVeryAmple π dim hp ht_va
    have hL1 : (1 : Z.Line).toMod = L1.toMod := congrArg LineBundle.toMod (map_one j.lineMap).symm
    rw [hd, hd, hd, hL1, ← h0_push π j L1.toMod]
    have hfin1 := finite_S π (1 : X.Line).fp
    have hfinP := finite_S π (L1.fp.pushMod j)
    let mapu : S π (1 / B).toMod →ₗ[K] S π (1 : X.Line).toMod :=
      { toFun := u.sections
        map_add' := map_add _
        map_smul' := fun c x => u.sections.map_smul (π.spSections c) x }
    let mapv : S π (1 : X.Line).toMod →ₗ[K] S π (j.map𝒪.pushMod L1.toMod) :=
      { toFun := v.sections
        map_add' := map_add _
        map_smul' := fun c x => v.sections.map_smul (π.spSections c) x }
    have hex : Exact u.sections v.sections := by
      intro x
      rw [← (j.map𝒪.pushMod L1.toMod).hZero.injective.eq_iff, map_zero,
        ← ModSh.Hom.H_hZero, hses.les.mid 0]
      unfold Set.range
      change (∃ a, _) ↔ _
      rw [(1 / B).toMod.hZero.surjective.exists]
      simp_rw [ModSh.Hom.H_hZero, (1 : X.Line).toMod.hZero.injective.eq_iff]
      rfl
    have hex' : Exact mapu mapv := hex
    have hinj : Injective mapu := by
      change Injective ⇑u.sections
      intro s₁ s₂ hst
      ext x
      exact hses.inj x (congrArg (fun a => a.app x ()) hst)
    have hsurj : Surjective mapv := by
      change Surjective ⇑v.sections
      intro y
      let z := (j.map𝒪.pushMod L1.toMod).hZero y
      have hcz : hses.conn (show (0 : ℤ) + 1 = 1 from rfl) z = 0 :=
        @Subsingleton.elim _ hsub_inv (hses.conn (show (0 : ℤ) + 1 = 1 from rfl) z) 0
      obtain ⟨w, hw⟩ := (hses.les.right (show (0 : ℤ) + 1 = 1 from rfl) z).mp hcz
      refine ⟨(1 : X.Line).toMod.hZero.symm w, ?_⟩
      apply (j.map𝒪.pushMod L1.toMod).hZero.injective
      rw [← ModSh.Hom.H_hZero, AddEquiv.apply_symm_apply, hw]
    have hrank : h0 π (1 : X.Line).toMod - h0 π (1 / B).toMod =
        (Module.finrank K mapv.range : ℤ) := by
      rw [h0, h0, ← mapv.finrank_range_add_finrank_ker,
        hex'.linearMap_ker_eq, LinearMap.finrank_range_of_inj hinj, Nat.cast_add, add_sub_cancel_right]
    rw [hrank, h0, LinearMap.range_eq_top.mpr hsurj, finrank_top]
  have h1_Z : hd (j ≫ π) 1 ≤ 1 := by
    have h1_eq := hd_one_eq_one π
    have hnn := hd_nonneg π (1 / (L ^ (t : ℤ) * M))
    omega
  have : ConnectedSpace Z := connected_of_hd_one_le (j ≫ π) h1_Z
  have : AlgebraicGeometry.IsIntegral Z := (j ≫ π).isIntegral_of_smooth
  exact ⟨t, Z, hne, inferInstance, j, hcl, hsm, hpZ, s, ht1, ht_va, hc⟩

omit [IsAlgClosed K] [CharZero K] [IsProjective π] in
/-- Core DVR/multiplicity-one lemma: for a smooth integral curve `j : Z ⟶ X`
with `Cut j B s`, at `z = j (genericPoint Z)`, `s z` is associated to `primeEquation z z`. -/
private lemma smooth_integral_cut_local (dim : topologicalKrullDim X = 2)
    {Z : Scheme.{0}} [Nonempty Z] [AlgebraicGeometry.IsIntegral Z]
    {B : X.Line} (j : Z ⟶ X) [IsClosedImmersion j] [Smooth (j ≫ π)]
    (hdimZ : topologicalKrullDim Z = 1) {s : X.Raw} (hc : Cut j B s) :
    let z := j (genericPoint Z)
    Order.height z = 1 ∧ Associated (s z) (primeEquation z z) := by
  let z := j (genericPoint Z)
  have hz : Order.height z = 1 := by
    have h := Scheme.dim_eq_height (x := genericPoint Z) (fun a => genericPoint_specializes a)
    rw [← j.height_of_isClosedImmersion, hdimZ] at h
    exact WithBot.coe_eq_coe.mp h.symm
  have : IsDiscreteValuationRing (X.Os z) := dvr_prime (rank_two π dim) z hz
  have hmax_j : RingHom.ker (j.mapOs (genericPoint Z)) = IsLocalRing.maximalIdeal (X.Os z) := by
    let g := j.mapOs (genericPoint Z)
    let _ := Z.fieldGeneric
    apply le_antisymm (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top g))
    intro a ha
    by_contra hn
    exact IsLocalRing.notMem_maximalIdeal.mpr
      (IsUnit.of_map g a (isUnit_iff_ne_zero.mpr hn)) ha
  have hmax_p : Ideal.span {primeEquation z z} = IsLocalRing.maximalIdeal (X.Os z) := by
    have hPc := prime_curve_cut π dim z hz
    have h1 : (incl z).ker.stalk z = Ideal.span {primeEquation z z} := by
      have h := hPc.stalk (incl z (genericPoint (locus z)))
      rwa [locus_generic] at h
    rw [← h1]
    exact stalk_at_prime z
  refine ⟨hz, Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [← hc.stalk z, j.stalk_ker (genericPoint Z), hmax_j, hmax_p]

omit [CharZero K] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] in
private lemma degree_of_range_eq {Y : Scheme.{0}} (ρ : Y ⟶ Sp K) [IsProjective ρ]
    {A B : Scheme.{0}} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    (j : A ⟶ Y) [IsClosedImmersion j] (k : B ⟶ Y) [IsClosedImmersion k]
    (hdimA : topologicalKrullDim A = 1) (hdimB : topologicalKrullDim B = 1)
    (h : Set.range j = Set.range k) (L : Y.Line) :
    degree (j.lineMap L) = degree (k.lineMap L) := by
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j ρ
  have := IsProjective.of_isClosedImmersion k
  have := IsProjective.comp k ρ
  obtain ⟨u, hu_iso, hu⟩ := presentation_iso h
  have hzeros : ∀ {P Q : Scheme.{0}} (e : P ⟶ Q) [IsIso e] (s : Q.Raw),
      zeros (e.rawMap s) = zeros s := by
    intro P Q e _ s
    refine finsum_eq_of_bijective _ ⟨e.isOpenEmbedding.injective, e.surjective⟩ fun x => ?_
    rw [Module.length_quotient, Module.length_quotient]
    have h1 : Ideal.span {e.rawMap s x} = (Ideal.span {s (e x)}).map (e.mapOs x) := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    rw [h1, ← Ideal.coheight_comap_of_surjective _ (e.bijective_mapOs x).surjective,
      Ideal.comap_map_of_bijective _ (e.bijective_mapOs x)]
  have hisDeg : ∀ {P Q : Scheme.{0}} (e : P ⟶ Q) [IsIso e] {M : Q.Line} {d : ℤ},
      IsDegree M d → IsDegree (e.lineMap M) d := by
    intro P Q e _ M d ⟨N, s, t, hs, ns, ht, nt, hd⟩
    have ne (v : Q.Raw) (nv : ∀ x, v x ≠ 0) (x : P) : e.rawMap v x ≠ 0 :=
      (map_ne_zero_iff _ (e.bijective_mapOs x).injective).mpr (nv _)
    exact ⟨e.lineMap N, _, _, by simpa only [map_mul] using hs.pull e,
      ne s ns, ht.pull e, ne t nt, by rw [hzeros, hzeros]; exact hd⟩
  have hk_deg : IsDegree (k.lineMap L) (degree (k.lineMap L)) :=
    (isDegree_iff (k ≫ ρ) hdimB).mpr rfl
  have hu_deg : IsDegree (u.lineMap (k.lineMap L)) (degree (k.lineMap L)) := hisDeg u hk_deg
  have hcomp : u.lineMap (k.lineMap L) = (u ≫ k).lineMap L :=
    congrArg (fun m => m L) (Scheme.Hom.comp_lineMap u k).symm
  rw [hcomp, hu] at hu_deg
  exact (isDegree_iff (j ≫ ρ) hdimA).mp hu_deg

omit [CharZero K] in
/-- For a smooth integral Cartier curve `j : Z ⟶ X` cut out by `B`, `B ≅ primeLine z`
and `degree (j.lineMap N) = intersection π dim B N`. -/
private lemma cut_prime_iso (dim : topologicalKrullDim X = 2)
    {Z : Scheme.{0}} [Nonempty Z] [AlgebraicGeometry.IsIntegral Z]
    {B : X.Line} (j : Z ⟶ X) [IsClosedImmersion j] [Smooth (j ≫ π)]
    (hdimZ : topologicalKrullDim Z = 1) {s : X.Raw} (hc : Cut j B s) :
    let z := j (genericPoint Z)
    Order.height z = 1 ∧ B.Isomorphic (primeLine z) ∧
      ∀ N : X.Line, degree (j.lineMap N) = intersection π dim B N := by
  have := IsProjective.isProper π
  let z := j (genericPoint Z)
  have hrange : Set.range j = closure {z} := by
    apply Subset.antisymm
    · rintro _ ⟨y, rfl⟩
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes y).map j.continuous)
    · have hcl : IsClosed (Set.range j) := j.isClosedMap.isClosed_range
      exact closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self (genericPoint Z))) hcl
  obtain ⟨hz, hassoc⟩ := smooth_integral_cut_local π dim j hdimZ hc
  have hB_fn : ∀ y : X, B.coeff y * X.atGen s = X.toFn y (s y) := fun y =>
    ((hc.reg y).toFn).symm
  have hP_fn : ∀ y : X, (primeLine z).coeff y * X.atGen (primeEquation z) =
      X.toFn y (primeEquation z y) := fun y =>
    (((prime_curve_cut π dim z hz).reg y).toFn).symm
  have hsne : s ≠ 0 := fun e => by
    have hsz : s z = 0 := congrFun e z
    have hreg : IsRegular (0 : X.Os z) := hsz ▸ hc.regular z
    exact hreg.ne_zero rfl
  have hu_gen : X.atGen s ≠ 0 := (gen_unit_of_ne hc.reg hsne).ne_zero
  have hpne_s : primeEquation z ≠ 0 := fun e =>
    prime_equation_ne (rank_two π dim) hz z (congrFun e z)
  have hp_gen : X.atGen (primeEquation z) ≠ 0 :=
    (gen_unit_of_ne (prime_curve_cut π dim z hz).reg hpne_s).ne_zero
  have hiso : B.Isomorphic (primeLine z) := by
    apply frame_iso π dim (div_ne_zero hp_gen hu_gen)
    intro y hy
    by_cases hyz : y = z
    · subst hyz
      obtain ⟨u, hu⟩ := hassoc.symm
      have hEq : (primeLine z / B).coeff z * (X.atGen (primeEquation z) / X.atGen s) =
          (X.toFn z u.val)⁻¹ := by
        rw [coeff_div]
        have hBz : B.coeff z = X.toFn z (s z) / X.atGen s := by
          rw [← hB_fn z, mul_div_cancel_right₀ _ hu_gen]
        have hPz : (primeLine z).coeff z = X.toFn z (primeEquation z z) / X.atGen (primeEquation z) := by
          rw [← hP_fn z, mul_div_cancel_right₀ _ hp_gen]
        rw [hBz, hPz, ← hu, map_mul]
        have hu_ne : X.toFn z u.val ≠ 0 :=
          (map_ne_zero_iff _ (X.toFn_injective z)).mpr u.ne_zero
        have hpz_ne : X.toFn z (primeEquation z z) ≠ 0 :=
          (map_ne_zero_iff _ (X.toFn_injective z)).mpr (prime_equation_ne (rank_two π dim) hz z)
        have hsz_eq : X.toFn z (primeEquation z z) / X.atGen (primeEquation z) /
            (X.toFn z (primeEquation z z) * X.toFn z u.val / X.atGen s) *
            (X.atGen (primeEquation z) / X.atGen s) = (X.toFn z u.val)⁻¹ := by
          field_simp [hu_gen, hp_gen, hpz_ne, hu_ne]
        rw [hsz_eq]
      rw [hEq]
      exact (LocalUnit.of_unit u.isUnit).inv
    · have hyr : y ∉ Set.range j := fun hmem => hyz (prime_eq_of_mem hz hy (hrange ▸ hmem))
      have hu_s : IsUnit (s y) := (hc.unit_iff y).mpr hyr
      have hu_p : IsUnit (primeEquation z y) :=
        (prime_equation_unit (rank_two π dim) hz y).mpr (fun hmem => hyz (prime_eq_of_mem hz hy hmem))
      have hEq : (primeLine z / B).coeff y * (X.atGen (primeEquation z) / X.atGen s) =
          X.toFn y (primeEquation z y) * (X.toFn y (s y))⁻¹ := by
        rw [coeff_div]
        have hBy : B.coeff y = X.toFn y (s y) / X.atGen s := by
          rw [← hB_fn y, mul_div_cancel_right₀ _ hu_gen]
        have hPy : (primeLine z).coeff y = X.toFn y (primeEquation z y) / X.atGen (primeEquation z) := by
          rw [← hP_fn y, mul_div_cancel_right₀ _ hp_gen]
        rw [hBy, hPy]
        have hsy_ne : X.toFn y (s y) ≠ 0 := (map_ne_zero_iff _ (X.toFn_injective y)).mpr hu_s.ne_zero
        field_simp [hu_gen, hp_gen, hsy_ne]
      rw [hEq]
      exact (LocalUnit.of_unit hu_p).mul (LocalUnit.of_unit hu_s).inv
  refine ⟨hz, hiso, fun N => ?_⟩
  have := IsProjective.of_isClosedImmersion (incl z)
  have := IsProjective.comp (incl z) π
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j π
  have hdeg_eq : degree (j.lineMap N) = weight N z :=
    degree_of_range_eq π j (incl z) hdimZ (locus_dim z hz) (hrange.trans (locus_range z).symm) N
  rw [hdeg_eq, ← intersection_prime π dim hz N, intersection_comm,
    intersection_iso_left π dim hiso N, intersection_comm]

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] [IsProjective π] in
/-- Additivity of `hd` over a finite irreducible clopen partition of a smooth pure 1-dimensional scheme. -/
private lemma hd_clopen_sum_aux :
    ∀ (n : ℕ) {Y : Scheme.{0}} (ρ : Y ⟶ Sp K) [IsProjective ρ] [Smooth ρ] (_hp : Pure ρ 1)
      (F : Finset Y.Opens) (_ : F.card = n)
      (_ : ∀ U ∈ F, IsClosed (U : Set Y))
      (_ : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint (U : Set Y) (V : Set Y))
      (_ : ∀ y : Y, ∃ U ∈ F, y ∈ U)
      (_ : ∀ U ∈ F, IrreducibleSpace U) (L : Y.Line),
      hd ρ L = ∑ U ∈ F, hd (U.ι ≫ ρ) (U.ι.lineMap L) := by
  intro n
  induction n with
  | zero =>
    intro Y ρ _ _ _ F hcard _ _ hcov _ L
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    have : IsEmpty Y := ⟨fun y => by
      obtain ⟨U, hU, _⟩ := hcov y
      rw [Finset.card_eq_zero.mp hcard] at hU
      exact Finset.notMem_empty U hU⟩
    have : Module.Finite K (S ρ L.toMod) := finite_S ρ L.fp
    have : Subsingleton (S ρ L.toMod) := by
      constructor
      intro a b
      exact Sheets.Hom.ext (funext fun w => isEmptyElim w)
    change (Module.finrank K (S ρ L.toMod) : ℤ) = 0
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  | succ n ih =>
    classical
    intro Y ρ _ _ hp F hcard hclosed hdisj hcov hirr L
    obtain ⟨U, hU⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    let T := F.erase U
    have hTcard : T.card = n := by
      rw [Finset.card_erase_of_mem hU, hcard]; omega
    have hUc : IsClosed (U : Set Y) := hclosed U hU
    have : IsClosedImmersion U.ι :=
      ⟨⟨U.ι.isOpenEmbedding.isEmbedding, U.range_ι.symm ▸ hUc⟩⟩
    have : IsProjective (U.ι ≫ ρ) := IsProjective.comp U.ι ρ
    have : Smooth (U.ι ≫ ρ) := inferInstance
    let V : Y.Opens := ⟨(U : Set Y)ᶜ, hUc.isOpen_compl⟩
    have hVc : IsClosed (V : Set Y) := U.isOpen.isClosed_compl
    have : IsClosedImmersion V.ι :=
      ⟨⟨V.ι.isOpenEmbedding.isEmbedding, V.range_ι.symm ▸ hVc⟩⟩
    have : IsProjective (V.ι ≫ ρ) := IsProjective.comp V.ι ρ
    have : Smooth (V.ι ≫ ρ) := inferInstance
    have hcomp : Set.range V.ι = (Set.range U.ι)ᶜ := by
      rw [V.range_ι, U.range_ι]; rfl
    rw [hd_split (π := ρ) U.ι V.ι hcomp L]
    let lift : Y.Opens → Scheme.Opens V := fun W =>
      ⟨V.ι ⁻¹' (W : Set Y), W.isOpen.preimage V.ι.continuous⟩
    let T' : Finset (Scheme.Opens V) := T.image lift
    have hlift_inj : Set.InjOn lift T := by
      intro W₁ hW₁ W₂ hW₂ heq
      have hd₁ := hdisj W₁ (Finset.mem_of_mem_erase hW₁) U hU (Finset.ne_of_mem_erase hW₁)
      have hd₂ := hdisj W₂ (Finset.mem_of_mem_erase hW₂) U hU (Finset.ne_of_mem_erase hW₂)
      ext x
      by_cases hxU : x ∈ U
      · exact ⟨fun h => (hd₁.le_bot ⟨h, hxU⟩).elim, fun h => (hd₂.le_bot ⟨h, hxU⟩).elim⟩
      · have hxV : x ∈ V := hxU
        have h1 : (⟨x, hxV⟩ : V) ∈ lift W₁ ↔ (⟨x, hxV⟩ : V) ∈ lift W₂ := by rw [heq]
        exact h1
    have hT'card : T'.card = n := by
      rw [Finset.card_image_of_injOn hlift_inj, hTcard]
    have hT'sum : hd (V.ι ≫ ρ) (V.ι.lineMap L) =
        ∑ W ∈ T, hd ((W ⊓ V).ι ≫ ρ) ((W ⊓ V).ι.lineMap L) := by
      rw [ih (V.ι ≫ ρ) (hp.pull V.ι) T' hT'card]
      · rw [Finset.sum_image hlift_inj]
        refine Finset.sum_congr rfl fun W hW => ?_
        let W' : Scheme.Opens V := lift W
        have hW'c : IsClosed (W' : Set V) :=
          (hclosed W (Finset.mem_of_mem_erase hW)).preimage V.ι.continuous
        have : IsClosedImmersion W'.ι :=
          ⟨⟨W'.ι.isOpenEmbedding.isEmbedding, W'.range_ι.symm ▸ hW'c⟩⟩
        have hWVc : IsClosed ((W ⊓ V : Y.Opens) : Set Y) :=
          (hclosed W (Finset.mem_of_mem_erase hW)).inter hVc
        have : IsClosedImmersion (W ⊓ V).ι :=
          ⟨⟨(W ⊓ V).ι.isOpenEmbedding.isEmbedding, (W ⊓ V).range_ι.symm ▸ hWVc⟩⟩
        have : IsProjective ((W ⊓ V).ι ≫ ρ) := IsProjective.comp (W ⊓ V).ι ρ
        have : IsProjective ((W'.ι ≫ V.ι) ≫ ρ) := IsProjective.comp (W'.ι ≫ V.ι) ρ
        have : Smooth ((W ⊓ V).ι ≫ ρ) := inferInstance
        have : Smooth ((W'.ι ≫ V.ι) ≫ ρ) := inferInstance
        have hrange : Set.range (W'.ι ≫ V.ι) = Set.range (W ⊓ V).ι := by
          have h1 : Set.range (W'.ι ≫ V.ι) = V.ι '' (W' : Set V) := by
            ext x
            simp only [Set.mem_range, Set.mem_image, Scheme.Hom.comp_apply]
            constructor
            · rintro ⟨a, rfl⟩
              exact ⟨a.1, a.2, rfl⟩
            · rintro ⟨y, hy, rfl⟩
              exact ⟨⟨y, hy⟩, rfl⟩
          rw [h1, (W ⊓ V).range_ι]
          ext x
          simp only [Set.mem_image]
          constructor
          · rintro ⟨a, hyW, rfl⟩
            exact ⟨hyW, a.2⟩
          · rintro ⟨hyW, hyV⟩
            exact ⟨⟨x, hyV⟩, hyW, rfl⟩
        have hline : W'.ι.lineMap (V.ι.lineMap L) = (W'.ι ≫ V.ι).lineMap L :=
          congrArg (fun m => m L) (Scheme.Hom.comp_lineMap W'.ι V.ι).symm
        have : IrreducibleSpace W := hirr W (Finset.mem_of_mem_erase hW)
        have hdWU := hdisj W (Finset.mem_of_mem_erase hW) U hU (Finset.ne_of_mem_erase hW)
        have hWV_eq : (W ⊓ V : Set Y) = (W : Set Y) := by
          ext x
          change x ∈ (W : Set Y) ∧ x ∈ (V : Set Y) ↔ x ∈ (W : Set Y)
          exact ⟨fun h => h.1, fun hxW => ⟨hxW, fun hxU => hdWU.le_bot ⟨hxW, hxU⟩⟩⟩
        by_cases hWV : Nonempty (W ⊓ V : Y.Opens)
        · obtain ⟨⟨y₀, hy₀W, hy₀V⟩⟩ := hWV
          have : Nonempty (W ⊓ V : Y.Opens) := ⟨⟨y₀, hy₀W, hy₀V⟩⟩
          have : Nonempty W' := ⟨⟨⟨y₀, hy₀V⟩, hy₀W⟩⟩
          have hirrWV : IrreducibleSpace (W ⊓ V : Y.Opens) :=
            isIrreducible_iff_irreducibleSpace.mp (by
              change IsIrreducible ((W ⊓ V : Y.Opens) : Set Y)
              rw [show ((W ⊓ V : Y.Opens) : Set Y) = (W : Set Y) from hWV_eq,
                show (W : Set Y) = Set.range (Subtype.val : W → Y) from Subtype.range_coe.symm,
                ← Set.image_univ]
              exact (IrreducibleSpace.isIrreducible_univ W).image Subtype.val continuous_subtype_val.continuousOn)
          have : IrreducibleSpace (W ⊓ V : Y.Opens) := hirrWV
          have : ConnectedSpace (W ⊓ V : Y.Opens) := ⟨⟨⟨y₀, hy₀W, hy₀V⟩⟩⟩
          have : AlgebraicGeometry.IsIntegral (W ⊓ V : Y.Opens) := ((W ⊓ V).ι ≫ ρ).isIntegral_of_smooth
          have : IsOpenImmersion (W'.ι ≫ V.ι) := inferInstance
          have hrangeW : Set.range (W'.ι ≫ V.ι) = (W : Set Y) := by
            rw [hrange, (W ⊓ V).range_ι]
            ext x
            change x ∈ (W : Set Y) ∧ x ∈ (V : Set Y) ↔ x ∈ (W : Set Y)
            exact ⟨fun h => h.1, fun hxW => ⟨hxW, fun hxU => hdWU.le_bot ⟨hxW, hxU⟩⟩⟩
          have hmem_W : ∀ a : ↑W', (W'.ι ≫ V.ι) a ∈ (W : Set Y) := fun a =>
            hrangeW ▸ Set.mem_range_self a
          have hex_preW : ∀ x : W, ∃ a : ↑W', (W'.ι ≫ V.ι) a = x.1 := fun x =>
            Set.mem_range.mp (by rw [hrangeW]; exact x.2)
          choose invW hinvW using hex_preW
          let e : ↑W' ≃ₜ W :=
            { toFun := fun a => ⟨(W'.ι ≫ V.ι) a, hmem_W a⟩
              invFun := invW
              left_inv := fun a => (W'.ι ≫ V.ι).isOpenEmbedding.injective (hinvW ⟨(W'.ι ≫ V.ι) a, hmem_W a⟩)
              right_inv := fun x => Subtype.ext (hinvW x)
              continuous_toFun := (W'.ι ≫ V.ι).continuous.subtype_mk hmem_W
              continuous_invFun := (W'.ι ≫ V.ι).isOpenEmbedding.isEmbedding.continuous_iff.mpr
                (by
                  have hcomp : ((W'.ι ≫ V.ι) ∘ invW : W → Y) = Subtype.val := funext hinvW
                  exact hcomp.symm ▸ continuous_subtype_val) }
          have hW'_univ : IsIrreducible (Set.univ : Set ↑W') := by
            have himg : e.symm '' (Set.univ : Set W) = Set.univ := by
              rw [Set.image_univ]
              exact Set.range_eq_univ.mpr e.symm.surjective
            rw [← himg]
            exact (IrreducibleSpace.isIrreducible_univ W).image e.symm e.symm.continuous.continuousOn
          have : IrreducibleSpace ↑W' :=
            { isPreirreducible_univ := hW'_univ.2
              toNonempty := ⟨⟨⟨y₀, hy₀V⟩, hy₀W⟩⟩ }
          have : ConnectedSpace ↑W' := ⟨⟨⟨⟨y₀, hy₀V⟩, hy₀W⟩⟩⟩
          have : AlgebraicGeometry.IsIntegral W' := (W'.ι ≫ V.ι ≫ ρ).isIntegral_of_smooth
          have hcl_range : IsClosed (Set.range (W'.ι ≫ V.ι)) := by
            rw [hrange, (W ⊓ V).range_ι]
            exact hWVc
          have : IsClosedImmersion (W'.ι ≫ V.ι) :=
            ⟨⟨(W'.ι ≫ V.ι).isOpenEmbedding.isEmbedding, hcl_range⟩⟩
          let U0 : Y.Opens := ⟨(Set.range (W'.ι ≫ V.ι))ᶜ, hcl_range.isOpen_compl⟩
          have hU0c : IsClosed (U0 : Set Y) := (W'.ι ≫ V.ι).isOpenEmbedding.isOpen_range.isClosed_compl
          have : IsClosedImmersion U0.ι :=
            ⟨⟨U0.ι.isOpenEmbedding.isEmbedding, U0.range_ι.symm ▸ hU0c⟩⟩
          have hcomp1 : Set.range U0.ι = (Set.range (W'.ι ≫ V.ι))ᶜ := U0.range_ι
          have hcomp2 : Set.range U0.ι = (Set.range (W ⊓ V).ι)ᶜ := by
            rw [U0.range_ι]
            exact congrArg Compl.compl hrange
          have hsplit1 := hd_split (π := ρ) (W'.ι ≫ V.ι) U0.ι hcomp1 L
          have hsplit2 := hd_split (π := ρ) (W ⊓ V).ι U0.ι hcomp2 L
          rw [hline, ← Category.assoc]
          change hd ((W'.ι ≫ V.ι) ≫ ρ) ((W'.ι ≫ V.ι).lineMap L) =
            hd ((W ⊓ V).ι ≫ ρ) ((W ⊓ V).ι.lineMap L)
          omega
        · have : IsEmpty (W ⊓ V : Y.Opens) := ⟨fun ⟨y, hyW, hyV⟩ => hWV ⟨⟨y, hyW, hyV⟩⟩⟩
          have : IsEmpty W' := ⟨fun ⟨⟨y, hyV⟩, hyW⟩ => hWV ⟨⟨y, hyW, hyV⟩⟩⟩
          have hz1 : hd ((W ⊓ V).ι ≫ ρ) ((W ⊓ V).ι.lineMap L) = 0 := by
            have : Module.Finite K (S ((W ⊓ V).ι ≫ ρ) ((W ⊓ V).ι.lineMap L).toMod) :=
              finite_S ((W ⊓ V).ι ≫ ρ) ((W ⊓ V).ι.lineMap L).fp
            have : Subsingleton (S ((W ⊓ V).ι ≫ ρ) ((W ⊓ V).ι.lineMap L).toMod) :=
              ⟨fun a b => Sheets.Hom.ext (funext fun w => isEmptyElim w)⟩
            change (Module.finrank K (S ((W ⊓ V).ι ≫ ρ) ((W ⊓ V).ι.lineMap L).toMod) : ℤ) = 0
            rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
          have hz2 : hd ((W'.ι ≫ V.ι) ≫ ρ) (W'.ι.lineMap (V.ι.lineMap L)) = 0 := by
            have : Module.Finite K (S ((W'.ι ≫ V.ι) ≫ ρ) (W'.ι.lineMap (V.ι.lineMap L)).toMod) :=
              finite_S ((W'.ι ≫ V.ι) ≫ ρ) (W'.ι.lineMap (V.ι.lineMap L)).fp
            have : Subsingleton (S ((W'.ι ≫ V.ι) ≫ ρ) (W'.ι.lineMap (V.ι.lineMap L)).toMod) :=
              ⟨fun a b => Sheets.Hom.ext (funext fun w => isEmptyElim w)⟩
            change (Module.finrank K (S ((W'.ι ≫ V.ι) ≫ ρ) (W'.ι.lineMap (V.ι.lineMap L)).toMod) : ℤ) = 0
            rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
          change hd ((W'.ι ≫ V.ι) ≫ ρ) (W'.ι.lineMap (V.ι.lineMap L)) =
            hd ((W ⊓ V).ι ≫ ρ) ((W ⊓ V).ι.lineMap L)
          rw [hz2, hz1]
      · intro W' hW'
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hW'
        exact (hclosed W (Finset.mem_of_mem_erase hW)).preimage V.ι.continuous
      · intro W₁' hW₁' W₂' hW₂' hne
        obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp hW₁'
        obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp hW₂'
        have hneW : W₁ ≠ W₂ := fun e => hne (congrArg lift e)
        have hd := hdisj W₁ (Finset.mem_of_mem_erase hW₁) W₂ (Finset.mem_of_mem_erase hW₂) hneW
        rw [Set.disjoint_left]
        intro ⟨y, hyV⟩ hy₁ hy₂
        exact hd.le_bot ⟨hy₁, hy₂⟩
      · intro ⟨y, hyV⟩
        obtain ⟨W, hW, hyW⟩ := hcov y
        have hWT : W ∈ T := by
          by_cases hWU : W = U
          · subst hWU
            exact (hyV hyW).elim
          · exact Finset.mem_erase.mpr ⟨hWU, hW⟩
        exact ⟨lift W, Finset.mem_image_of_mem lift hWT, hyW⟩
      · intro W' hW'
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hW'
        have : IrreducibleSpace W := hirr W (Finset.mem_of_mem_erase hW)
        have hdWU := hdisj W (Finset.mem_of_mem_erase hW) U hU (Finset.ne_of_mem_erase hW)
        let W'0 : Scheme.Opens V := lift W
        let f0 : W → ↑V := fun x => ⟨x.1, fun hxU => hdWU.le_bot ⟨x.2, hxU⟩⟩
        have hf0_cont : Continuous f0 := Continuous.subtype_mk continuous_subtype_val _
        have hW'0_mem : ∀ x : W, f0 x ∈ (W'0 : Set ↑V) := fun x => x.2
        have hW'0_coe : (W'0 : Set ↑V) = f0 '' (Set.univ : Set W) := by
          ext x
          constructor
          · intro hx; exact ⟨⟨x.1, hx⟩, Set.mem_univ _, Subtype.ext rfl⟩
          · rintro ⟨⟨y, hy⟩, _, rfl⟩; exact hy
        have h2 : IsIrreducible (W'0 : Set ↑V) := by
          rw [hW'0_coe]
          exact (IrreducibleSpace.isIrreducible_univ W).image f0 hf0_cont.continuousOn
        exact isIrreducible_iff_irreducibleSpace.mp h2
    rw [hT'sum, ← Finset.add_sum_erase F _ hU]
    congr 1
    refine Finset.sum_congr rfl fun W hW => ?_
    have hd := hdisj W (Finset.mem_of_mem_erase hW) U hU (Finset.ne_of_mem_erase hW)
    have hWV : W ⊓ V = W := by
      ext x
      change x ∈ (W : Set Y) ∧ x ∈ (V : Set Y) ↔ x ∈ (W : Set Y)
      exact ⟨fun h => h.1, fun hxW => ⟨hxW, fun hxU => hd.le_bot ⟨hxW, hxU⟩⟩⟩
    rw [hWV]

omit [CharZero K] in
/-- For a smooth Cartier curve `j_M : Z_M ⟶ X` cut out by `M`,
`Leading 2 (fun n => hd π (M ^ n)) (intersection π dim M M)`. -/
private lemma leading_two_self {M : X.Line} (hM : M.IsVeryAmple π) (hp : Pure π 2) :
    Leading 2 (fun n => hd π (M ^ n)) (intersection π dim M M) := by
  classical
  have := IsProjective.isProper π
  have : Nontrivial X := nontrivial_of_dim (by rw [dim]; decide)
  obtain ⟨Z, hne, j, hcl, _, hsm, hpZ, s, hc⟩ := hyperplane hM hp
  have := hcl
  have := hsm
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j π
  have := QuasiCompact.compactSpace_of_compactSpace (j ≫ π)
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ π)
  have : AlgebraicGeometry.IsNoetherian Z := {}
  have hfin : (irreducibleComponents Z).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let S : Finset (Set Z) := hfin.toFinset
  have hS_mem : ∀ C ∈ S, C ∈ irreducibleComponents Z := fun C hC => hfin.mem_toFinset.mp hC
  let U : Set Z → Z.Opens := fun C =>
    if hC : C ∈ S then
      ⟨C, ((j ≫ π).isClopen_component_of_smooth (hS_mem C hC)).isOpen⟩
    else ⊤
  have hU_coe : ∀ C ∈ S, (U C : Set Z) = C := fun C hC => by simp [U, hC]
  have hS_closed : ∀ C ∈ S, IsClosed (U C : Set Z) := fun C hC => by
    rw [hU_coe C hC]
    exact isClosed_of_mem_irreducibleComponents C (hS_mem C hC)
  have hU_inj : Set.InjOn U S := by
    intro C₁ hC₁ C₂ hC₂ heq
    have h1 := congrArg (fun W : Z.Opens => (W : Set Z)) heq
    rwa [hU_coe C₁ hC₁, hU_coe C₂ hC₂] at h1
  have hS_disj : ∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint (U C₁ : Set Z) (U C₂ : Set Z) := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [hU_coe C₁ hC₁, hU_coe C₂ hC₂]
    obtain ⟨η₁, hη₁, hc₁⟩ := Scheme.component_iff.mp (hS_mem C₁ hC₁)
    obtain ⟨η₂, hη₂, hc₂⟩ := Scheme.component_iff.mp (hS_mem C₂ hC₂)
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have := (j ≫ π).isDomain_os w
    have h1 : w ≤ η₁ := specializes_iff_mem_closure.mpr (hc₁.symm ▸ hw₁)
    have h2 : w ≤ η₂ := specializes_iff_mem_closure.mpr (hc₂.symm ▸ hw₂)
    have h12 : η₂ ≤ η₁ :=
      Scheme.le_max_of_ge (x := w) h2 (specializes_iff_mem_closure.mpr (hc₁.symm ▸ hw₁)) hη₁
    have h21 : η₁ ≤ η₂ :=
      Scheme.le_max_of_ge (x := w) h1 (specializes_iff_mem_closure.mpr (hc₂.symm ▸ hw₂)) hη₂
    have heq_η : η₁ = η₂ :=
      ((Scheme.le_iff_specializes.mp h21).antisymm (Scheme.le_iff_specializes.mp h12)).eq.symm
    exact hne (hc₁.symm.trans (by rw [heq_η]; exact hc₂))
  have hcomp_exists : ∀ (C : Set Z) (hC : C ∈ S),
      ∃ (zC : X) (wC : Z) (hwC : wC ∈ U C),
        Order.height zC = 1 ∧ Associated (s zC) (primeEquation zC zC) ∧
        degree (((U C).ι ≫ j).lineMap M) = weight M zC ∧
        Set.range ((U C).ι ≫ j) = closure {zC} ∧
        j ((U C).ι (⟨wC, hwC⟩ : U C)) = zC := by
    intro C hC
    let WC : Z.Opens := U C
    have hWC_coe : (WC : Set Z) = C := hU_coe C hC
    have hWc : IsClosed (WC : Set Z) := hS_closed C hC
    have : IsClosedImmersion WC.ι :=
      ⟨⟨WC.ι.isOpenEmbedding.isEmbedding, WC.range_ι.symm ▸ hWc⟩⟩
    have : IsProjective (WC.ι ≫ j ≫ π) := IsProjective.comp WC.ι (j ≫ π)
    have : Smooth (WC.ι ≫ j ≫ π) := inferInstance
    have hneC : C.Nonempty := (hS_mem C hC).1.1
    let x₀ : Z := hneC.some
    have hx₀ : x₀ ∈ WC := by
      change x₀ ∈ (WC : Set Z)
      rw [hWC_coe]; exact hneC.some_mem
    have : Nonempty WC := ⟨⟨x₀, hx₀⟩⟩
    have : IrreducibleSpace WC :=
      isIrreducible_iff_irreducibleSpace.mp (by rw [hWC_coe]; exact (hS_mem C hC).1)
    have : AlgebraicGeometry.IsIntegral WC := (WC.ι ≫ j ≫ π).isIntegral_of_smooth
    have : Smooth ((WC.ι ≫ j) ≫ π) := by rw [Category.assoc]; infer_instance
    have hpC : Pure (WC.ι ≫ j ≫ π) 1 := hpZ.pull WC.ι
    have hdimC : topologicalKrullDim WC = 1 := by
      have := Pure.dim hpC; simpa using this
    let zC : X := (WC.ι ≫ j) (genericPoint WC)
    have hzC : Order.height zC = 1 := by
      have h := Scheme.dim_eq_height (x := genericPoint WC) (fun a => genericPoint_specializes a)
      rw [← (WC.ι ≫ j).height_of_isClosedImmersion, hdimC] at h
      exact WithBot.coe_eq_coe.mp h.symm
    have hmax_wc : RingHom.ker ((WC.ι ≫ j).mapOs (genericPoint WC)) = IsLocalRing.maximalIdeal (X.Os zC) := by
      let WC_s : Scheme.{0} := WC
      let g := (WC.ι ≫ j).mapOs (genericPoint WC)
      let _ : Field (WC_s.Os (genericPoint WC)) := WC_s.fieldGeneric
      apply le_antisymm (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top g))
      intro a ha
      by_contra hn
      have hga_ne : g a ≠ 0 := fun h0 => hn (RingHom.mem_ker.mpr h0)
      exact IsLocalRing.notMem_maximalIdeal.mpr (IsUnit.of_map g a (isUnit_iff_ne_zero.mpr hga_ne)) ha
    have hker_s : RingHom.ker ((WC.ι ≫ j).mapOs (genericPoint WC)) = Ideal.span {s zC} := by
      ext a
      rw [RingHom.mem_ker, Scheme.Hom.comp_mapOs]
      change (WC.ι.mapOs (genericPoint WC)) (j.mapOs (WC.ι (genericPoint WC)) a) = 0 ↔ a ∈ Ideal.span {s zC}
      have hinj := (WC.ι.bijective_mapOs (genericPoint WC)).injective
      have hzero : (WC.ι.mapOs (genericPoint WC)) (j.mapOs (WC.ι (genericPoint WC)) a) = 0 ↔
          j.mapOs (WC.ι (genericPoint WC)) a = 0 :=
        ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
      rw [hzero]
      have h1 : j.mapOs (WC.ι (genericPoint WC)) a = 0 ↔ a ∈ j.ker.stalk zC := by
        change j.mapOs (WC.ι (genericPoint WC)) a = 0 ↔ a ∈ j.ker.stalk (j (WC.ι (genericPoint WC)))
        rw [j.stalk_ker (WC.ι (genericPoint WC))]
        rfl
      rw [h1, hc.stalk zC]
    have hassocC : Associated (s zC) (primeEquation zC zC) := by
      have : IsDiscreteValuationRing (X.Os zC) := dvr_prime (rank_two π dim) zC hzC
      have hmax_p : Ideal.span {primeEquation zC zC} = IsLocalRing.maximalIdeal (X.Os zC) := by
        have hPc := prime_curve_cut π dim zC hzC
        have h1 : (incl zC).ker.stalk zC = Ideal.span {primeEquation zC zC} := by
          have h := hPc.stalk (incl zC (genericPoint (locus zC)))
          rwa [locus_generic] at h
        rw [← h1]
        exact stalk_at_prime zC
      refine Ideal.span_singleton_eq_span_singleton.mp ?_
      rw [← hker_s, hmax_wc, hmax_p]
    have hrangeC : Set.range (WC.ι ≫ j) = closure {zC} := by
      apply Subset.antisymm
      · rintro _ ⟨y, rfl⟩
        exact specializes_iff_mem_closure.mp ((genericPoint_specializes y).map (WC.ι ≫ j).continuous)
      · have hcl : IsClosed (Set.range (WC.ι ≫ j)) := (WC.ι ≫ j).isClosedMap.isClosed_range
        exact closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self (genericPoint WC))) hcl
    have : IsProjective (incl zC) := IsProjective.of_isClosedImmersion (incl zC)
    have : IsProjective (incl zC ≫ π) := IsProjective.comp (incl zC) π
    have hdeg : degree ((WC.ι ≫ j).lineMap M) = weight M zC :=
      degree_of_range_eq π (A := WC) (WC.ι ≫ j) (incl zC)
        hdimC (locus_dim _ hzC) (hrangeC.trans (locus_range _).symm) M
    have hzC_mem : (genericPoint WC).1 ∈ U C := (genericPoint WC).2
    exact ⟨zC, (genericPoint WC).1, hzC_mem, hzC, hassocC, hdeg, hrangeC, rfl⟩
  choose z w hw hw_spec using hcomp_exists
  have hz_inj : Set.InjOn (fun C : S => z C.1 C.2) (Set.univ : Set S) := by
    intro C₁ _ C₂ _ heq
    by_contra hne
    have hneC : C₁.1 ≠ C₂.1 := fun e => hne (Subtype.ext e)
    have hdisj := hS_disj C₁.1 C₁.2 C₂.1 C₂.2 hneC
    have hw₁_mem := hw C₁.1 C₁.2
    have hw₁_eq := (hw_spec C₁.1 C₁.2).2.2.2.2
    have hw₂_mem := hw C₂.1 C₂.2
    have hw₂_eq := (hw_spec C₂.1 C₂.2).2.2.2.2
    have hmem1 : (U C₁.1).ι ⟨w C₁.1 C₁.2, hw₁_mem⟩ ∈ (U C₁.1 : Set Z) :=
      (U C₁.1).range_ι ▸ Set.mem_range_self _
    have hmem2 : (U C₁.1).ι ⟨w C₁.1 C₁.2, hw₁_mem⟩ ∈ (U C₂.1 : Set Z) := by
      have hjeq : (U C₁.1).ι ⟨w C₁.1 C₁.2, hw₁_mem⟩ = (U C₂.1).ι ⟨w C₂.1 C₂.2, hw₂_mem⟩ :=
        j.isEmbedding.injective (hw₁_eq.trans (heq.trans hw₂_eq.symm))
      rw [hjeq]
      exact (U C₂.1).range_ι ▸ Set.mem_range_self _
    exact hdisj.le_bot ⟨hmem1, hmem2⟩
  have hM_fn : ∀ y : X, M.coeff y * X.atGen s = X.toFn y (s y) := fun y =>
    ((hc.reg y).toFn).symm
  have hP_fn : ∀ (w y : X), Order.height w = 1 →
      (primeLine w).coeff y * X.atGen (primeEquation w) = X.toFn y (primeEquation w y) :=
    fun w y hw => (((prime_curve_cut π dim w hw).reg y).toFn).symm
  have hprod_sec : ∀ (F : Finset S),
      ∃ t : X.Raw, (∏ C ∈ F, primeLine (z C.1 C.2)).Reg t ∧ X.atGen t ≠ 0 ∧
        (∀ y : X, (∏ C ∈ F, primeLine (z C.1 C.2)).coeff y * X.atGen t = X.toFn y (t y)) ∧
        (∀ (y : X) (hy : Order.height y = 1), (∀ C ∈ F, y ≠ z C.1 C.2) → IsUnit (t y)) ∧
        (∀ C ∈ F, Associated (t (z C.1 C.2)) (primeEquation (z C.1 C.2) (z C.1 C.2))) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨1, ?_, ?_, ?_, fun _ _ _ => isUnit_one, fun _ h => (Finset.notMem_empty _ h).elim⟩
      · rw [Finset.prod_empty]
        exact LineBundle.reg_one _
      · have : X.atGen (1 : X.Raw) = 1 := map_one X.atGen
        rw [this]; exact one_ne_zero
      · intro y
        rw [Finset.prod_empty, coeff_one, map_one, Pi.one_apply, map_one, one_mul]
    | @insert D F hDF ih =>
      obtain ⟨tF, htF_reg, htF_ne, htF_fn, htF_unit, htF_assoc⟩ := ih
      have hDprime : Order.height (z D.1 D.2) = 1 := (hw_spec D.1 D.2).1
      have hpc := prime_curve_cut π dim (z D.1 D.2) hDprime
      refine ⟨primeEquation (z D.1 D.2) * tF, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.prod_insert hDF]
        exact hpc.reg.mul htF_reg
      · rw [map_mul]
        have hpne_gen : X.atGen (primeEquation (z D.1 D.2)) ≠ 0 :=
          (gen_unit_of_ne hpc.reg (fun e => prime_equation_ne (rank_two π dim) hDprime (z D.1 D.2)
            (congrFun e (z D.1 D.2)))).ne_zero
        exact mul_ne_zero hpne_gen htF_ne
      · intro y
        rw [Finset.prod_insert hDF, coeff_mul, map_mul, Pi.mul_apply, map_mul, mul_mul_mul_comm,
          hP_fn (z D.1 D.2) y hDprime, htF_fn y]
      · intro y hy hyne
        have hyD : y ≠ z D.1 D.2 := hyne D (Finset.mem_insert_self D F)
        have hyF : ∀ C ∈ F, y ≠ z C.1 C.2 := fun C hC => hyne C (Finset.mem_insert_of_mem hC)
        have huD : IsUnit (primeEquation (z D.1 D.2) y) :=
          (prime_equation_unit (rank_two π dim) hDprime y).mpr
            (fun hmem => hyD (prime_eq_of_mem hDprime hy hmem))
        exact huD.mul (htF_unit y hy hyF)
      · intro C hC
        rcases Finset.mem_insert.mp hC with hCD | hCF
        · subst C
          have hneF : ∀ E ∈ F, z D.1 D.2 ≠ z E.1 E.2 := fun E hE heq => by
            have hDE : D = E := hz_inj (Set.mem_univ D) (Set.mem_univ E) heq
            exact hDF (hDE ▸ hE)
          obtain ⟨uF, huF⟩ := htF_unit (z D.1 D.2) hDprime hneF
          refine ⟨uF⁻¹, ?_⟩
          change (primeEquation (z D.1 D.2) * tF) (z D.1 D.2) * (uF⁻¹ : (X.Os (z D.1 D.2))ˣ).val =
            primeEquation (z D.1 D.2) (z D.1 D.2)
          change primeEquation (z D.1 D.2) (z D.1 D.2) * tF (z D.1 D.2) * (uF⁻¹ : (X.Os (z D.1 D.2))ˣ).val =
            primeEquation (z D.1 D.2) (z D.1 D.2)
          have huF' : tF (z D.1 D.2) = uF.val := huF.symm
          rw [huF', mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        · have hCD : z C.1 C.2 ≠ z D.1 D.2 := fun heq => by
            have hEq : C = D := hz_inj (Set.mem_univ C) (Set.mem_univ D) heq
            exact hDF (hEq ▸ hCF)
          have hCprime : Order.height (z C.1 C.2) = 1 := (hw_spec C.1 C.2).1
          have huD : IsUnit (primeEquation (z D.1 D.2) (z C.1 C.2)) :=
            (prime_equation_unit (rank_two π dim) hDprime (z C.1 C.2)).mpr
              (fun hmem => hCD (prime_eq_of_mem hDprime hCprime hmem))
          obtain ⟨uD, huD⟩ := huD
          obtain ⟨w, hw⟩ := htF_assoc C hCF
          refine ⟨w * uD⁻¹, ?_⟩
          change (primeEquation (z D.1 D.2) (z C.1 C.2) * tF (z C.1 C.2)) * (w * uD⁻¹).val =
            primeEquation (z C.1 C.2) (z C.1 C.2)
          calc (primeEquation (z D.1 D.2) (z C.1 C.2) * tF (z C.1 C.2)) * (w * uD⁻¹).val
              = (tF (z C.1 C.2) * w.val) * (primeEquation (z D.1 D.2) (z C.1 C.2) * (uD⁻¹ : (X.Os (z C.1 C.2))ˣ).val) := by
                rw [Units.val_mul]; ring
            _ = primeEquation (z C.1 C.2) (z C.1 C.2) * (primeEquation (z D.1 D.2) (z C.1 C.2) * ↑uD⁻¹) := by
                rw [hw]
            _ = primeEquation (z C.1 C.2) (z C.1 C.2) := by
                rw [← huD, Units.mul_inv, mul_one]
  obtain ⟨sS, _, hsS_ne, hsS_fn, hsS_unit, hsS_assoc⟩ := hprod_sec Finset.univ
  let P : X.Line := ∏ C : S, primeLine (z C.1 C.2)
  have hiso_M : M.Isomorphic P := by
    have hsne : s ≠ 0 := fun e => by
      have hsz : s (j (Classical.arbitrary Z)) = 0 := congrFun e (j (Classical.arbitrary Z))
      exact (hc.regular (j (Classical.arbitrary Z))).ne_zero hsz
    have hu_gen : X.atGen s ≠ 0 := (gen_unit_of_ne hc.reg hsne).ne_zero
    apply frame_iso π dim (div_ne_zero hsS_ne hu_gen)
    intro y hy
    have hEq : (P / M).coeff y * (X.atGen sS / X.atGen s) =
        X.toFn y (sS y) * (X.toFn y (s y))⁻¹ := by
      rw [coeff_div]
      have hMy : M.coeff y = X.toFn y (s y) / X.atGen s := by
        rw [← hM_fn y, mul_div_cancel_right₀ _ hu_gen]
      have hPy : P.coeff y = X.toFn y (sS y) / X.atGen sS := by
        rw [← hsS_fn y, mul_div_cancel_right₀ _ hsS_ne]
      rw [hMy, hPy]
      have hsy_ne : X.toFn y (s y) ≠ 0 := fun e => by
        have h0 := hM_fn y
        rw [e] at h0
        exact False.elim (mul_ne_zero (M.coeff_ne_zero y) hu_gen h0)
      field_simp [hu_gen, hsS_ne, hsy_ne]
    rw [hEq]
    by_cases hyS : ∃ C : S, y = z C.1 C.2
    · obtain ⟨C, rfl⟩ := hyS
      let zC : X := z C.1 C.2
      obtain ⟨uC, huC⟩ := hsS_assoc C (Finset.mem_univ C)
      obtain ⟨vC, hvC⟩ := (hw_spec C.1 C.2).2.1
      have huC' : sS zC * uC.val = primeEquation zC zC := huC
      have hvC' : s zC * vC.val = primeEquation zC zC := hvC
      have hs_eq : X.toFn zC (sS zC) * X.toFn zC uC.val =
          X.toFn zC (s zC) * X.toFn zC vC.val := by
        rw [← map_mul, ← map_mul, huC', hvC']
      have hsimp : X.toFn zC (sS zC) * (X.toFn zC (s zC))⁻¹ =
          X.toFn zC vC.val * (X.toFn zC uC.val)⁻¹ := by
        have hu_ne : X.toFn zC uC.val ≠ 0 :=
          (map_ne_zero_iff _ (X.toFn_injective zC)).mpr uC.ne_zero
        have hs_ne : X.toFn zC (s zC) ≠ 0 := fun e => by
          have h0 := hM_fn zC
          rw [e] at h0
          exact False.elim (mul_ne_zero (M.coeff_ne_zero zC) hu_gen h0)
        calc X.toFn zC (sS zC) * (X.toFn zC (s zC))⁻¹
            = (X.toFn zC (sS zC) * (X.toFn zC (s zC))⁻¹) * (X.toFn zC uC.val * (X.toFn zC uC.val)⁻¹) := by
              rw [mul_inv_cancel₀ hu_ne, mul_one]
          _ = (X.toFn zC (sS zC) * X.toFn zC uC.val) * (X.toFn zC uC.val)⁻¹ * (X.toFn zC (s zC))⁻¹ := by
              ring
          _ = (X.toFn zC (s zC) * X.toFn zC vC.val) * (X.toFn zC uC.val)⁻¹ * (X.toFn zC (s zC))⁻¹ := by
              rw [hs_eq]
          _ = X.toFn zC vC.val * (X.toFn zC uC.val)⁻¹ * (X.toFn zC (s zC) * (X.toFn zC (s zC))⁻¹) := by
              ring
          _ = X.toFn zC vC.val * (X.toFn zC uC.val)⁻¹ := by
              rw [mul_inv_cancel₀ hs_ne, mul_one]
      rw [hsimp]
      exact (LocalUnit.of_unit vC.isUnit).mul (LocalUnit.of_unit uC.isUnit).inv
    · push Not at hyS
      have hyr : y ∉ Set.range j := by
        intro hmem
        obtain ⟨w, rfl⟩ := hmem
        let C := irreducibleComponent w
        have hCS : C ∈ S := hfin.mem_toFinset.mpr (irreducibleComponent_mem_irreducibleComponents w)
        have hwU : w ∈ (U C : Set Z) := by rw [hU_coe C hCS]; exact mem_irreducibleComponent
        have hmem_cl : j w ∈ closure {z C hCS} := by
          rw [← (hw_spec C hCS).2.2.2.1]
          exact ⟨(⟨w, hwU⟩ : U C), rfl⟩
        exact hyS ⟨C, hCS⟩ (prime_eq_of_mem (hw_spec C hCS).1 hy hmem_cl)
      have hu_s : IsUnit (s y) := (hc.unit_iff y).mpr hyr
      have hu_sS : IsUnit (sS y) := hsS_unit y hy (fun C _ => hyS C)
      exact (LocalUnit.of_unit hu_sS).mul (LocalUnit.of_unit hu_s).inv
  have hint_self : intersection π dim M M = ∑ C : S, weight M (z C.1 C.2) := by
    rw [intersection_iso_left π dim hiso_M M]
    have hprod_inter : ∀ (F : Finset S),
        intersection π dim (∏ C ∈ F, primeLine (z C.1 C.2)) M =
          ∑ C ∈ F, weight M (z C.1 C.2) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        rw [intersection_comm]
        have h1 := intersection_mul π dim M (1 : X.Line) 1
        rw [show (1 : X.Line) * 1 = 1 from mul_one 1] at h1
        omega
      | @insert C F hCF ih =>
        rw [Finset.prod_insert hCF, Finset.sum_insert hCF, intersection_comm,
          intersection_mul,
          intersection_comm π dim M (primeLine (z C.1 C.2)),
          intersection_comm π dim M (∏ d ∈ F, primeLine (z d.1 d.2)),
          intersection_prime π dim (hw_spec C.1 C.2).1 M, ih]
    exact hprod_inter Finset.univ
  have hstep : ∀ C : S, ∀ᶠ n : ℤ in atTop,
      hd ((U C.1).ι ≫ j ≫ π) ((U C.1).ι.lineMap ((j.lineMap M) ^ n)) -
        hd ((U C.1).ι ≫ j ≫ π) ((U C.1).ι.lineMap ((j.lineMap M) ^ (n - 1))) = weight M (z C.1 C.2) := by
    intro C
    let WC : Z.Opens := U C.1
    have hWC_coe : (WC : Set Z) = C.1 := hU_coe C.1 C.2
    have hWc : IsClosed (WC : Set Z) := hS_closed C.1 C.2
    have : IsClosedImmersion WC.ι :=
      ⟨⟨WC.ι.isOpenEmbedding.isEmbedding, WC.range_ι.symm ▸ hWc⟩⟩
    have : IsProjective (WC.ι ≫ j ≫ π) := IsProjective.comp WC.ι (j ≫ π)
    have : Smooth (WC.ι ≫ j ≫ π) := inferInstance
    have : Nonempty WC :=
      ⟨⟨(hS_mem C.1 C.2).1.1.some, by
        change (hS_mem C.1 C.2).1.1.some ∈ (WC : Set Z)
        rw [hWC_coe]; exact (hS_mem C.1 C.2).1.1.some_mem⟩⟩
    have : IrreducibleSpace WC :=
      isIrreducible_iff_irreducibleSpace.mp (by rw [hWC_coe]; exact (hS_mem C.1 C.2).1)
    have : AlgebraicGeometry.IsIntegral WC := (WC.ι ≫ j ≫ π).isIntegral_of_smooth
    have hdimC : topologicalKrullDim WC = 1 := by
      have := Pure.dim (hpZ.pull WC.ι); simpa using this
    have hM_C : (WC.ι.lineMap (j.lineMap M)).IsVeryAmple (WC.ι ≫ j ≫ π) :=
      (hM.pull_immersion j).pull_immersion WC.ι
    have hlineC : (U C.1).ι.lineMap (j.lineMap M) = ((U C.1).ι ≫ j).lineMap M :=
      congrArg (fun m => m M) (Scheme.Hom.comp_lineMap (U C.1).ι j).symm
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp
      (eventually_degree (WC.ι ≫ j ≫ π) hdimC hM_C 1 (WC.ι.lineMap (j.lineMap M)))
    filter_upwards [eventually_ge_atTop (N0 + 1)] with n hn_ge
    have hn := hN0 (n - 1) (by omega)
    rw [mul_one, show WC.ι.lineMap (j.lineMap M) = (WC.ι ≫ j).lineMap M from hlineC,
      (hw_spec C.1 C.2).2.2.1] at hn
    have hpow_shift : (WC.ι ≫ j).lineMap M ^ (n - 1) * (WC.ι ≫ j).lineMap M =
        (WC.ι ≫ j).lineMap M ^ n :=
      (zpow_add_one ((WC.ι ≫ j).lineMap M) (n - 1)).symm.trans
        (congrArg ((WC.ι ≫ j).lineMap M ^ ·) (sub_add_cancel n 1))
    rw [hpow_shift] at hn
    have hmap_n : (U C.1).ι.lineMap (j.lineMap M ^ n) = ((U C.1).ι ≫ j).lineMap M ^ n := by
      rw [map_zpow]
      exact congrArg (· ^ n) (congrArg (fun m => m M) (Scheme.Hom.comp_lineMap (U C.1).ι j).symm)
    have hmap_n1 : (U C.1).ι.lineMap (j.lineMap M ^ (n - 1)) = ((U C.1).ι ≫ j).lineMap M ^ (n - 1) := by
      rw [map_zpow]
      exact congrArg (· ^ (n - 1)) (congrArg (fun m => m M) (Scheme.Hom.comp_lineMap (U C.1).ι j).symm)
    rw [hmap_n, hmap_n1]
    exact hn
  have hlead_curve : Leading 1 (fun n => hd (j ≫ π) ((j.lineMap M) ^ n))
      (intersection π dim M M) := by
    rw [hint_self]
    have hsum_lead : ∀ (F : Finset S),
        Leading 1 (fun n => ∑ C ∈ F,
          hd ((U C.1).ι ≫ j ≫ π) ((U C.1).ι.lineMap ((j.lineMap M) ^ n)))
        (∑ C ∈ F, weight M (z C.1 C.2)) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Leading.zero 1
      | @insert C F hCF ih =>
        simp_rw [Finset.sum_insert hCF]
        have h1 : Leading 1 (fun n =>
            hd ((U C.1).ι ≫ j ≫ π) ((U C.1).ι.lineMap ((j.lineMap M) ^ n)))
            (weight M (z C.1 C.2)) := hstep C
        exact h1.add ih
    refine (hsum_lead Finset.univ).congr ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with n _
    rw [hd_clopen_sum_aux S.card (j ≫ π) hpZ (S.image U) (by rw [Finset.card_image_of_injOn hU_inj])
      (by intro W hW; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hW; exact hS_closed C hC)
      (by intro W₁ hW₁ W₂ hW₂ hne
          obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hW₁
          obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hW₂
          exact hS_disj C₁ hC₁ C₂ hC₂ (fun e => hne (congrArg U e)))
      (fun w => by
        have hCS : irreducibleComponent w ∈ S :=
          hfin.mem_toFinset.mpr (irreducibleComponent_mem_irreducibleComponents w)
        exact ⟨U (irreducibleComponent w), Finset.mem_image_of_mem U hCS,
          by change w ∈ (U (irreducibleComponent w) : Set Z); rw [hU_coe _ hCS]; exact mem_irreducibleComponent⟩)
      (fun W hW => by
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hW
        exact isIrreducible_iff_irreducibleSpace.mp (by
          change IsIrreducible (U C : Set Z)
          rw [hU_coe C hC]
          exact (hS_mem C hC).1)),
      Finset.sum_image (fun C₁ hC₁ C₂ hC₂ h => hU_inj hC₁ hC₂ h),
      ← Finset.sum_coe_sort S (fun C => hd ((U C).ι ≫ j ≫ π) ((U C).ι.lineMap ((j.lineMap M) ^ n)))]
  rw [Leading.succ]
  have hdiff : ∀ᶠ n : ℤ in atTop, hd π (M ^ n) - hd π (M ^ n / M) = hd (j ≫ π) ((j.lineMap M) ^ n) := by
    simpa only [mul_one, map_zpow] using hc.eventually hM (1 : X.Line)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hdiff
  filter_upwards [eventually_ge_atTop (N0 + 1), Leading.succ.mp hlead_curve] with n hn h2
  have h1 := hN0 n (by omega)
  have h0 := hN0 (n - 1) (by omega)
  have hdiv_eq : M ^ n / M = M ^ (n - 1) := by
    rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add]
    exact congrArg (M ^ ·) (by ring)
  have hdiv_eq0 : M ^ (n - 1) / M = M ^ (n - 1 - 1) := by
    rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add]
    exact congrArg (M ^ ·) (by ring)
  rw [hdiv_eq] at h1
  rw [hdiv_eq0] at h0
  rw [show n - 1 - 1 = n - 2 by ring] at h0
  rw [show n - 1 - 1 = n - 2 by ring]
  calc hd π (M ^ n) - hd π (M ^ (n - 1)) - (hd π (M ^ (n - 1)) - hd π (M ^ (n - 2)))
      = hd (j ≫ π) ((j.lineMap M) ^ n) - hd (j ≫ π) ((j.lineMap M) ^ (n - 1)) := by rw [h1, h0]
    _ = intersection π dim M M := h2

/-! ### Curve numerical classes and quadratic growth bounds -/

omit [CharZero K] [IsProjective π] [Smooth π] in
private lemma numClass_eq_degree_smul {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    (ρ : Z ⟶ Sp K) [IsProjective ρ] (hdimZ : topologicalKrullDim Z = 1)
    {A : Z.Line} (ha : A.IsAmple) (V : Z.Line) :
    numClass V = ((degree V : ℝ) / (degree A : ℝ)) • numClass A := by
  have := IsProjective.isProper ρ
  have hdA : 0 < degree A := by
    obtain ⟨n, _, hva⟩ := ha.exists_isVeryAmple ρ
    have hh := degree_pos ρ hdimZ hva
    rw [DML.Numeric.power_degree ρ hdimZ] at hh
    exact pos_of_mul_pos_right hh (Int.natCast_nonneg _)
  have hcoord : ∀ (t : Test Z),
      (degree (t.i.lineMap V) : ℝ) =
        ((degree V : ℝ) / (degree A : ℝ)) * (degree (t.i.lineMap A) : ℝ) := by
    intro t
    have := t.integral
    have := t.closed
    have := IsProjective.of_isClosedImmersion t.i
    have := IsProjective.comp t.i ρ
    by_cases hnc : ∃ x y : t.C, t.i x ≠ t.i y
    · obtain ⟨x, y, hxy⟩ := hnc
      have : Nontrivial t.C := ⟨⟨x, y, fun e => hxy (congrArg t.i e)⟩⟩
      have : Nontrivial Z := nontrivial_of_dim (by rw [hdimZ]; decide)
      have : IsDominant t.i := by
        refine ⟨?_⟩
        rw [DenseRange, ← t.i.isClosedMap.isClosed_range.closure_eq]
        have hrange_cl : Set.range t.i = closure {t.i (genericPoint t.C)} := by
          apply Subset.antisymm
          · rintro _ ⟨w, rfl⟩
            exact specializes_iff_mem_closure.mp
              ((genericPoint_specializes w).map t.i.continuous)
          · have hcl : IsClosed (Set.range t.i) := t.i.isClosedMap.isClosed_range
            exact closure_minimal
              (Set.singleton_subset_iff.mpr (Set.mem_range_self (genericPoint t.C))) hcl
        rw [hrange_cl]
        have hgen_ht : Order.height (genericPoint Z) = 1 := by
          have h := Scheme.dim_eq_height (x := genericPoint Z) (fun a => genericPoint_specializes a)
          rw [hdimZ] at h
          exact WithBot.coe_eq_coe.mp h.symm
        have hgen_ne : t.i (genericPoint t.C) = genericPoint Z := by
          by_contra hne
          have hlt : t.i (genericPoint t.C) < genericPoint Z :=
            lt_iff_le_not_ge.mpr ⟨genericPoint_specializes _, fun he =>
              hne ((genericPoint_specializes (t.i (genericPoint t.C))).antisymm he).eq.symm⟩
          have hcl_pt : IsClosed {t.i (genericPoint t.C)} := by
            have hp := Order.height_strictMono hlt (ρ.height_lt_top (t.i (genericPoint t.C)))
            rw [hgen_ht] at hp
            have hht0 : Order.height (t.i (genericPoint t.C)) = 0 := by
              have hne_top : Order.height (t.i (genericPoint t.C)) ≠ ⊤ := (ρ.height_lt_top _).ne
              cases h : Order.height (t.i (genericPoint t.C)) with
              | top => exact (hne_top h).elim
              | coe n =>
                rw [h] at hp
                have hn0 : n = 0 := by simpa using hp
                rw [hn0]; rfl
            apply isClosed_of_closure_subset
            intro w hw
            have hwt : w ≤ t.i (genericPoint t.C) := specializes_iff_mem_closure.mpr hw
            have htw := (Order.height_eq_zero.mp hht0) hwt
            exact Set.mem_singleton_iff.mpr
              ((show t.i (genericPoint t.C) ⤳ w from hwt).antisymm (show w ⤳ t.i (genericPoint t.C) from htw)).eq.symm
          rw [hcl_pt.closure_eq] at hrange_cl
          have hx : t.i x ∈ ({t.i (genericPoint t.C)} : Set Z) := hrange_cl ▸ Set.mem_range_self x
          have hy : t.i y ∈ ({t.i (genericPoint t.C)} : Set Z) := hrange_cl ▸ Set.mem_range_self y
          exact hxy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)
        rw [dense_iff_closure_eq]
        simp [hgen_ne]
      have : IsFinite t.i := dominant_map_from_curve_finite (t.i ≫ ρ) t.dim ρ t.i rfl
      obtain ⟨_, hprop⟩ := DML.Numeric.curve_pull_proportional ρ hdimZ (t.i ≫ ρ) t.dim t.i A ha
      have hpropV := hprop V
      have hpropR : (degree (t.i.lineMap V) : ℝ) * (degree A : ℝ) =
          (degree (t.i.lineMap A) : ℝ) * (degree V : ℝ) := by exact_mod_cast hpropV
      rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hdA.ne')]
      linarith
    · push Not at hnc
      have hV := degree_constant_pull ρ (t.i ≫ ρ) t.dim t.i hnc V
      have hA := degree_constant_pull ρ (t.i ≫ ρ) t.dim t.i hnc A
      rw [hV, hA]
      simp
  ext t
  exact hcoord t

/-- Direct linear upper bound for `hd` on a smooth integral projective curve:
if `numClass L = n • numClass A` for a very ample line bundle `A`, then
`hd ρ L ≤ degree A * (n + 1).toNat`. -/
private lemma hd_curve_le_of_numClass_eq {Z : Scheme.{0}} [Nonempty Z]
    [AlgebraicGeometry.IsIntegral Z] {K : Type} [Field K] [IsAlgClosed K]
    (ρ : Z ⟶ Sp K) [IsProjective ρ] [Smooth ρ]
    (hdimZ : topologicalKrullDim Z = 1) {A : Z.Line} (hA_va : A.IsVeryAmple ρ) :
    ∀ (L : Z.Line) (n : ℤ), numClass L = n • numClass A →
      hd ρ L ≤ degree A * (n + 1).toNat := by
  have := IsProjective.isProper ρ
  have : Nontrivial Z := nontrivial_of_dim (by rw [hdimZ]; decide)
  have hd_pos : 0 < degree A := degree_pos ρ hdimZ hA_va
  have hp1 : Pure ρ 1 := fun x => by
    have e := ρ.rdim_eq_dim x
    rw [hdimZ] at e
    exact_mod_cast e
  obtain ⟨P, hneP, i, hcli, _, hsmi, hpP, sA, hcA⟩ := hyperplane (k := K) hA_va hp1
  have := hcli
  have := hsmi
  have := IsProjective.of_isClosedImmersion i
  have := IsProjective.comp i ρ
  have hdimP : topologicalKrullDim P ≤ 0 := by
    have := hpP.dim; simp at this; exact this.le
  obtain ⟨_, _⟩ := discrete_of_dim (i ≫ ρ) hdimP
  have hP_const : ∀ M : P.Line, hd (i ≫ ρ) M = hd (i ≫ ρ) 1 := fun M => by
    rw [hd_discrete (k := K) (i ≫ ρ) M, hd_discrete (k := K) (i ≫ ρ) 1]
  have hP_deg : hd (i ≫ ρ) 1 = degree A := by
    obtain ⟨t, ht, ht_ac⟩ :=
      ((eventually_degree ρ hdimZ hA_va (1 : Z.Line) A).and (vanishing_high ρ hA_va (1 : Z.Line))).exists
    rw [mul_one] at ht
    have hdiv : A ^ t * A / A = A ^ t := by rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel, mul_one]
    have ht_ac' : (A ^ t * A / A).toMod.Acyclic := by
      rw [hdiv]
      simpa only [mul_one] using ht_ac
    have hrest := (hcA.restriction ρ (A ^ t * A)).2.2 ht_ac'
    rw [map_mul, map_zpow, hP_const, hdiv] at hrest
    linarith only [ht, hrest]
  have hneg_case : ∀ (L : Z.Line) (n : ℤ), numClass L = n • numClass A → n ≤ -1 →
      hd ρ L ≤ degree A * (n + 1).toNat := by
    intro L n hn hle
    have hdegL : degree L = n * degree A := degree_eq_mul hdimZ hn
    have hhd0 : hd ρ L = 0 := by
      by_contra hne
      have hpos : 0 < hd ρ L := lt_of_le_of_ne (hd_nonneg ρ L) (Ne.symm hne)
      obtain ⟨s, hs, x, hx⟩ := (eff_iff_hd ρ).mpr hpos
      have hsne : s ≠ 0 := fun e => hx.ne_zero (congrFun e x)
      have h0 : 0 ≤ degree L := by
        rw [degree_eq_zeros ρ hdimZ hs hsne]
        exact Int.natCast_nonneg _
      have hneg : n * degree A < 0 := mul_neg_of_neg_of_pos (by omega) hd_pos
      omega
    have hnat0 : (n + 1).toNat = 0 := by omega
    rw [hhd0, hnat0, Nat.cast_zero, mul_zero]
  intro L n hn
  by_cases hlt : n ≤ -1
  · exact hneg_case L n hn hlt
  · push Not at hlt
    have hnat : ∀ (k : ℕ) (M : Z.Line), numClass M = ((k : ℤ) - 1) • numClass A →
        hd ρ M ≤ degree A * (k : ℤ) := by
      intro k
      induction k with
      | zero =>
        intro M hM
        have h := hneg_case M (-1) (by simpa using hM) le_rfl
        simpa using h
      | succ k ih =>
        intro M hM
        have hn_div : numClass (M / A) = ((k : ℤ) - 1) • numClass A := by
          rw [numClass_div (π := ρ), hM]
          ext T
          simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply]
          push_cast
          ring
        have h1 := ih (M / A) hn_div
        have hrest := (hcA.restriction ρ M).2.1
        rw [hP_const (i.lineMap M), hP_deg] at hrest
        rw [Nat.cast_succ, mul_add, mul_one]
        omega
    have hk : n = (((n + 1).toNat : ℕ) : ℤ) - 1 := by omega
    rw [hk] at hn
    exact hnat (n + 1).toNat L hn

private lemma leading_two_scale {f : ℤ → ℤ} {c d : ℤ}
    (hf : Leading 2 f c) (hd : 0 < d) :
    Leading 2 (fun k => f (d * k)) (d ^ 2 * c) := by
  have h1 : ∀ᶠ n : ℤ in atTop, (f n - f (n - 1)) - (f (n - 1) - f (n - 2)) = c := by
    have h0 := Leading.succ.mp (Leading.succ.mp hf)
    rw [Leading] at h0
    simpa only [show ∀ n : ℤ, n - 1 - 1 = n - 2 from fun n => by omega] using h0
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  let g : ℤ → ℤ := fun n => f n - f (n - 1)
  have hg_step : ∀ n : ℤ, N + 1 ≤ n → g n - g (n - 1) = c := fun n hn => by
    have a := hN n (by omega)
    have b := hN (n - 1) (by omega)
    dsimp [g]
    rw [show n - 1 - 1 = n - 2 by omega]
    omega
  have hg_lin : ∀ m : ℤ, N + 1 ≤ m → ∀ n : ℤ, m ≤ n →
      g n = g m + c * (n - m) := by
    intro m hm n hn
    induction n, hn using Int.leInduction with
    | base => simp
    | succ n hn ih =>
      have hst := hg_step (n + 1) (by omega)
      rw [add_sub_cancel_right] at hst
      linarith
  have htele : ∀ k : ℤ, f (d * k) - f (d * (k - 1)) =
      ∑ i ∈ Finset.range d.toNat, g (d * (k - 1) + (i + 1 : ℕ)) := by
    intro k
    have hsum : ∀ m : ℕ,
        f (d * (k - 1) + (m : ℕ)) - f (d * (k - 1)) =
          ∑ i ∈ Finset.range m, g (d * (k - 1) + (i + 1 : ℕ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        push_cast
        dsimp [g]
        ring
    have hm := hsum d.toNat
    have hd_eq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
    rw [hd_eq, show d * (k - 1) + d = d * k by ring] at hm
    exact hm
  have hd_step : ∀ᶠ k : ℤ in atTop,
      (f (d * k) - f (d * (k - 1))) - (f (d * (k - 1)) - f (d * (k - 2))) = d ^ 2 * c := by
    filter_upwards [eventually_ge_atTop (max 2 ((N + 2 + d) / d + 2))] with k hk
    have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
    have hkN : N + 1 ≤ d * (k - 2) := by
      have h1 : (N + 2 + d) / d + 2 ≤ k := le_trans (le_max_right _ _) hk
      have h2 : N + 2 + d < d * ((N + 2 + d) / d + 1) := by
        have := Int.ediv_mul_add_emod (N + 2 + d) d
        have hmod := Int.emod_lt_of_pos (N + 2 + d) hd
        nlinarith
      nlinarith
    have htele2 : f (d * (k - 1)) - f (d * (k - 2)) =
        ∑ i ∈ Finset.range d.toNat, g (d * (k - 2) + (i + 1 : ℕ)) := by
      have := htele (k - 1)
      rwa [show (k - 1) - 1 = k - 2 by omega] at this
    rw [htele k, htele2, ← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.range d.toNat,
        g (d * (k - 1) + (i + 1 : ℕ)) - g (d * (k - 2) + (i + 1 : ℕ)) = d * c := by
      intro i hi
      have hi_le : (i : ℤ) + 1 ≤ d := by
        have := Finset.mem_range.mp hi
        omega
      have h1 := hg_lin (d * (k - 2) + ((i : ℤ) + 1)) (by nlinarith)
        (d * (k - 1) + ((i : ℤ) + 1)) (by nlinarith)
      have hdiff : (d * (k - 1) + ((i : ℤ) + 1)) - (d * (k - 2) + ((i : ℤ) + 1)) = d := by ring
      rw [hdiff] at h1
      change g (d * (k - 1) + ((i : ℤ) + 1)) - g (d * (k - 2) + ((i : ℤ) + 1)) = d * c
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Int.toNat_of_nonneg hd.le]
    ring
  refine Leading.succ.mpr (Leading.succ.mpr ?_)
  rw [Leading]
  simpa only [show ∀ k : ℤ, k - 1 - 1 = k - 2 from fun k => by omega] using hd_step

private lemma leading_two_lower {f : ℤ → ℤ} {c : ℤ} (hf : Leading 2 f c) (_hc : 0 < c) :
    ∃ A B : ℤ, ∀ᶠ k : ℤ in atTop, c * k ^ 2 + A * k + B ≤ 2 * f k := by
  let g : ℤ → ℤ := fun n => f n - f (n - 1)
  have hg_ev : ∀ᶠ n : ℤ in atTop, g n - g (n - 1) = c := Leading.succ.mp (Leading.succ.mp hf)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg_ev
  let M := N + 1
  have hg_lin : ∀ n : ℤ, M ≤ n → g n = g M + c * (n - M) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => simp
    | succ n hn ih =>
      have hst := hN (n + 1) (by omega)
      dsimp [g] at hst ih ⊢
      rw [add_sub_cancel_right] at hst
      have h1 : f (n + 1) - f (n + 1 - 1) = g M + c * (n + 1 - M) := by
        rw [add_sub_cancel_right]
        linarith
      exact h1
  refine ⟨c * (1 - 2 * M) + 2 * g M, 2 * f M + c * M ^ 2 - c * M - 2 * g M * M, ?_⟩
  filter_upwards [eventually_ge_atTop M] with k hk
  suffices ∀ n : ℤ, M ≤ n →
      c * n ^ 2 + (c * (1 - 2 * M) + 2 * g M) * n + (2 * f M + c * M ^ 2 - c * M - 2 * g M * M) ≤
        2 * f n from this k hk
  intro n hn
  induction n, hn using Int.leInduction with
  | base =>
    have heq : c * M ^ 2 + (c * (1 - 2 * M) + 2 * g M) * M +
        (2 * f M + c * M ^ 2 - c * M - 2 * g M * M) = 2 * f M := by ring
    exact heq.le
  | succ n hn ih =>
    have hst := hN (n + 1) (by omega)
    dsimp [g] at hst
    rw [add_sub_cancel_right] at hst
    have hgn : f n - f (n - 1) = g M + c * (n - M) := hg_lin n hn
    have h2 : 2 * f (n + 1) = 2 * f n + 2 * (g M + c * (n - M)) + 2 * c := by linarith
    nlinarith

omit [CharZero K] in
private lemma very_ample_intersection_pos_right {A B : X.Line}
    (hA : A.IsVeryAmple π) (hB : B.IsVeryAmple π) :
    0 < intersection π dim A B := by
  classical
  have : Nontrivial X := nontrivial_of_dim (by rw [dim]; decide)
  obtain ⟨s, hs, z, hz⟩ := hB.globallyGenerated.eff
  have hne : s ≠ 0 := fun e => hz.ne_zero (congrFun e z)
  obtain ⟨x, hx⟩ := exists_zero hB hs
  have := π.isRegularLocalRing x
  have := normal_of_smooth π x
  obtain ⟨y, _, _, hnu⟩ := divisor_through hs (gen_unit_of_ne hs hne).ne_zero x hx
  have hy' := height_dvr π dim y
  obtain ⟨P, hP⟩ := effective_prime_presentation π dim hs hne
  have hm := (hP y hy').1.mpr hnu
  have hpos := (hP y hy').2 hm
  have hA_amp := ample_of_very hA
  have hall : ∀ y ∈ P.F, 0 ≤ P.a y * weight A y :=
    fun y hy' => mul_nonneg ((hP y (P.prime y hy')).2 hy').le (weight_pos y π (P.prime y hy') hA_amp).le
  have hle := Finset.single_le_sum (f := fun y => P.a y * weight A y) hall hm
  rw [intersection_comm, intersection_eq_of_presentation π dim P A]
  exact (mul_pos hpos (weight_pos y π hy' hA_amp)).trans_le hle

private lemma hodge_ineq_veryAmple {L M : X.Line}
    (hL : L.IsVeryAmple π) (hM : M.IsVeryAmple π) :
    (intersection π dim L L : ℝ) * (intersection π dim M M : ℝ) ≤
      (intersection π dim L M : ℝ) ^ 2 := by
  classical
  have := IsProjective.isProper π
  have hLL_pos : 0 < intersection π dim L L := very_ample_intersection_pos π dim hL
  have hMM_pos : 0 < intersection π dim M M := very_ample_intersection_pos π dim hM
  have hLM_pos : 0 < intersection π dim L M := very_ample_intersection_pos_right π dim hL hM
  by_contra hlt
  push Not at hlt
  have hlt_int : (intersection π dim L M) ^ 2 < (intersection π dim L L) * (intersection π dim M M) := by
    exact_mod_cast hlt
  have hp : Pure π 2 := fun x => by
    have e := π.rdim_eq_dim x
    rw [dim] at e
    exact_mod_cast e
  obtain ⟨t, Z, hneZ, hintZ, j, hclZ, hsmZ, hpZ, sB, ht1, _hB_va, hcB⟩ :=
    exists_integral_hyperplane π dim hL hM hp
  have := hneZ
  have := hintZ
  have := hclZ
  have := hsmZ
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j π
  let B := L ^ (t : ℤ) * M
  have hdimZ : topologicalKrullDim Z = 1 := by
    have := hpZ.dim; simpa using this
  obtain ⟨_, _, hB_deg⟩ := cut_prime_iso π dim j hdimZ hcB
  let d : ℤ := intersection π dim B M
  let v : ℤ := intersection π dim B B
  have hd_eq : d = (t : ℤ) * intersection π dim L M + intersection π dim M M := by
    dsimp [d, B]
    rw [intersection_comm π dim (L ^ (t : ℤ) * M) M, intersection_mul, intersection_zpow,
      intersection_comm π dim M L]
  have hv_eq : v = (t : ℤ) ^ 2 * intersection π dim L L +
      2 * (t : ℤ) * intersection π dim L M + intersection π dim M M := by
    dsimp [v, B]
    rw [intersection_mul, intersection_zpow,
      intersection_comm π dim (L ^ (t : ℤ) * M) L, intersection_mul, intersection_zpow,
      intersection_comm π dim (L ^ (t : ℤ) * M) M, intersection_mul, intersection_zpow,
      intersection_comm π dim M L]
    ring
  have hd_pos : 0 < d := by rw [hd_eq]; nlinarith
  have hv_pos : 0 < v := by rw [hv_eq]; nlinarith
  have hkey : 0 < v * intersection π dim M M - d ^ 2 := by
    rw [hv_eq, hd_eq]
    nlinarith [sq_nonneg (t : ℤ),
      mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < t))) (sub_pos.mpr hlt_int)]
  have hlead_M : Leading 2 (fun n => hd π (M ^ n)) (intersection π dim M M) :=
    leading_two_self π dim hM hp
  have hlead_Md : Leading 2 (fun k => hd π (M ^ (d * k))) (d ^ 2 * intersection π dim M M) :=
    leading_two_scale hlead_M hd_pos
  obtain ⟨AL, BL, hAL⟩ := leading_two_lower hlead_Md (mul_pos (sq_pos_of_pos hd_pos) hMM_pos)
  let A := j.lineMap M
  let V := j.lineMap B
  have hA_va : A.IsVeryAmple (j ≫ π) := hM.pull_immersion j
  have hdegA : degree A = d := hB_deg M
  have hdegV : degree V = v := hB_deg B
  have hbound_curve : ∀ (L : Z.Line) (n : ℤ), numClass L = n • numClass A →
      hd (j ≫ π) L ≤ d * (n + 1).toNat := fun L n hn => by
    have := hd_curve_le_of_numClass_eq (j ≫ π) hdimZ hA_va L n hn
    rwa [hdegA] at this
  have hampA : A.IsAmple := ample_of_very hA_va
  have hAV_num : (d : ℝ) • numClass V = (v : ℝ) • numClass A := by
    have hd_neR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    rw [numClass_eq_degree_smul (j ≫ π) hdimZ hampA V, hdegV, hdegA, smul_smul,
      mul_div_cancel₀ _ hd_neR]
  choose cs hcs using fun s : ℕ => exists_eff_mul_zpow (j ≫ π) hampA V (-(s : ℤ))
  let c : ℕ := (Finset.Icc 1 d.toNat).sup cs
  have hc_eff : ∀ s : ℕ, 1 ≤ s → s ≤ d.toNat →
      Eff (A ^ (((c * d.toNat : ℕ) : ℤ) * d) * V ^ (-(s : ℤ))) := by
    intro s hs1 hs2
    have hle : cs s ≤ (c * d.toNat : ℕ) * d.toNat :=
      (Finset.le_sup (f := cs) (Finset.mem_Icc.mpr ⟨hs1, hs2⟩)).trans
        ((Nat.le_mul_of_pos_right c (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega)))
    have hmul : A ^ (((c * d.toNat : ℕ) : ℤ) * d) * V ^ (-(s : ℤ)) =
        (A ^ ((cs s : ℕ) : ℤ) * V ^ (-(s : ℤ))) *
          A ^ (((c * d.toNat : ℕ) * d.toNat - cs s : ℕ) : ℤ) := by
      have hcast : (((c * d.toNat : ℕ) * d.toNat - cs s : ℕ) : ℤ) + (cs s : ℤ) =
          ((c * d.toNat : ℕ) : ℤ) * d := by
        rw [Nat.cast_sub hle, Nat.cast_mul, Int.toNat_of_nonneg hd_pos.le]
        ring
      rw [mul_comm _ (A ^ (((c * d.toNat : ℕ) * d.toNat - cs s : ℕ) : ℤ)), ← mul_assoc,
        ← zpow_add, hcast]
    rw [hmul]
    exact (hcs s).mul (eff_pow (hA_va.globallyGenerated.eff) _)
  have hstep_Z : ∀ k : ℤ, 0 ≤ k → ∀ q : ℤ, 0 ≤ q →
      hd (j ≫ π) (A ^ (d * k) * V ^ (-q)) ≤
        d * ((k + (c * d.toNat : ℕ)) * d + 1 - (q / d) * v).toNat := by
    intro k hk q hq
    let r := q % d
    let m := q / d
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg q (ne_of_gt hd_pos)
    have hr_lt : r < d := Int.emod_lt_of_pos q hd_pos
    have hq_eq : q = d * m + r := by
      have := Int.ediv_mul_add_emod q d
      dsimp [m, r]; linarith
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hclass_pow : ∀ (n l : ℤ),
        numClass ((A ^ n * V ^ (-l)) ^ d) = (n * d - l * v) • numClass A := by
      intro n l
      rw [numClass_zpow (π := j ≫ π), numClass_mul (π := j ≫ π),
        numClass_zpow (π := j ≫ π), numClass_zpow (π := j ≫ π)]
      ext T
      have hV : (numClass V).val T = ((v : ℝ) / (d : ℝ)) * (numClass A).val T := by
        have hT : (d : ℝ) * (numClass V).val T = (v : ℝ) * (numClass A).val T := by
          simpa only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul] using
            congrArg (fun x : NOne Z => x.val T) hAV_num
        rw [div_mul_eq_mul_div, eq_div_iff hd_ne, mul_comm]; exact hT
      change ((d : ℤ) • ((n : ℤ) • (numClass A).val + (-l : ℤ) • (numClass V).val)) T =
        ((n * d - l * v : ℤ) • (numClass A).val) T
      simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, zsmul_eq_mul]
      rw [hV]
      push_cast
      have hinv : (d : ℝ) * ((v : ℝ) / (d : ℝ)) = (v : ℝ) := mul_div_cancel₀ _ hd_ne
      calc (d : ℝ) * ((n : ℝ) * (numClass A).val T + -(l : ℝ) * (((v : ℝ) / (d : ℝ)) * (numClass A).val T))
          = ((n : ℝ) * (d : ℝ) - (l : ℝ) * ((d : ℝ) * ((v : ℝ) / (d : ℝ)))) * (numClass A).val T := by ring
        _ = ((n : ℝ) * (d : ℝ) - (l : ℝ) * (v : ℝ)) * (numClass A).val T := by rw [hinv]
    have hd_nat : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd_pos.le
    by_cases hr0 : r = 0
    · have hqd : q = d * m := by omega
      have hpow : A ^ (d * k) * V ^ (-q) = (A ^ k * V ^ (-m)) ^ d := by
        rw [mul_zpow, ← zpow_mul, ← zpow_mul, neg_mul, hqd, show -(d * m) = -m * d by ring]
        congr 2 <;> ring
      have hrew : A ^ (d * k) * V ^ (-q) = (A ^ k * V ^ (-m)) ^ (d.toNat : ℤ) := by
        rw [hd_nat, hpow]
      have hcp : numClass ((A ^ k * V ^ (-m)) ^ (d.toNat : ℤ)) = (k * d - m * v) • numClass A := by
        rw [hd_nat]; exact hclass_pow k m
      have hbound := hbound_curve (A ^ (d * k) * V ^ (-q)) (k * d - m * v)
        (by rw [hrew, hcp])
      have hle_nat : ((k * d - m * v) + 1).toNat ≤ ((k + (c * d.toNat : ℕ)) * d + 1 - m * v).toNat := by
        have hle_int : (k * d - m * v) + 1 ≤ (k + (c * d.toNat : ℕ)) * d + 1 - m * v := by
          have : 0 ≤ (c * d.toNat : ℕ) * d := by positivity
          linarith
        omega
      calc hd (j ≫ π) (A ^ (d * k) * V ^ (-q))
          ≤ d * ((k * d - m * v) + 1).toNat := hbound
        _ ≤ d * ((k + (c * d.toNat : ℕ)) * d + 1 - m * v).toNat :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hle_nat) hd_pos.le
    · have hr1 : 1 ≤ r.toNat := by omega
      have hrd : r.toNat ≤ d.toNat := by omega
      let s := d.toNat - r.toNat
      have hs1 : 1 ≤ s := by omega
      have hs_le : s ≤ d.toNat := by omega
      have hs_int : (s : ℤ) = d - r := by omega
      have hmul_eq : (A ^ (d * k) * V ^ (-q)) * (A ^ (((c * d.toNat : ℕ) : ℤ) * d) * V ^ (-(s : ℤ))) =
          (A ^ (k + (c * d.toNat : ℕ)) * V ^ (-(m + 1))) ^ d := by
        calc (A ^ (d * k) * V ^ (-q)) * (A ^ (((c * d.toNat : ℕ) : ℤ) * d) * V ^ (-(s : ℤ)))
            = (A ^ (d * k) * A ^ (((c * d.toNat : ℕ) : ℤ) * d)) * (V ^ (-q) * V ^ (-(s : ℤ))) := by
              rw [mul_mul_mul_comm]
          _ = (A ^ (k + (c * d.toNat : ℕ))) ^ d * (V ^ (-(m + 1))) ^ d := by
              rw [← zpow_add, ← zpow_mul, ← zpow_add, ← zpow_mul, hs_int, hq_eq]
              congr 2 <;> ring
          _ = (A ^ (k + (c * d.toNat : ℕ)) * V ^ (-(m + 1))) ^ d := (mul_zpow _ _ _).symm
      have hstep1 : hd (j ≫ π) (A ^ (d * k) * V ^ (-q)) ≤
          hd (j ≫ π) ((A ^ (k + (c * d.toNat : ℕ)) * V ^ (-(m + 1))) ^ d) := by
        rw [← hmul_eq]
        exact hd_le_mul (j ≫ π) (hc_eff s hs1 hs_le) _
      have hbound := hbound_curve ((A ^ (k + (c * d.toNat : ℕ)) * V ^ (-(m + 1))) ^ d)
        ((k + (c * d.toNat : ℕ)) * d - (m + 1) * v) (hclass_pow (k + (c * d.toNat : ℕ)) (m + 1))
      have hle_nat : (((k + (c * d.toNat : ℕ)) * d - (m + 1) * v) + 1).toNat ≤
          ((k + (c * d.toNat : ℕ)) * d + 1 - m * v).toNat := by
        have hle_int : ((k + (c * d.toNat : ℕ)) * d - (m + 1) * v) + 1 ≤
            (k + (c * d.toNat : ℕ)) * d + 1 - m * v := by linarith
        omega
      calc hd (j ≫ π) (A ^ (d * k) * V ^ (-q))
          ≤ d * (((k + (c * d.toNat : ℕ)) * d - (m + 1) * v) + 1).toNat := hstep1.trans hbound
        _ ≤ d * ((k + (c * d.toNat : ℕ)) * d + 1 - m * v).toNat :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hle_nat) hd_pos.le
  have htele_loss : ∀ k : ℕ,
      hd π (M ^ (d * (k : ℤ))) - hd π (M ^ (d * (k : ℤ)) / B ^ ((d.toNat * k : ℕ) : ℤ)) ≤
        d * (d * ∑ m ∈ Finset.range ((((k : ℤ) + (c * d.toNat : ℕ)) * d / v).toNat + 1),
          (((k : ℤ) + (c * d.toNat : ℕ)) * d + 1 - (m : ℤ) * v)) := by
    intro k
    have htele : ∀ n : ℕ,
        hd π (M ^ (d * (k : ℤ))) - hd π (M ^ (d * (k : ℤ)) / B ^ (n : ℤ)) =
          ∑ q ∈ Finset.range n,
            (hd π (M ^ (d * (k : ℤ)) / B ^ (q : ℤ)) -
              hd π (M ^ (d * (k : ℤ)) / B ^ ((q + 1 : ℕ) : ℤ))) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        push_cast
        ring
    rw [htele (d.toNat * k)]
    let Ak : ℤ := ((k : ℤ) + (c * d.toNat : ℕ)) * d
    let Mk : ℕ := (Ak / v).toNat
    have hstep_k : ∀ q ∈ Finset.range (d.toNat * k),
        hd π (M ^ (d * (k : ℤ)) / B ^ (q : ℤ)) -
          hd π (M ^ (d * (k : ℤ)) / B ^ ((q + 1 : ℕ) : ℤ)) ≤
        d * (Ak + 1 - ((q : ℤ) / d) * v).toNat := by
      intro q _
      have hdiv_eq : M ^ (d * (k : ℤ)) / B ^ ((q + 1 : ℕ) : ℤ) =
          (M ^ (d * (k : ℤ)) / B ^ (q : ℤ)) / B := by
        rw [Nat.cast_succ, zpow_add, zpow_one, div_div]
      rw [hdiv_eq]
      have hrest := (hcB.restriction π (M ^ (d * (k : ℤ)) / B ^ (q : ℤ))).2.1
      have hmap : j.lineMap (M ^ (d * (k : ℤ)) / B ^ (q : ℤ)) = A ^ (d * (k : ℤ)) * V ^ (-(q : ℤ)) := by
        rw [map_div, map_zpow, map_zpow, div_eq_mul_inv, ← zpow_neg]
      rw [hmap] at hrest
      exact hrest.trans (hstep_Z (k : ℤ) (Int.natCast_nonneg k) (q : ℤ) (Int.natCast_nonneg q))
    have hMk_gt : Ak < ((Mk : ℤ) + 1) * v := by
      have h1 : Ak < (Ak / v + 1) * v := by
        have hdiv := Int.ediv_mul_add_emod Ak v
        have hmod := Int.emod_lt_of_pos Ak hv_pos
        have hmul : (Ak / v + 1) * v = Ak / v * v + v := by ring
        linarith only [hdiv, hmod, hmul]
      have h2 : Ak / v ≤ (Mk : ℤ) := by
        by_cases h0 : 0 ≤ Ak / v
        · have hMk : (Mk : ℤ) = Ak / v := Int.toNat_of_nonneg h0
          linarith
        · have hMk : Mk = 0 := by dsimp [Mk]; omega
          rw [hMk, Nat.cast_zero]; omega
      have h3 : (Ak / v + 1) * v ≤ ((Mk : ℤ) + 1) * v :=
        mul_le_mul_of_nonneg_right (by linarith only [h2]) hv_pos.le
      linarith only [h1, h3]
    have hsum1 : ∑ q ∈ Finset.range (d.toNat * k), (Ak + 1 - ((q : ℤ) / d) * v).toNat ≤
        d.toNat * ∑ m ∈ Finset.range (Mk + 1), (Ak + 1 - (m : ℤ) * v).toNat := by
      let P : ℕ → Prop := fun q : ℕ => (q : ℤ) / d ≤ (Mk : ℤ)
      have hsub_zero : ∑ q ∈ Finset.range (d.toNat * k), (Ak + 1 - ((q : ℤ) / d) * v).toNat ≤
          ∑ q ∈ (Finset.range (d.toNat * k)).filter P, (Ak + 1 - ((q : ℤ) / d) * v).toNat := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d.toNat * k)) P]
        have hzero : ∑ q ∈ (Finset.range (d.toNat * k)).filter (fun q : ℕ => ¬ P q),
            (Ak + 1 - ((q : ℤ) / d) * v).toNat = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          have hgt : (Mk : ℤ) + 1 ≤ (q : ℤ) / d := by
            have := (Finset.mem_filter.mp hq).2; omega
          have hmul0 : ((Mk : ℤ) + 1) * v ≤ ((q : ℤ) / d) * v :=
            mul_le_mul_of_nonneg_right hgt hv_pos.le
          have hsub : Ak + 1 - ((q : ℤ) / d) * v ≤ 0 := by linarith only [hMk_gt, hmul0]
          exact Int.toNat_of_nonpos hsub
        rw [hzero, add_zero]
      have hfil_sub : (Finset.range (d.toNat * k)).filter P ⊆
          Finset.range (d.toNat * (Mk + 1)) := by
        intro q hq
        have hqP : (q : ℤ) / d ≤ (Mk : ℤ) := (Finset.mem_filter.mp hq).2
        rw [Finset.mem_range]
        have hq_lt : (q : ℤ) < d * ((Mk : ℤ) + 1) := by
          have hdiv := Int.ediv_mul_add_emod (q : ℤ) d
          have hmod := Int.emod_lt_of_pos (q : ℤ) hd_pos
          have h2 : d * ((q : ℤ) / d + 1) ≤ d * ((Mk : ℤ) + 1) :=
            mul_le_mul_of_nonneg_left (Int.add_le_add_right hqP 1) hd_pos.le
          have h3 : d * ((q : ℤ) / d + 1) = d * ((q : ℤ) / d) + d := by ring
          linarith only [hdiv, hmod, h2, h3]
        have hcast : ((d.toNat * (Mk + 1) : ℕ) : ℤ) = d * ((Mk : ℤ) + 1) := by
          push_cast [Int.toNat_of_nonneg hd_pos.le]; ring
        exact_mod_cast hq_lt.trans_eq hcast.symm
      have hblock : ∀ n : ℕ,
          ∑ q ∈ Finset.range (d.toNat * n),
            (Ak + 1 - ((q : ℤ) / d) * v).toNat ≤
          d.toNat * ∑ m ∈ Finset.range n, (Ak + 1 - (m : ℤ) * v).toNat := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
          have hterm : ∀ q ∈ Finset.range d.toNat,
              (Ak + 1 - (((d.toNat * n + q : ℕ) : ℤ) / d) * v).toNat ≤
              (Ak + 1 - (n : ℤ) * v).toNat := by
            intro q hq
            have hq_lt : (q : ℤ) < d := by
              have := Finset.mem_range.mp hq; omega
            have hdiv_ge : (n : ℤ) ≤ ((d.toNat * n + q : ℕ) : ℤ) / d := by
              have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd_pos.le
              have hle : d * (n : ℤ) ≤ (d.toNat * n + q : ℕ) := by
                push_cast; rw [hdn]; linarith
              have h1 : (n : ℤ) ≤ (d * (n : ℤ)) / d := by
                rw [mul_comm]
                exact le_of_eq (Int.mul_ediv_cancel (n : ℤ) (ne_of_gt hd_pos)).symm
              exact h1.trans (Int.ediv_le_ediv hd_pos hle)
            have hmul : (n : ℤ) * v ≤ (((d.toNat * n + q : ℕ) : ℤ) / d) * v :=
              mul_le_mul_of_nonneg_right hdiv_ge hv_pos.le
            have hle_int : Ak + 1 - (((d.toNat * n + q : ℕ) : ℤ) / d) * v ≤
                Ak + 1 - (n : ℤ) * v := by linarith only [hmul]
            exact Int.toNat_le_toNat hle_int
          have hb := Finset.sum_le_sum hterm
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hb
          omega
      exact hsub_zero.trans ((Finset.sum_le_sum_of_subset hfil_sub).trans (hblock (Mk + 1)))
    calc ∑ q ∈ Finset.range (d.toNat * k),
          (hd π (M ^ (d * (k : ℤ)) / B ^ (q : ℤ)) -
            hd π (M ^ (d * (k : ℤ)) / B ^ ((q + 1 : ℕ) : ℤ)))
        ≤ ∑ q ∈ Finset.range (d.toNat * k), d * (Ak + 1 - ((q : ℤ) / d) * v).toNat :=
          Finset.sum_le_sum hstep_k
      _ = d * ((∑ q ∈ Finset.range (d.toNat * k), (Ak + 1 - ((q : ℤ) / d) * v).toNat : ℕ) : ℤ) := by
          rw [← Finset.mul_sum, Nat.cast_sum]
      _ ≤ d * ((d.toNat : ℤ) *
            ((∑ m ∈ Finset.range (Mk + 1), (Ak + 1 - (m : ℤ) * v).toNat : ℕ) : ℤ)) := by
          have hsum1_int : ((∑ q ∈ Finset.range (d.toNat * k), (Ak + 1 - ((q : ℤ) / d) * v).toNat : ℕ) : ℤ) ≤
              (d.toNat : ℤ) *
                ((∑ m ∈ Finset.range (Mk + 1), (Ak + 1 - (m : ℤ) * v).toNat : ℕ) : ℤ) := by
            exact_mod_cast hsum1
          exact mul_le_mul_of_nonneg_left hsum1_int hd_pos.le
      _ = d * (d * ∑ m ∈ Finset.range (Mk + 1), (Ak + 1 - (m : ℤ) * v)) := by
          have hnn : ∀ m ∈ Finset.range (Mk + 1), 0 ≤ Ak + 1 - (m : ℤ) * v := fun m hm => by
            have hm_le : (m : ℤ) ≤ (Mk : ℤ) := by have := Finset.mem_range.mp hm; omega
            have hMk_le : (Mk : ℤ) * v ≤ Ak := by
              by_cases h0 : 0 ≤ Ak / v
              · have hMk : (Mk : ℤ) = Ak / v := Int.toNat_of_nonneg h0
                rw [hMk]
                have hdiv := Int.ediv_mul_add_emod Ak v
                have hmod0 := Int.emod_nonneg Ak (ne_of_gt hv_pos)
                linarith only [hdiv, hmod0]
              · have hMk : Mk = 0 := by dsimp [Mk]; omega
                rw [hMk, Nat.cast_zero, zero_mul]
                have h1 : Ak / v ≤ -1 := by omega
                have h2 : Ak / v * v ≤ -1 * v := mul_le_mul_of_nonneg_right h1 hv_pos.le
                rw [neg_one_mul] at h2
                have hdiv := Int.ediv_mul_add_emod Ak v
                have hmod0 := Int.emod_nonneg Ak (ne_of_gt hv_pos)
                have hAk0 : 0 ≤ Ak := by dsimp [Ak]; positivity
                linarith only [h2, hdiv, hmod0, hv_pos, hAk0]
            have hmv : (m : ℤ) * v ≤ Ak := le_trans (mul_le_mul_of_nonneg_right hm_le hv_pos.le) hMk_le
            linarith only [hmv]
          rw [Int.toNat_of_nonneg hd_pos.le, Nat.cast_sum]
          congr 2
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Int.toNat_of_nonneg (hnn m hm)]
  let p2 : ℤ := v * intersection π dim M M - d ^ 2
  have hp2 : 0 < p2 := hkey
  let C_lin : ℤ := d ^ 2 * ((2 * (c * d.toNat : ℕ) * d + 2 * v + 2) * d) - v * AL
  let C_const : ℤ := d ^ 2 * (((c * d.toNat : ℕ) * d + v) * ((c * d.toNat : ℕ) * d + v + 2)) - v * BL
  have hpos_ev : ∀ᶠ k : ℕ in atTop, 0 < hd π (M ^ (d * (k : ℤ)) / B ^ ((d.toNat * k : ℕ) : ℤ)) := by
    have hnat : ∀ᶠ k : ℤ in atTop, 0 < d ^ 2 * p2 * k ^ 2 - C_lin * k - C_const := by
      filter_upwards [eventually_gt_atTop (max 1 ((|C_lin| + |C_const| + 1) / (d ^ 2 * p2)))] with k hk
      have hk1 : 1 ≤ k := le_trans (le_max_left _ _) (le_of_lt hk)
      have hk_big : (|C_lin| + |C_const| + 1) / (d ^ 2 * p2) < k :=
        lt_of_le_of_lt (le_max_right _ _) hk
      have hp2d2 : 0 < d ^ 2 * p2 := mul_pos (sq_pos_of_pos hd_pos) hp2
      have h1 : |C_lin| + |C_const| + 1 < d ^ 2 * p2 * k := by
        have hdiv := Int.ediv_mul_add_emod (|C_lin| + |C_const| + 1) (d ^ 2 * p2)
        have hmod := Int.emod_lt_of_pos (|C_lin| + |C_const| + 1) hp2d2
        have hlt : (|C_lin| + |C_const| + 1) / (d ^ 2 * p2) + 1 ≤ k := by omega
        have hmul : d ^ 2 * p2 * ((|C_lin| + |C_const| + 1) / (d ^ 2 * p2) + 1) ≤ d ^ 2 * p2 * k :=
          mul_le_mul_of_nonneg_left hlt hp2d2.le
        linarith only [hdiv, hmod, hmul]
      have h1b : |C_lin| * k + |C_const| * k + k < d ^ 2 * p2 * k ^ 2 := by
        have hmul := mul_lt_mul_of_pos_right h1 (by omega : (0 : ℤ) < k)
        have heq1 : (|C_lin| + |C_const| + 1) * k = |C_lin| * k + |C_const| * k + k := by ring
        have heq2 : d ^ 2 * p2 * k * k = d ^ 2 * p2 * k ^ 2 := by ring
        linarith only [hmul, heq1, heq2]
      have h3 : C_lin * k ≤ |C_lin| * k := mul_le_mul_of_nonneg_right (le_abs_self C_lin) (by omega)
      have h4 : |C_const| ≤ |C_const| * k := by
        have := mul_le_mul_of_nonneg_left hk1 (abs_nonneg C_const)
        linarith only [this]
      have h5 : C_lin * k + C_const < d ^ 2 * p2 * k ^ 2 :=
        calc C_lin * k + C_const
            ≤ |C_lin| * k + |C_const| * k := add_le_add h3 ((le_abs_self C_const).trans h4)
          _ < |C_lin| * k + |C_const| * k + k := by linarith only [hk1]
          _ < d ^ 2 * p2 * k ^ 2 := h1b
      linarith only [h5]
    obtain ⟨K0, hK0⟩ := eventually_atTop.mp (hAL.and hnat)
    rw [Filter.eventually_atTop]
    refine ⟨max 1 K0.toNat, fun k hk => ?_⟩
    have hk_ge : K0 ≤ (k : ℤ) := by omega
    obtain ⟨hlow, hpoly⟩ := hK0 (k : ℤ) hk_ge
    have hup : hd π (M ^ (d * (k : ℤ))) - hd π (M ^ (d * (k : ℤ)) / B ^ ((d.toNat * k : ℕ) : ℤ)) ≤
        d * (d * ∑ m ∈ Finset.range ((((k : ℤ) + (c * d.toNat : ℕ)) * d / v).toNat + 1),
          (((k : ℤ) + (c * d.toNat : ℕ)) * d + 1 - (m : ℤ) * v)) := htele_loss k
    have hsum_up := sum_range_upper_bound (((k : ℤ) + (c * d.toNat : ℕ)) * d) v hv_pos
    have hcomb : 2 * v * (d * (d * ∑ m ∈ Finset.range ((((k : ℤ) + (c * d.toNat : ℕ)) * d / v).toNat + 1),
          (((k : ℤ) + (c * d.toNat : ℕ)) * d + 1 - (m : ℤ) * v))) ≤
        d ^ 2 * (((k : ℤ) + (c * d.toNat : ℕ)) * d + v) * (((k : ℤ) + (c * d.toNat : ℕ)) * d + v + 2) := by
      calc 2 * v * (d * (d * ∑ m ∈ Finset.range ((((k : ℤ) + (c * d.toNat : ℕ)) * d / v).toNat + 1),
              (((k : ℤ) + (c * d.toNat : ℕ)) * d + 1 - (m : ℤ) * v)))
          = d ^ 2 * (2 * v * ∑ m ∈ Finset.range ((((k : ℤ) + (c * d.toNat : ℕ)) * d / v).toNat + 1),
              (((k : ℤ) + (c * d.toNat : ℕ)) * d + 1 - (m : ℤ) * v)) := by ring
        _ ≤ d ^ 2 * ((((k : ℤ) + (c * d.toNat : ℕ)) * d + v) * (((k : ℤ) + (c * d.toNat : ℕ)) * d + v + 2)) :=
            mul_le_mul_of_nonneg_left hsum_up (sq_nonneg d)
        _ = d ^ 2 * (((k : ℤ) + (c * d.toNat : ℕ)) * d + v) * (((k : ℤ) + (c * d.toNat : ℕ)) * d + v + 2) := by ring
    have hdiff_pos : 0 < hd π (M ^ (d * (k : ℤ)) / B ^ ((d.toNat * k : ℕ) : ℤ)) := by
      have hmul : 0 < 2 * v * hd π (M ^ (d * (k : ℤ)) / B ^ ((d.toNat * k : ℕ) : ℤ)) := by
        have hstepA : d ^ 2 * (((k : ℤ) + (c * d.toNat : ℕ)) * d + v) *
            (((k : ℤ) + (c * d.toNat : ℕ)) * d + v + 2) <
            v * (d ^ 2 * intersection π dim M M * (k : ℤ) ^ 2 + AL * (k : ℤ) + BL) := by
          have hring : v * (d ^ 2 * intersection π dim M M * (k : ℤ) ^ 2 + AL * (k : ℤ) + BL) -
              d ^ 2 * (((k : ℤ) + (c * d.toNat : ℕ)) * d + v) *
                (((k : ℤ) + (c * d.toNat : ℕ)) * d + v + 2) =
              d ^ 2 * p2 * (k : ℤ) ^ 2 - C_lin * (k : ℤ) - C_const := by
            dsimp only [p2, C_lin, C_const]; ring
          linarith only [hpoly, hring]
        have hup2 := mul_le_mul_of_nonneg_left hup (by linarith only [hv_pos] : 0 ≤ 2 * v)
        have hlow_v : v * (d ^ 2 * intersection π dim M M * (k : ℤ) ^ 2 + AL * (k : ℤ) + BL) ≤
            2 * v * hd π (M ^ (d * (k : ℤ))) := by
          have := mul_le_mul_of_nonneg_left hlow hv_pos.le
          linarith only [this]
        have hsub_eq : 2 * v * hd π (M ^ (d * (k : ℤ))) -
            2 * v * (hd π (M ^ (d * (k : ℤ))) - hd π (M ^ (d * (k : ℤ)) / B ^ ((d.toNat * k : ℕ) : ℤ))) =
            2 * v * hd π (M ^ (d * (k : ℤ)) / B ^ ((d.toNat * k : ℕ) : ℤ)) := by ring
        linarith only [hup2, hcomb, hstepA, hlow_v, hsub_eq]
      have h2v : 0 < 2 * v := by linarith only [hv_pos]
      exact pos_of_mul_pos_right hmul h2v.le
    exact hdiff_pos
  obtain ⟨k, hk1, hpos_k⟩ := ((eventually_ge_atTop 1).and hpos_ev).exists
  have heff_k : Eff (M ^ (d * (k : ℤ)) / B ^ ((d.toNat * k : ℕ) : ℤ)) := (eff_iff_hd π).mpr hpos_k
  have hmem : (1 : ℝ) • numClass (M ^ (d * (k : ℤ)) / B ^ ((d.toNat * k : ℕ) : ℤ)) ∈ pseudoeffective X :=
    Numerical.mem_of_eff_smul (M ^ (d * (k : ℤ)) / B ^ ((d.toNat * k : ℕ) : ℤ)) heff_k 1 zero_le_one
  have hnn := intersectionBilinear_nonneg_of_ample_pseudoeffective π dim (ample_of_very hM) hmem
  rw [one_smul, intersectionBilinear_numClass] at hnn
  have hneg : intersection π dim (M ^ (d * (k : ℤ)) / B ^ ((d.toNat * k : ℕ) : ℤ)) M < 0 := by
    rw [div_eq_mul_inv, ← zpow_neg, intersection_comm, intersection_mul, intersection_zpow,
      intersection_zpow, Nat.cast_mul]
    have h1 : d * (k : ℤ) * intersection π dim M M + -(↑d.toNat * ↑k) * intersection π dim M B =
        -((k : ℤ) * d * ((t : ℤ) * intersection π dim L M)) := by
      have hd_nat' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd_pos.le
      have hd_eq' : intersection π dim M (L ^ (t : ℤ) * M) =
          (t : ℤ) * intersection π dim L M + intersection π dim M M := by
        rw [intersection_comm]; exact hd_eq
      rw [hd_nat', hd_eq', hd_eq]; ring
    have hpos_prod : 0 < (k : ℤ) * d * ((t : ℤ) * intersection π dim L M) :=
      mul_pos (mul_pos (by omega) hd_pos) (mul_pos (by exact_mod_cast (by omega : 0 < t)) hLM_pos)
    linarith only [h1, hpos_prod]
  exact hnn.not_gt (by rw [intersection_comm]; exact_mod_cast hneg)

end HyperplaneGeometry

/-! ## Part 3: The Hodge Index Theorem and disjoint negative curves -/

section HodgeIndexTheorem

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)

attribute [local instance] IsProjective.of_isClosedImmersion

private lemma prod_veryAmple_ge_one {n : ℕ} {X : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K]
    {π : X ⟶ Sp K} (i0 : Fin n) (A : Fin n → X.Line)
    (hA_va : ∀ i, (A i).IsVeryAmple π) (p : Fin n → ℕ) (hp0 : 1 ≤ p i0) :
    (∏ i : Fin n, (A i) ^ (p i : ℤ)).IsVeryAmple π := by
  have haux : ∀ (m : ℕ) (T : Finset (Fin n)), i0 ∈ T → (T.erase i0).card = m →
      (∏ i ∈ T, (A i) ^ (p i : ℤ)).IsVeryAmple π := by
    intro m
    induction m with
    | zero =>
      intro T hi0T hcard0
      have hTeq : T = {i0} := by
        ext j
        simp only [Finset.mem_singleton]
        refine ⟨fun hj => ?_, fun h => h ▸ hi0T⟩
        by_contra hne
        have hmem : j ∈ T.erase i0 := Finset.mem_erase.mpr ⟨hne, hj⟩
        rw [Finset.card_eq_zero.mp hcard0] at hmem
        exact Finset.notMem_empty j hmem
      rw [hTeq, Finset.prod_singleton, zpow_natCast]
      exact (hA_va i0).pow hp0
    | succ m ih =>
      intro T hi0T hcard
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase i0).card)
      have hjT : j ∈ T := Finset.mem_of_mem_erase hj
      have hji0 : j ≠ i0 := Finset.ne_of_mem_erase hj
      let S := T.erase j
      have hi0S : i0 ∈ S := Finset.mem_erase.mpr ⟨hji0.symm, hi0T⟩
      have hScard : (S.erase i0).card = m := by
        have heq : S.erase i0 = (T.erase i0).erase j := Finset.erase_right_comm
        rw [heq, Finset.card_erase_of_mem hj, hcard]; omega
      have hih := ih S hi0S hScard
      have hTins : T = insert j S := (Finset.insert_erase hjT).symm
      rw [hTins, Finset.prod_insert (Finset.notMem_erase j T)]
      by_cases hpj : p j = 0
      · rw [hpj, Nat.cast_zero, zpow_zero, one_mul]; exact hih
      · rw [zpow_natCast]; exact ((hA_va j).pow (Nat.pos_of_ne_zero hpj)).mul hih
  exact haux (Finset.univ.erase i0).card Finset.univ (Finset.mem_univ i0) rfl

private lemma prod_numClass_eq_sum {n : ℕ} {X : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K]
    {π : X ⟶ Sp K} [IsProjective π] (A : Fin n → X.Line) (p : Fin n → ℕ) :
    numClass (∏ i : Fin n, (A i) ^ (p i : ℤ)) =
      ∑ i : Fin n, (p i : ℝ) • numClass (A i) := by
  have hfin : ∀ (T : Finset (Fin n)),
      numClass (∏ i ∈ T, (A i) ^ (p i : ℤ)) = ∑ i ∈ T, (p i : ℝ) • numClass (A i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, numClass_one (π := π)]
    | @insert i T hiT ih =>
      rw [Finset.prod_insert hiT, Finset.sum_insert hiT,
        numClass_mul (π := π), numClass_zpow (π := π), ih]
      have hz : (p i : ℤ) • numClass (A i) = (p i : ℝ) • numClass (A i) := by
        ext q
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]
        push_cast
        rfl
      rw [hz]
  exact hfin Finset.univ

private lemma floor_approx_numClass {n : ℕ} {X : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K]
    {π : X ⟶ Sp K} [IsProjective π] (i0 : Fin n) (L : X.Line) (A : Fin n → X.Line)
    (hA0 : numClass (A i0) = numClass L) (u : Fin n → ℝ) (k t : ℕ) :
    let P_vec : NOne X := ∑ i : Fin n, u i • numClass (A i)
    let e : Fin n → ℝ := fun i =>
      if i = i0 then ((t : ℝ) + (k : ℝ) * u i0) - (Nat.floor ((t : ℝ) + (k : ℝ) * u i0) : ℝ)
      else ((k : ℝ) * u i) - (Nat.floor ((k : ℝ) * u i) : ℝ)
    let p : Fin n → ℕ := fun i =>
      if i = i0 then Nat.floor ((t : ℝ) + (k : ℝ) * u i0) else Nat.floor ((k : ℝ) * u i)
    numClass (∏ i : Fin n, (A i) ^ (p i : ℤ)) =
      (t : ℝ) • numClass L + (k : ℝ) • P_vec - ∑ i : Fin n, e i • numClass (A i) := by
  intro P_vec e p
  have hP_split : (k : ℝ) • P_vec = ∑ i : Fin n, ((k : ℝ) * u i) • numClass (A i) := by
    dsimp only [P_vec]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => smul_smul (k : ℝ) (u i) (numClass (A i))
  rw [prod_numClass_eq_sum (π := π) A p, hP_split]
  rw [← Finset.add_sum_erase Finset.univ (fun i => (p i : ℝ) • numClass (A i)) (Finset.mem_univ i0),
    ← Finset.add_sum_erase (s := Finset.univ) (f := fun i => ((k : ℝ) * u i) • numClass (A i)) (Finset.mem_univ i0),
    ← Finset.add_sum_erase (s := Finset.univ) (f := fun i => e i • numClass (A i)) (Finset.mem_univ i0), hA0]
  have h0 : (p i0 : ℝ) • numClass L =
      ((t : ℝ) + (k : ℝ) * u i0) • numClass L - e i0 • numClass L := by
    ext w
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have he : e i0 = ((t : ℝ) + (k : ℝ) * u i0) - (p i0 : ℝ) := by dsimp only [e, p]; simp
    rw [he]; ring
  have hrest : ∑ i ∈ Finset.univ.erase i0, (p i : ℝ) • numClass (A i) =
      ∑ i ∈ Finset.univ.erase i0, ((k : ℝ) * u i) • numClass (A i) -
      ∑ i ∈ Finset.univ.erase i0, e i • numClass (A i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    ext w
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have he : e i = ((k : ℝ) * u i) - (p i : ℝ) := by dsimp only [e, p]; simp [hne]
    rw [he]; ring
  rw [h0, hrest, add_smul ((t : ℝ)) ((k : ℝ) * u i0)]
  abel

private lemma two_sided_quad_contradiction {A B C : ℝ}
    (hA : A ≤ 0) (hB : B ≤ 0) (hΔ : 0 < A + B - 2 * C)
    (h2 : ∀ m n : ℕ, (m : ℝ) ^ 2 * A - 2 * (m : ℝ) * (n : ℝ) * C + (n : ℝ) ^ 2 * B ≤ 0) :
    False := by
  have hC_neg : C < 0 := by linarith
  let C' : ℝ := -C
  have hC'_pos : 0 < C' := by dsimp only [C']; linarith
  have h2' : ∀ m n : ℕ, (m : ℝ) ^ 2 * A + 2 * (m : ℝ) * (n : ℝ) * C' + (n : ℝ) ^ 2 * B ≤ 0 := by
    intro m n
    have h := h2 m n
    dsimp only [C']
    linarith
  by_cases hA0 : A = 0
  · obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((-B) / (2 * C'))
    have hmul := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * C')).mp hm₀
    have hle := h2' m₀ 1
    rw [hA0] at hle
    simp only [Nat.cast_one, mul_zero, zero_add, mul_one, one_pow] at hle
    linarith
  · have hA_neg : A < 0 := lt_of_le_of_ne hA hA0
    let a' : ℝ := -A
    have ha'_pos : 0 < a' := by dsimp only [a']; linarith
    let D : ℝ := C' ^ 2 - A * B
    by_cases hD : D ≤ 0
    · have hC'2 : C' ^ 2 ≤ A * B := by dsimp only [D] at hD; linarith
      have hAB_le : 4 * (A * B) ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
      have h4C' : 4 * C' ^ 2 ≤ (A + B) ^ 2 := by linarith
      have hAB_neg : A + B ≤ 0 := by linarith
      have hdiff_pos : 0 < A + B + 2 * C' := by dsimp only [C']; linarith
      have hneg_pos : 0 < -(A + B) + 2 * C' := by linarith
      have hprod_pos : 0 < (A + B + 2 * C') * (-(A + B) + 2 * C') :=
        mul_pos hdiff_pos hneg_pos
      nlinarith [hprod_pos, h4C']
    · have hD_pos : 0 < D := lt_of_not_ge hD
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt (a' ^ 2 / D)
      let n : ℕ := max 1 n₀
      have hn1 : 1 ≤ n := le_max_left _ _
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_gt : a' ^ 2 < (n : ℝ) ^ 2 * D := by
        have h1 : a' ^ 2 / D < (n : ℝ) :=
          lt_of_lt_of_le hn₀ (by exact_mod_cast le_max_right 1 n₀)
        have h2 := (div_lt_iff₀ hD_pos).mp h1
        have hsq : (n : ℝ) * D * 1 ≤ (n : ℝ) * D * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hn1R (mul_nonneg hn_pos.le hD_pos.le)
        have heq : (n : ℝ) * D * (n : ℝ) = (n : ℝ) ^ 2 * D := by ring
        linarith only [h2, hsq, heq]
      let m : ℕ := Nat.floor ((n : ℝ) * C' / a')
      have hm_le : (m : ℝ) ≤ (n : ℝ) * C' / a' :=
        Nat.floor_le (div_nonneg (mul_nonneg hn_pos.le hC'_pos.le) ha'_pos.le)
      have hm_gt : (n : ℝ) * C' / a' < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      let r : ℝ := (n : ℝ) * C' - (m : ℝ) * a'
      have hr0 : 0 ≤ r := by
        dsimp only [r]
        have h1 := (le_div_iff₀ ha'_pos).mp hm_le
        linarith only [h1]
      have hr_lt : r < a' := by
        dsimp only [r]
        have h1 := (div_lt_iff₀ ha'_pos).mp hm_gt
        linarith only [h1]
      have hr2_lt : r ^ 2 < a' ^ 2 := by nlinarith [hr0, hr_lt, ha'_pos]
      have hlt : r ^ 2 < (n : ℝ) ^ 2 * D := lt_trans hr2_lt hn_gt
      have hid : a' * ((m : ℝ) ^ 2 * A + 2 * (m : ℝ) * (n : ℝ) * C' + (n : ℝ) ^ 2 * B) =
          (n : ℝ) ^ 2 * D - r ^ 2 := by
        dsimp only [D, r, a']
        ring
      have hpos : 0 < a' * ((m : ℝ) ^ 2 * A + 2 * (m : ℝ) * (n : ℝ) * C' + (n : ℝ) ^ 2 * B) := by
        linarith only [hid, hlt]
      have hpos' : 0 < (m : ℝ) ^ 2 * A + 2 * (m : ℝ) * (n : ℝ) * C' + (n : ℝ) ^ 2 * B :=
        pos_of_mul_pos_right hpos ha'_pos.le
      linarith only [hpos', h2' m n]

omit [CharZero K] [AlgebraicGeometry.IsIntegral X] in
/-- Decomposition contradiction: if `x = ∑ i, ξ i • numClass (A i)` with `B x L = 0`
and `B x x > 0` (where `A i0 = L` and each `A i` is very ample), then large integer
approximations `M_P`, `M_Q` of `L + k • P` and `L + k • Q` satisfy both
`m^2 * A + 2*m*n * C + n^2 * B ≤ 0` (via `M_P^m * M_Q^n`) and
`m^2 * A - 2*m*n * C + n^2 * B ≤ 0` (via `(L^r * M_P^(-m)) * M_Q^n`), contradicting
`A + B - 2 * C > 0`. -/
private lemma hodge_pq_contradiction (_dim : topologicalKrullDim X = 2)
    {n : ℕ} (i0 : Fin n) {L : X.Line} (hL_va : L.IsVeryAmple π) {a : ℝ}
    (ha_pos : 0 < a) {B : NOne X →ₗ[ℝ] NOne X →ₗ[ℝ] ℝ}
    (hB_symm : ∀ u v, B u v = B v u)
    (hB_LL : B (numClass L) (numClass L) = a)
    (hB_ineq : ∀ M : X.Line, M.IsVeryAmple π →
      a * B (numClass M) (numClass M) ≤ (B (numClass M) (numClass L)) ^ 2)
    (A : Fin n → X.Line) (hA_va : ∀ i, (A i).IsVeryAmple π)
    (hA0 : numClass (A i0) = numClass L)
    (ξ : Fin n → ℝ) {x : NOne X} (hx_sum : ∑ i : Fin n, ξ i • numClass (A i) = x)
    (hx_pos : 0 < B x x) (hx_L : B x (numClass L) = 0) : False := by
  classical
  let uP : Fin n → ℝ := fun i => max (ξ i) 0
  let uQ : Fin n → ℝ := fun i => max (-ξ i) 0
  have huP_nn : ∀ i, 0 ≤ uP i := fun i => le_max_right _ _
  have huQ_nn : ∀ i, 0 ≤ uQ i := fun i => le_max_right _ _
  have huPQ : ∀ i, uP i - uQ i = ξ i := fun i => by
    dsimp only [uP, uQ]
    rcases le_total (ξ i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  let P_vec : NOne X := ∑ i : Fin n, uP i • numClass (A i)
  let Q_vec : NOne X := ∑ i : Fin n, uQ i • numClass (A i)
  have hPQ_x : P_vec - Q_vec = x := by
    rw [← hx_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext t
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← sub_mul, huPQ i]
  have hPQ_L : B P_vec (numClass L) = B Q_vec (numClass L) := by
    have h0 : B (P_vec - Q_vec) (numClass L) = 0 := by rw [hPQ_x, hx_L]
    rw [map_sub, LinearMap.sub_apply] at h0
    linarith only [h0]
  let α : ℝ := B P_vec P_vec
  let β : ℝ := B Q_vec Q_vec
  let γ : ℝ := B P_vec Q_vec
  let Δ : ℝ := B x x
  let P₀ : ℝ := B P_vec (numClass L)
  have hPQ_norm : α + β - 2 * γ = Δ := by
    have h1 : B (P_vec - Q_vec) (P_vec - Q_vec) = Δ := by rw [hPQ_x]
    dsimp only [α, β, γ]
    simp only [map_sub, LinearMap.sub_apply] at h1
    rw [hB_symm Q_vec P_vec] at h1
    linarith only [h1]
  let C_L : ℝ := ∑ i : Fin n, |B (numClass (A i)) (numClass L)|
  let C_r : ℝ := ∑ i : Fin n, ∑ j : Fin n, |B (numClass (A i)) (numClass (A j))|
  let C_x : ℝ := ∑ i : Fin n, |B x (numClass (A i))|
  have hCL_nn : 0 ≤ C_L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let eP : ℕ → Fin n → ℝ := fun k i =>
    if i = i0 then (1 + (k : ℝ) * uP i0) - (Nat.floor (1 + (k : ℝ) * uP i0) : ℝ)
    else ((k : ℝ) * uP i) - (Nat.floor ((k : ℝ) * uP i) : ℝ)
  let eQ : ℕ → Fin n → ℝ := fun k i =>
    if i = i0 then (1 + (k : ℝ) * uQ i0) - (Nat.floor (1 + (k : ℝ) * uQ i0) : ℝ)
    else ((k : ℝ) * uQ i) - (Nat.floor ((k : ℝ) * uQ i) : ℝ)
  let p : ℕ → Fin n → ℕ := fun k i =>
    if i = i0 then Nat.floor (1 + (k : ℝ) * uP i0) else Nat.floor ((k : ℝ) * uP i)
  let q : ℕ → Fin n → ℕ := fun k i =>
    if i = i0 then Nat.floor (1 + (k : ℝ) * uQ i0) else Nat.floor ((k : ℝ) * uQ i)
  have hePQ_abs : ∀ k i, |eP k i - eQ k i| ≤ 1 := fun k i => by
    have hP0 : 0 ≤ eP k i ∧ eP k i ≤ 1 := by
      dsimp only [eP]; split_ifs
      · have hnn : 0 ≤ 1 + (k : ℝ) * uP i0 := by
          have : 0 ≤ (k : ℝ) * uP i0 := mul_nonneg (Nat.cast_nonneg k) (huP_nn i0); linarith
        exact ⟨sub_nonneg.mpr (Nat.floor_le hnn), by linarith [Nat.lt_floor_add_one (1 + (k : ℝ) * uP i0)]⟩
      · have hnn : 0 ≤ (k : ℝ) * uP i := mul_nonneg (Nat.cast_nonneg k) (huP_nn i)
        exact ⟨sub_nonneg.mpr (Nat.floor_le hnn), by linarith [Nat.lt_floor_add_one ((k : ℝ) * uP i)]⟩
    have hQ0 : 0 ≤ eQ k i ∧ eQ k i ≤ 1 := by
      dsimp only [eQ]; split_ifs
      · have hnn : 0 ≤ 1 + (k : ℝ) * uQ i0 := by
          have : 0 ≤ (k : ℝ) * uQ i0 := mul_nonneg (Nat.cast_nonneg k) (huQ_nn i0); linarith
        exact ⟨sub_nonneg.mpr (Nat.floor_le hnn), by linarith [Nat.lt_floor_add_one (1 + (k : ℝ) * uQ i0)]⟩
      · have hnn : 0 ≤ (k : ℝ) * uQ i := mul_nonneg (Nat.cast_nonneg k) (huQ_nn i)
        exact ⟨sub_nonneg.mpr (Nat.floor_le hnn), by linarith [Nat.lt_floor_add_one ((k : ℝ) * uQ i)]⟩
    rw [abs_le]; constructor <;> linarith only [hP0.1, hP0.2, hQ0.1, hQ0.2]
  have hp0_ge : ∀ k, 1 ≤ p k i0 := fun k => by
    dsimp only [p]; simp only [ite_true]
    have h1 : ((1 : ℕ) : ℝ) ≤ 1 + (k : ℝ) * uP i0 := by
      have : 0 ≤ (k : ℝ) * uP i0 := mul_nonneg (Nat.cast_nonneg k) (huP_nn i0)
      simpa using (by linarith : (1 : ℝ) ≤ 1 + (k : ℝ) * uP i0)
    exact Nat.le_floor h1
  have hq0_ge : ∀ k, 1 ≤ q k i0 := fun k => by
    dsimp only [q]; simp only [ite_true]
    have h1 : ((1 : ℕ) : ℝ) ≤ 1 + (k : ℝ) * uQ i0 := by
      have : 0 ≤ (k : ℝ) * uQ i0 := mul_nonneg (Nat.cast_nonneg k) (huQ_nn i0)
      simpa using (by linarith : (1 : ℝ) ≤ 1 + (k : ℝ) * uQ i0)
    exact Nat.le_floor h1
  let rP : ℕ → NOne X := fun k => ∑ i : Fin n, eP k i • numClass (A i)
  let rQ : ℕ → NOne X := fun k => ∑ i : Fin n, eQ k i • numClass (A i)
  have hMP_num : ∀ k, numClass (∏ i : Fin n, (A i) ^ (p k i : ℤ)) =
      (1 : ℝ) • numClass L + (k : ℝ) • P_vec - rP k :=
    fun k => by simpa only [Nat.cast_one] using floor_approx_numClass (π := π) i0 L A hA0 uP k 1
  have hMQ_num : ∀ k, numClass (∏ i : Fin n, (A i) ^ (q k i : ℤ)) =
      (1 : ℝ) • numClass L + (k : ℝ) • Q_vec - rQ k :=
    fun k => by simpa only [Nat.cast_one] using floor_approx_numClass (π := π) i0 L A hA0 uQ k 1
  have hcomb_L : ∀ (e : Fin n → ℝ), (∀ i, |e i| ≤ 1) →
      |B (∑ i : Fin n, e i • numClass (A i)) (numClass L)| ≤ C_L := fun e he => by
    rw [map_sum, LinearMap.sum_apply]
    calc |∑ i : Fin n, B (e i • numClass (A i)) (numClass L)|
        = |∑ i : Fin n, e i * B (numClass (A i)) (numClass L)| :=
          congrArg abs (Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul])
      _ ≤ ∑ i : Fin n, |e i * B (numClass (A i)) (numClass L)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ C_L := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (he i)
  have hcomb_r : ∀ (e₁ e₂ : Fin n → ℝ), (∀ i, |e₁ i| ≤ 1) → (∀ j, |e₂ j| ≤ 1) →
      |B (∑ i : Fin n, e₁ i • numClass (A i)) (∑ j : Fin n, e₂ j • numClass (A j))| ≤ C_r := fun e₁ e₂ h₁ h₂ => by
    have hmap : B (∑ i : Fin n, e₁ i • numClass (A i)) = ∑ i : Fin n, e₁ i • B (numClass (A i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_smul B (e₁ i) (numClass (A i))
    rw [hmap, LinearMap.sum_apply]
    calc |∑ i : Fin n, e₁ i * B (numClass (A i)) (∑ j : Fin n, e₂ j • numClass (A j))|
        = |∑ i : Fin n, ∑ j : Fin n, (e₁ i * e₂ j) * B (numClass (A i)) (numClass (A j))| := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul]; ring
      _ ≤ ∑ i : Fin n, |∑ j : Fin n, (e₁ i * e₂ j) * B (numClass (A i)) (numClass (A j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |(e₁ i * e₂ j) * B (numClass (A i)) (numClass (A j))| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ C_r := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_mul]
          have hprod : |e₁ i| * |e₂ j| ≤ 1 :=
            (mul_le_of_le_one_right (abs_nonneg _) (h₂ j)).trans (h₁ i)
          exact mul_le_of_le_one_left (abs_nonneg _) hprod
  have hcomb_x : ∀ (e : Fin n → ℝ), (∀ i, |e i| ≤ 1) →
      |B x (∑ i : Fin n, e i • numClass (A i))| ≤ C_x := fun e he => by
    rw [map_sum]
    calc |∑ i : Fin n, B x (e i • numClass (A i))|
        = |∑ i : Fin n, e i * B x (numClass (A i))| :=
          congrArg abs (Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul])
      _ ≤ ∑ i : Fin n, |e i * B x (numClass (A i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ C_x := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (he i)
  let E_b : ℝ := 2 * a * C_x + a * C_r + C_L ^ 2 + 1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (E_b / (a * Δ))
  let k : ℕ := max 1 k₀
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left 1 k₀
  have hk_gt : (2 * a * C_x + a * C_r + C_L ^ 2 + 1) * (k : ℝ) < a * Δ * (k : ℝ) ^ 2 := by
    have hk1 : E_b / (a * Δ) < (k : ℝ) :=
      lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_right 1 k₀)
    have hmul := (div_lt_iff₀ (mul_pos ha_pos hx_pos)).mp hk1
    have hstep := mul_lt_mul_of_pos_right hmul (lt_of_lt_of_le zero_lt_one hk1R)
    have heq : (a * Δ * (k : ℝ)) * (k : ℝ) = a * Δ * (k : ℝ) ^ 2 := by ring
    dsimp only [E_b] at hstep
    linarith only [hstep, heq]
  let M_P : X.Line := ∏ i : Fin n, (A i) ^ (p k i : ℤ)
  let M_Q : X.Line := ∏ i : Fin n, (A i) ^ (q k i : ℤ)
  have hMP_va : M_P.IsVeryAmple π := prod_veryAmple_ge_one i0 A hA_va (p k) (hp0_ge k)
  have hMQ_va : M_Q.IsVeryAmple π := prod_veryAmple_ge_one i0 A hA_va (q k) (hq0_ge k)
  set MP := numClass M_P
  set MQ := numClass M_Q
  have hMP : MP = (1 : ℝ) • numClass L + (k : ℝ) • P_vec - rP k := hMP_num k
  have hMQ : MQ = (1 : ℝ) • numClass L + (k : ℝ) • Q_vec - rQ k := hMQ_num k
  set u := B MP (numClass L)
  set v := B MQ (numClass L)
  have hu : u = a + (k : ℝ) * P₀ - B (rP k) (numClass L) := by
    dsimp only [u]; rw [hMP]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hB_LL, one_smul, P₀]
  have hv : v = a + (k : ℝ) * P₀ - B (rQ k) (numClass L) := by
    dsimp only [v]; rw [hMQ]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hB_LL, one_smul]
    rw [← hPQ_L]
  have hbaseP : ∀ w : NOne X,
      B ((1 : ℝ) • numClass L + (k : ℝ) • P_vec) w =
        B w (numClass L) + (k : ℝ) * B P_vec w := by
    intro w
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, one_smul]
    rw [hB_symm (numClass L) w]
  have hbaseQ : ∀ w : NOne X,
      B ((1 : ℝ) • numClass L + (k : ℝ) • Q_vec) w =
        B w (numClass L) + (k : ℝ) * B Q_vec w := by
    intro w
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, one_smul]
    rw [hB_symm (numClass L) w]
  let e₁ := -2 * a * (k : ℝ) * B P_vec (rP k) + 2 * (k : ℝ) * P₀ * B (rP k) (numClass L) +
      a * B (rP k) (rP k) - (B (rP k) (numClass L)) ^ 2
  let e₂ := -2 * a * (k : ℝ) * B Q_vec (rQ k) + 2 * (k : ℝ) * P₀ * B (rQ k) (numClass L) +
      a * B (rQ k) (rQ k) - (B (rQ k) (numClass L)) ^ 2
  let e₃ := -a * (k : ℝ) * B P_vec (rQ k) - a * (k : ℝ) * B Q_vec (rP k) + a * B (rP k) (rQ k) +
      (k : ℝ) * P₀ * (B (rP k) (numClass L) + B (rQ k) (numClass L)) -
      B (rP k) (numClass L) * B (rQ k) (numClass L)
  have hMP2 : a * B MP MP = u ^ 2 + ((k : ℝ) ^ 2 * (a * α - P₀ ^ 2) + e₁) := by
    have hBMP : B MP MP =
        B ((1 : ℝ) • numClass L + (k : ℝ) • P_vec) ((1 : ℝ) • numClass L + (k : ℝ) • P_vec) -
        2 * B ((1 : ℝ) • numClass L + (k : ℝ) • P_vec) (rP k) + B (rP k) (rP k) := by
      rw [hMP]; simp only [map_sub, LinearMap.sub_apply]
      rw [hB_symm (rP k) ((1 : ℝ) • numClass L + (k : ℝ) • P_vec)]; ring
    have hBP0 : B ((1 : ℝ) • numClass L + (k : ℝ) • P_vec) ((1 : ℝ) • numClass L + (k : ℝ) • P_vec) =
        a + 2 * (k : ℝ) * P₀ + (k : ℝ) ^ 2 * α := by
      rw [hbaseP]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB_LL]
      dsimp only [α, P₀]; ring
    have hBPr := hbaseP (rP k)
    rw [hBMP, hBP0, hBPr]
    change a * _ = (B MP (numClass L)) ^ 2 + ((k : ℝ) ^ 2 * (a * α - P₀ ^ 2) + e₁)
    rw [show B MP (numClass L) = a + (k : ℝ) * P₀ - B (rP k) (numClass L) from hu]
    dsimp only [e₁]; ring
  have hMQ2 : a * B MQ MQ = v ^ 2 + ((k : ℝ) ^ 2 * (a * β - P₀ ^ 2) + e₂) := by
    have hBMQ : B MQ MQ =
        B ((1 : ℝ) • numClass L + (k : ℝ) • Q_vec) ((1 : ℝ) • numClass L + (k : ℝ) • Q_vec) -
        2 * B ((1 : ℝ) • numClass L + (k : ℝ) • Q_vec) (rQ k) + B (rQ k) (rQ k) := by
      rw [hMQ]; simp only [map_sub, LinearMap.sub_apply]
      rw [hB_symm (rQ k) ((1 : ℝ) • numClass L + (k : ℝ) • Q_vec)]; ring
    have hBQ0 : B ((1 : ℝ) • numClass L + (k : ℝ) • Q_vec) ((1 : ℝ) • numClass L + (k : ℝ) • Q_vec) =
        a + 2 * (k : ℝ) * P₀ + (k : ℝ) ^ 2 * β := by
      rw [hbaseQ]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB_LL, ← hPQ_L]
      dsimp only [β, P₀]; ring
    have hBQr := hbaseQ (rQ k)
    rw [hBMQ, hBQ0, hBQr]
    change a * _ = (B MQ (numClass L)) ^ 2 + ((k : ℝ) ^ 2 * (a * β - P₀ ^ 2) + e₂)
    rw [show B MQ (numClass L) = a + (k : ℝ) * P₀ - B (rQ k) (numClass L) from hv]
    dsimp only [e₂]; ring
  have hMPQ : a * B MP MQ = u * v + ((k : ℝ) ^ 2 * (a * γ - P₀ ^ 2) + e₃) := by
    have hBMPQ : B MP MQ =
        B ((1 : ℝ) • numClass L + (k : ℝ) • P_vec) ((1 : ℝ) • numClass L + (k : ℝ) • Q_vec) -
        B ((1 : ℝ) • numClass L + (k : ℝ) • P_vec) (rQ k) -
        B ((1 : ℝ) • numClass L + (k : ℝ) • Q_vec) (rP k) + B (rP k) (rQ k) := by
      rw [hMP, hMQ]; simp only [map_sub, LinearMap.sub_apply]
      rw [hB_symm (rP k) ((1 : ℝ) • numClass L + (k : ℝ) • Q_vec)]; ring
    have hBPQ0 : B ((1 : ℝ) • numClass L + (k : ℝ) • P_vec) ((1 : ℝ) • numClass L + (k : ℝ) • Q_vec) =
        a + 2 * (k : ℝ) * P₀ + (k : ℝ) ^ 2 * γ := by
      rw [hbaseP]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB_LL, ← hPQ_L]
      dsimp only [γ, P₀]; ring
    have hBPrQ := hbaseP (rQ k)
    have hBQrP := hbaseQ (rP k)
    rw [hBMPQ, hBPQ0, hBPrQ, hBQrP]
    change a * _ = (B MP (numClass L)) * (B MQ (numClass L)) + ((k : ℝ) ^ 2 * (a * γ - P₀ ^ 2) + e₃)
    rw [show B MP (numClass L) = a + (k : ℝ) * P₀ - B (rP k) (numClass L) from hu,
      show B MQ (numClass L) = a + (k : ℝ) * P₀ - B (rQ k) (numClass L) from hv]
    dsimp only [e₃]; ring
  let A₀ : ℝ := (k : ℝ) ^ 2 * (a * α - P₀ ^ 2) + e₁
  let B₀ : ℝ := (k : ℝ) ^ 2 * (a * β - P₀ ^ 2) + e₂
  let C₀ : ℝ := (k : ℝ) ^ 2 * (a * γ - P₀ ^ 2) + e₃
  have hA0_le : A₀ ≤ 0 := by
    have h := hB_ineq M_P hMP_va
    rw [hMP2] at h
    dsimp only [A₀]; linarith only [h]
  have hB0_le : B₀ ≤ 0 := by
    have h := hB_ineq M_Q hMQ_va
    rw [hMQ2] at h
    dsimp only [B₀]; linarith only [h]
  have hΔ0_pos : 0 < A₀ + B₀ - 2 * C₀ := by
    let ed : Fin n → ℝ := fun i => eP k i - eQ k i
    have hr_eq : rP k - rQ k = ∑ i : Fin n, ed i • numClass (A i) := by
      dsimp only [rP, rQ, ed]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => (sub_smul (eP k i) (eQ k i) (numClass (A i))).symm
    have hbx : |B x (rP k - rQ k)| ≤ C_x := by rw [hr_eq]; exact hcomb_x ed (hePQ_abs k)
    have hbr : |B (rP k - rQ k) (rP k - rQ k)| ≤ C_r := by
      rw [hr_eq]; exact hcomb_r ed ed (hePQ_abs k) (hePQ_abs k)
    have hbl : |B (rP k - rQ k) (numClass L)| ≤ C_L := by
      rw [hr_eq]; exact hcomb_L ed (hePQ_abs k)
    have he_sum_eq : e₁ + e₂ - 2 * e₃ =
        -2 * a * (k : ℝ) * B x (rP k - rQ k) +
        a * B (rP k - rQ k) (rP k - rQ k) -
        (B (rP k - rQ k) (numClass L)) ^ 2 := by
      dsimp only [e₁, e₂, e₃]
      rw [← hPQ_x]
      simp only [map_sub, LinearMap.sub_apply]
      rw [hB_symm (rQ k) (rP k)]
      ring
    have h1 : -(2 * a * C_x * (k : ℝ)) ≤ -2 * a * (k : ℝ) * B x (rP k - rQ k) := by
      have hmul := mul_le_mul_of_nonneg_left hbx
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha_pos.le) (by linarith only [hk1R]))
      have hnp : (-2 * a * (k : ℝ)) ≤ 0 := by
        have : 0 < 2 * a * (k : ℝ) := by positivity
        linarith only [this]
      calc -(2 * a * C_x * (k : ℝ))
          = -(2 * a * (k : ℝ) * C_x) := by ring
        _ ≤ -(2 * a * (k : ℝ) * |B x (rP k - rQ k)|) := neg_le_neg hmul
        _ = (-2 * a * (k : ℝ)) * |B x (rP k - rQ k)| := by ring
        _ ≤ (-2 * a * (k : ℝ)) * B x (rP k - rQ k) :=
          mul_le_mul_of_nonpos_left (le_abs_self _) hnp
        _ = -2 * a * (k : ℝ) * B x (rP k - rQ k) := by ring
    have h2 : -(a * C_r) ≤ a * B (rP k - rQ k) (rP k - rQ k) := by
      have h := mul_le_mul_of_nonneg_left (neg_abs_le (B (rP k - rQ k) (rP k - rQ k))) ha_pos.le
      have h' := mul_le_mul_of_nonneg_left hbr ha_pos.le
      linarith only [h, h']
    have h3 : -(C_L ^ 2) ≤ -(B (rP k - rQ k) (numClass L)) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hbl 2
      rw [← sq_abs (B (rP k - rQ k) (numClass L))]
      linarith only [h]
    have hlow : -(E_b * (k : ℝ)) ≤ e₁ + e₂ - 2 * e₃ := by
      have h1b : 0 ≤ 2 * a * C_x := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha_pos.le)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have h2b : 0 ≤ a * C_r := mul_nonneg ha_pos.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have h3b : 0 ≤ C_L ^ 2 := sq_nonneg C_L
      have h4 : (a * C_r + C_L ^ 2) * 1 ≤ (a * C_r + C_L ^ 2) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hk1R (by linarith only [h2b, h3b])
      rw [he_sum_eq]
      dsimp only [E_b]
      linarith only [h1, h2, h3, h4, hk1R]
    have hid : A₀ + B₀ - 2 * C₀ = a * Δ * (k : ℝ) ^ 2 + (e₁ + e₂ - 2 * e₃) := by
      dsimp only [A₀, B₀, C₀]; rw [← hPQ_norm]; ring
    linarith only [hid, hlow, hk_gt]
  have hqf1 : ∀ m n : ℕ, (m : ℝ) ^ 2 * A₀ + 2 * (m : ℝ) * (n : ℝ) * C₀ + (n : ℝ) ^ 2 * B₀ ≤ 0 := by
    intro m n
    by_cases hmn : m = 0 ∧ n = 0
    · rw [hmn.1, hmn.2]; simp
    · let M₁ : X.Line := M_P ^ (m : ℤ) * M_Q ^ (n : ℤ)
      have hM₁_va : M₁.IsVeryAmple π := by
        dsimp only [M₁]
        by_cases hm : m = 0
        · have hn : 1 ≤ n := by omega
          rw [hm, Nat.cast_zero, zpow_zero, one_mul, zpow_natCast]
          exact hMQ_va.pow hn
        · by_cases hn : n = 0
          · rw [hn, Nat.cast_zero, zpow_zero, mul_one, zpow_natCast]
            exact hMP_va.pow (Nat.pos_of_ne_zero hm)
          · exact (hMP_va.pow (Nat.pos_of_ne_zero hm)).mul (hMQ_va.pow (Nat.pos_of_ne_zero hn))
      have hnum : numClass M₁ = (m : ℝ) • MP + (n : ℝ) • MQ := by
        dsimp only [M₁, MP, MQ]
        rw [numClass_mul (π := π), numClass_zpow (π := π), numClass_zpow (π := π)]
        have h1 : (m : ℤ) • numClass M_P = (m : ℝ) • numClass M_P := by
          ext w; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_natCast]
        have h2 : (n : ℤ) • numClass M_Q = (n : ℝ) • numClass M_Q := by
          ext w; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_natCast]
        rw [h1, h2]
      have hineq := hB_ineq M₁ hM₁_va
      rw [hnum] at hineq
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hineq
      rw [hB_symm MQ MP] at hineq
      have hd : a * ((m : ℝ) * ((m : ℝ) * B MP MP + (n : ℝ) * B MP MQ) +
          (n : ℝ) * ((m : ℝ) * B MP MQ + (n : ℝ) * B MQ MQ)) =
          (m : ℝ) * ((m : ℝ) * (a * B MP MP) + (n : ℝ) * (a * B MP MQ)) +
          (n : ℝ) * ((m : ℝ) * (a * B MP MQ) + (n : ℝ) * (a * B MQ MQ)) := by ring
      rw [hd, hMP2, hMQ2, hMPQ] at hineq
      dsimp only [A₀, B₀, C₀]
      have hid : (m : ℝ) * ((m : ℝ) * (u ^ 2 + (a * (k : ℝ) ^ 2 * α + e₁)) +
          (n : ℝ) * (u * v + (a * (k : ℝ) ^ 2 * γ + e₃))) +
          (n : ℝ) * ((m : ℝ) * (u * v + (a * (k : ℝ) ^ 2 * γ + e₃)) +
          (n : ℝ) * (v ^ 2 + (a * (k : ℝ) ^ 2 * β + e₂))) -
          ((m : ℝ) * u + (n : ℝ) * v) ^ 2 =
          (m : ℝ) ^ 2 * (a * (k : ℝ) ^ 2 * α + e₁) +
          2 * (m : ℝ) * (n : ℝ) * (a * (k : ℝ) ^ 2 * γ + e₃) +
          (n : ℝ) ^ 2 * (a * (k : ℝ) ^ 2 * β + e₂) := by ring
      linarith only [hineq, hid]
  have hqf2 : ∀ m n : ℕ, (m : ℝ) ^ 2 * A₀ - 2 * (m : ℝ) * (n : ℝ) * C₀ + (n : ℝ) ^ 2 * B₀ ≤ 0 := by
    intro m n
    have hL_amp : L.IsAmple := ample_of_very hL_va
    obtain ⟨r, hr⟩ := (hL_amp.eventually_isVeryAmple_mul (M_P ^ (-(m : ℤ))) π).exists
    have hLr_va : (L ^ (r : ℤ) * M_P ^ (-(m : ℤ))).IsVeryAmple π := by
      simpa [zpow_natCast] using hr
    let M₂ : X.Line := (L ^ (r : ℤ) * M_P ^ (-(m : ℤ))) * M_Q ^ (n : ℤ)
    have hM₂_va : M₂.IsVeryAmple π := by
      dsimp only [M₂]
      by_cases hn : n = 0
      · rw [hn, Nat.cast_zero, zpow_zero, mul_one]; exact hLr_va
      · exact hLr_va.mul (hMQ_va.pow (Nat.pos_of_ne_zero hn))
    have hnum : numClass M₂ = (r : ℝ) • numClass L - (m : ℝ) • MP + (n : ℝ) • MQ := by
      dsimp only [M₂, MP, MQ]
      rw [numClass_mul (π := π), numClass_mul (π := π), numClass_zpow (π := π),
        numClass_zpow (π := π), numClass_zpow (π := π)]
      have h1 : (-(m : ℤ)) • numClass M_P = -((m : ℝ) • numClass M_P) := by
        ext w
        change ((-(m : ℤ)) • (numClass M_P).val) w = -((m : ℝ) • (numClass M_P).val) w
        simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_neg, Int.cast_natCast]; ring
      have h2 : (r : ℤ) • numClass L = (r : ℝ) • numClass L := by
        ext w
        change ((r : ℤ) • (numClass L).val) w = ((r : ℝ) • (numClass L).val) w
        simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_natCast]
      have h3 : (n : ℤ) • numClass M_Q = (n : ℝ) • numClass M_Q := by
        ext w
        change ((n : ℤ) • (numClass M_Q).val) w = ((n : ℝ) • (numClass M_Q).val) w
        simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_natCast]
      rw [h1, h2, h3, sub_eq_add_neg]
    have hineq := hB_ineq M₂ hM₂_va
    rw [hnum] at hineq
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hB_LL] at hineq
    rw [hB_symm (numClass L) MP, hB_symm (numClass L) MQ, hB_symm MQ MP] at hineq
    have hd : a * ((r : ℝ) * ((r : ℝ) * a - (m : ℝ) * u + (n : ℝ) * v) -
        (m : ℝ) * ((r : ℝ) * u - (m : ℝ) * B MP MP + (n : ℝ) * B MP MQ) +
        (n : ℝ) * ((r : ℝ) * v - (m : ℝ) * B MP MQ + (n : ℝ) * B MQ MQ)) =
        (r : ℝ) * ((r : ℝ) * (a * a) - (m : ℝ) * (a * u) + (n : ℝ) * (a * v)) -
        (m : ℝ) * ((r : ℝ) * (a * u) - (m : ℝ) * (a * B MP MP) + (n : ℝ) * (a * B MP MQ)) +
        (n : ℝ) * ((r : ℝ) * (a * v) - (m : ℝ) * (a * B MP MQ) + (n : ℝ) * (a * B MQ MQ)) := by ring
    change a * ((r : ℝ) * ((r : ℝ) * a - (m : ℝ) * u + (n : ℝ) * v) -
        (m : ℝ) * ((r : ℝ) * u - (m : ℝ) * B MP MP + (n : ℝ) * B MP MQ) +
        (n : ℝ) * ((r : ℝ) * v - (m : ℝ) * B MP MQ + (n : ℝ) * B MQ MQ)) ≤
        ((r : ℝ) * a - (m : ℝ) * u + (n : ℝ) * v) ^ 2 at hineq
    rw [hd, hMP2, hMQ2, hMPQ] at hineq
    dsimp only [A₀, B₀, C₀]
    have hid : (r : ℝ) * ((r : ℝ) * (a * a) - (m : ℝ) * (a * u) + (n : ℝ) * (a * v)) -
        (m : ℝ) * ((r : ℝ) * (a * u) - (m : ℝ) * (u ^ 2 + (a * (k : ℝ) ^ 2 * α + e₁)) +
          (n : ℝ) * (u * v + (a * (k : ℝ) ^ 2 * γ + e₃))) +
        (n : ℝ) * ((r : ℝ) * (a * v) - (m : ℝ) * (u * v + (a * (k : ℝ) ^ 2 * γ + e₃)) +
          (n : ℝ) * (v ^ 2 + (a * (k : ℝ) ^ 2 * β + e₂))) -
        ((r : ℝ) * a - (m : ℝ) * u + (n : ℝ) * v) ^ 2 =
        (m : ℝ) ^ 2 * (a * (k : ℝ) ^ 2 * α + e₁) -
        2 * (m : ℝ) * (n : ℝ) * (a * (k : ℝ) ^ 2 * γ + e₃) +
        (n : ℝ) ^ 2 * (a * (k : ℝ) ^ 2 * β + e₂) := by ring
    linarith only [hineq, hid]
  exact two_sided_quad_contradiction hA0_le hB0_le hΔ0_pos hqf2

/-- The Hodge Index Theorem: on a smooth projective integral surface over an
algebraically closed field, the orthogonal complement of a very ample class
is negative semidefinite with respect to the intersection form. -/
theorem hodge_index (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) {L : X.Line} (hL : L.IsVeryAmple π)
    {x : NOne X} (hx : intersectionBilinear π dim x (numClass L) = 0) :
    intersectionBilinear π dim x x ≤ 0 := by
  classical
  let B := intersectionBilinear π dim
  let a : ℝ := (intersection π dim L L : ℝ)
  have ha_pos : 0 < a := by
    change 0 < (intersection π dim L L : ℝ)
    exact_mod_cast very_ample_intersection_pos π dim hL
  have hL_ne0 : numClass L ≠ 0 := fun h => by
    have h1 := intersectionBilinear_numClass π dim L L
    rw [h] at h1
    simp only [map_zero] at h1
    exact ha_pos.ne' h1.symm
  have hL_amp : L.IsAmple := ample_of_very hL
  by_contra hpos
  push Not at hpos
  have : FiniteDimensional ℝ (NOne X) := nOne_finite π
  have : Nontrivial (NOne X) := ⟨⟨numClass L, 0, hL_ne0⟩⟩
  let n := Module.finrank ℝ (NOne X)
  have hn_pos : 0 < n := Module.finrank_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let i0 : Fin n := ⟨0, hn_pos⟩
  -- Construct a basis `b : Module.Basis (Fin n) ℝ (NOne X)` of very ample classes
  -- with `b i0 = numClass L`.
  let S_va : Set (NOne X) := {w : NOne X | ∃ M : X.Line, M.IsVeryAmple π ∧ w = numClass M}
  have hva_span : Submodule.span ℝ S_va = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hsub : NOne X ≤ (Submodule.span ℝ S_va).map (NOne X).subtype := by
      intro y hy
      refine Submodule.span_induction
        (p := fun v (hv : v ∈ NOne X) => v ∈ (Submodule.span ℝ S_va).map (NOne X).subtype)
        (fun v hv => by
          obtain ⟨N, rfl⟩ := hv
          obtain ⟨m, hm1⟩ := (hL_amp.eventually_isVeryAmple_mul N π).exists
          have hM_va : (L ^ m * N).IsVeryAmple π := by simpa [zpow_natCast] using hm1
          have hM_mem : numClass (L ^ m * N) ∈ Submodule.span ℝ S_va :=
            Submodule.subset_span ⟨L ^ m * N, hM_va, rfl⟩
          have hL_mem : numClass L ∈ Submodule.span ℝ S_va :=
            Submodule.subset_span ⟨L, hL, rfl⟩
          refine ⟨numClass (L ^ m * N) - (m : ℝ) • numClass L,
            Submodule.sub_mem _ hM_mem (Submodule.smul_mem _ _ hL_mem), ?_⟩
          have heq : numClass (L ^ m * N) - (m : ℝ) • numClass L = numClass N := by
            rw [numClass_mul (π := π), ← zpow_natCast, numClass_zpow (π := π)]
            have hzr : ((m : ℕ) : ℤ) • numClass L = (m : ℝ) • numClass L := by
              ext q
              simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul,
                Int.cast_natCast]
            rw [hzr]
            exact add_sub_cancel_left ((m : ℝ) • numClass L) (numClass N)
          rw [heq]
          rfl)
        (Submodule.zero_mem _)
        (fun _ _ _ _ ih₁ ih₂ => Submodule.add_mem _ ih₁ ih₂)
        (fun _ _ _ ih => Submodule.smul_mem _ _ ih)
        hy
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp (hsub z.2)
    exact (Subtype.ext hwz : w = z) ▸ hw
  have hfg_va : (Submodule.span ℝ S_va).FG := by
    rw [hva_span]; exact Module.Finite.fg_top
  obtain ⟨s₀, hs₀_span⟩ := hfg_va
  have hs₀_va : ∀ z : s₀, ∃ F : Finset (NOne X),
      (F : Set (NOne X)) ⊆ S_va ∧ z.1 ∈ Submodule.span ℝ (F : Set (NOne X)) := fun z => by
    have hz : z.1 ∈ Submodule.span ℝ S_va := hs₀_span.symm ▸ Submodule.subset_span z.2
    refine Submodule.span_induction
      (p := fun v (_ : v ∈ Submodule.span ℝ S_va) =>
        ∃ F : Finset (NOne X), (F : Set (NOne X)) ⊆ S_va ∧ v ∈ Submodule.span ℝ (F : Set (NOne X)))
      (fun v hv => ⟨{v}, by simpa using hv, Submodule.subset_span (by simp)⟩)
      ⟨∅, by simp, Submodule.zero_mem _⟩
      (fun _ _ _ _ ⟨F₁, hF₁, hx₁⟩ ⟨F₂, hF₂, hx₂⟩ =>
        ⟨F₁ ∪ F₂, by
            rw [Finset.coe_union]
            exact Set.union_subset hF₁ hF₂,
          Submodule.add_mem _
            (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) hx₁)
            (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) hx₂)⟩)
      (fun c _ _ ⟨F, hF, hx⟩ => ⟨F, hF, Submodule.smul_mem _ c hx⟩)
      hz
  choose F hF_sub hF_mem using hs₀_va
  let s₁ : Finset (NOne X) := insert (numClass L) (Finset.univ.biUnion F)
  have hs₁_va : ∀ z ∈ s₁, ∃ M : X.Line, M.IsVeryAmple π ∧ z = numClass M := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hbu
    · exact ⟨L, hL, rfl⟩
    · obtain ⟨v, _, hvF⟩ := Finset.mem_biUnion.mp hbu
      exact hF_sub v hvF
  have hs₁_span : Submodule.span ℝ (s₁ : Set (NOne X)) = ⊤ := by
    rw [eq_top_iff, ← hva_span, ← hs₀_span]
    intro z hz
    have hsub : Submodule.span ℝ (s₀ : Set (NOne X)) ≤ Submodule.span ℝ (s₁ : Set (NOne X)) := by
      rw [Submodule.span_le]
      intro v hv
      let vs : s₀ := ⟨v, hv⟩
      exact Submodule.span_mono (Finset.coe_subset.mpr fun w hw =>
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨vs, Finset.mem_univ vs, hw⟩))
        (hF_mem vs)
    exact hsub hz
  have hs₁_fin : (s₁ : Set (NOne X)).Finite := s₁.finite_toSet
  have hL_li : LinearIndepOn ℝ id ({numClass L} : Set (NOne X)) := by
    rw [linearIndepOn_iff]
    intro l hl hsum
    ext v
    by_cases hv : v = numClass L
    · subst hv
      have hsingle : Finsupp.linearCombination ℝ id l = l (numClass L) • numClass L := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        by_cases hmem : numClass L ∈ l.support
        · rw [Finset.sum_eq_single (numClass L)]
          · rfl
          · intro b hb hne; exact (hne (Set.mem_singleton_iff.mp (hl hb))).elim
          · intro h; exact (h hmem).elim
        · rw [Finset.sum_eq_zero]
          · rw [Finsupp.notMem_support_iff.mp hmem, zero_smul]
          · intro b hb; exact (hmem (Set.mem_singleton_iff.mp (hl hb) ▸ hb)).elim
      rw [hsingle] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hL_ne0
    · exact Finsupp.notMem_support_iff.mp (fun h => hv (Set.mem_singleton_iff.mp (hl h)))
  obtain ⟨s₁₀, hs₁₀_sub, hs₁₀_L, hs₁₀_span, hs₁₀_li⟩ :=
    exists_linearIndepOn_id_extension hL_li
      (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
  have hs₁₀_fin : s₁₀.Finite := hs₁_fin.subset hs₁₀_sub
  have : Fintype s₁₀ := hs₁₀_fin.fintype
  let s₁_f : Finset (NOne X) := hs₁₀_fin.toFinset
  have hs₁_f_coe : (s₁_f : Set (NOne X)) = s₁₀ := hs₁₀_fin.coe_toFinset
  have hL_in_s₁f : numClass L ∈ s₁_f :=
    hs₁₀_fin.mem_toFinset.mpr (hs₁₀_L (Set.mem_singleton _))
  let s₁' : Finset (NOne X) := s₁_f.erase (numClass L)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent ℝ (s₁' : Set (NOne X))
  have ht_fin : t.Finite := s₁'.finite_toSet.subset ht_sub
  have : Fintype t := ht_fin.fintype
  let t' : Finset (NOne X) := Finset.univ.image (fun w : t => w.1)
  let u : Finset (NOne X) := insert (numClass L) t'
  have hL_not_span_t : numClass L ∉ Submodule.span ℝ t := by
    intro hmem
    have hL_in_span_s₁' : numClass L ∈ Submodule.span ℝ (Set.range (fun w : s₁' => w.1)) := by
      have hr : Set.range (fun w : s₁' => w.1) = (s₁' : Set (NOne X)) := Subtype.range_coe
      rw [hr]
      exact ht_span.symm ▸ hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hL_in_span_s₁'
    have hLi_f := Fintype.linearIndependent_iff.mp hs₁₀_li
    let zL : s₁₀ := ⟨numClass L, hs₁₀_fin.mem_toFinset.mp hL_in_s₁f⟩
    let emb : s₁' → s₁₀ := fun w => ⟨w.1, hs₁₀_fin.mem_toFinset.mp (Finset.mem_of_mem_erase w.2)⟩
    have hemb_inj : Function.Injective emb := fun w₁ w₂ h =>
      Subtype.ext (congrArg (Subtype.val : s₁₀ → NOne X) h)
    let g₀ : s₁₀ → ℝ := fun z =>
      if z.1 = numClass L then -1
      else if hz : z.1 ∈ s₁' then c ⟨z.1, hz⟩ else 0
    have hsum0 : ∑ z : s₁₀, g₀ z • z.1 = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zL)]
      have hzL : g₀ zL • zL.1 = -numClass L := by
        have hzL0 : g₀ zL = -1 := by simp [g₀, zL]
        rw [hzL0]
        exact neg_one_smul ℝ (numClass L)
      rw [hzL]
      have hsum_erase : ∑ z ∈ Finset.univ.erase zL, g₀ z • z.1 = ∑ w : s₁', c w • w.1 := by
        have himg : Finset.univ.image emb ⊆ Finset.univ.erase zL := by
          intro z hz
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_erase.mpr
            ⟨fun e => (Finset.mem_erase.mp w.2).1 (congrArg Subtype.val e), Finset.mem_univ _⟩
        rw [← Finset.sum_subset himg]
        · rw [Finset.sum_image (fun w₁ _ w₂ _ h => hemb_inj h)]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hne : w.1 ≠ numClass L := (Finset.mem_erase.mp w.2).1
          have hw_mem : w.1 ∈ s₁' := w.2
          have hgw : g₀ (emb w) = c w := by
            dsimp only [g₀, emb]
            simp only [hne, ite_false, hw_mem, dite_true]
          rw [hgw]
        · intro z hz hnt
          have hne : z.1 ≠ numClass L := fun e => (Finset.mem_erase.mp hz).1 (Subtype.ext e)
          have hnot : z.1 ∉ s₁' := fun hmem =>
            hnt (Finset.mem_image.mpr ⟨⟨z.1, hmem⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          simp [g₀, hne, hnot]
      rw [hsum_erase]
      have hc' : numClass L = ∑ w : s₁', c w • w.1 := hc.symm
      rw [← hc', neg_add_cancel]
    have h0 := hLi_f g₀ hsum0 zL
    simp [g₀, zL] at h0
  have hu_li : LinearIndependent ℝ ((↑) : u → NOne X) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let g' : NOne X → ℝ := fun z => if hz : z ∈ u then g ⟨z, hz⟩ else 0
    let e_t : t → u := fun w => ⟨w.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ w))⟩
    have hw_inj : Set.InjOn (fun w : t => w.1) ((Finset.univ : Finset t) : Set t) :=
      fun _ _ _ _ h => Subtype.ext h
    have hnum_not_t' : numClass L ∉ t' := by
      intro hmem
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
      exact (Finset.mem_erase.mp (ht_sub w.2)).1 hw
    have herase : u.erase (numClass L) = t' := by
      ext z
      simp only [u, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun h => ⟨fun e => hnum_not_t' (e ▸ h), Or.inr h⟩⟩
    have hsum_u : g ⟨numClass L, Finset.mem_insert_self _ _⟩ • numClass L +
        ∑ w : t, g (e_t w) • w.1 = 0 := by
      have h1 : ∑ z ∈ u, g' z • z =
          g ⟨numClass L, Finset.mem_insert_self _ _⟩ • numClass L + ∑ w : t, g (e_t w) • w.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), herase, Finset.sum_image hw_inj]
        congr 1
        · have hmem : numClass L ∈ u := Finset.mem_insert_self _ _
          dsimp only [g']
          simp only [hmem, dite_true]
        · refine Finset.sum_congr rfl fun w hw => ?_
          have hmemu : w.1 ∈ u := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw)
          dsimp only [g', e_t]
          simp only [hmemu, dite_true]
      rw [← h1, ← Finset.sum_coe_sort u (fun z => g' z • z)]
      refine (Finset.sum_congr rfl fun z _ => ?_).trans hg
      have hz : z.1 ∈ u := z.2
      dsimp only [g']
      simp only [hz, dite_true]
    have hg_L : g ⟨numClass L, Finset.mem_insert_self _ _⟩ = 0 := by
      by_contra hne
      have hmem : numClass L ∈ Submodule.span ℝ t := by
        have heq : numClass L = ∑ w : t, (-(g (e_t w) / g ⟨numClass L, Finset.mem_insert_self _ _⟩)) • w.1 := by
          have h0 : g ⟨numClass L, Finset.mem_insert_self _ _⟩ • numClass L =
              ∑ w : t, (-g (e_t w)) • w.1 := by
            calc g ⟨numClass L, Finset.mem_insert_self _ _⟩ • numClass L
                = -(∑ w : t, g (e_t w) • w.1) := eq_neg_of_add_eq_zero_left hsum_u
              _ = ∑ w : t, -(g (e_t w) • w.1) :=
                  by symm; exact Finset.sum_neg_distrib (fun w : t => g (e_t w) • w.1)
              _ = ∑ w : t, (-g (e_t w)) • w.1 :=
                  Finset.sum_congr rfl fun w _ => (neg_smul (g (e_t w)) w.1).symm
          have h0' := congrArg ((g ⟨numClass L, Finset.mem_insert_self _ _⟩)⁻¹ • ·) h0
          simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, Finset.smul_sum] at h0'
          refine h0'.trans (Finset.sum_congr rfl fun w _ => ?_)
          congr 1
          rw [div_eq_mul_inv]
          ring
        rw [heq]
        exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span w.2)
      exact hL_not_span_t hmem
    have hg_t : ∀ w : t, g (e_t w) = 0 := by
      have hsum_t : ∑ w : t, g (e_t w) • w.1 = 0 := by
        rw [hg_L, zero_smul, zero_add] at hsum_u
        exact hsum_u
      exact (Fintype.linearIndependent_iff.mp ht_li) _ hsum_t
    have hg_ne : ∀ z : u, z.1 ≠ numClass L → g z = 0 := by
      intro z hz
      obtain ⟨wt, _, hz_eq⟩ :=
        Finset.mem_image.mp ((Finset.mem_insert.mp z.2).resolve_left hz)
      have h0 := hg_t wt
      have hze : e_t wt = z := Subtype.ext hz_eq
      rwa [hze] at h0
    intro z
    by_cases hz : z.1 = numClass L
    · have hze : z = ⟨numClass L, Finset.mem_insert_self _ _⟩ := Subtype.ext hz
      rw [hze]; exact hg_L
    · exact hg_ne z hz
  have hu_span : Submodule.span ℝ (u : Set (NOne X)) = ⊤ := by
    rw [eq_top_iff, ← hs₁_span]
    have hs₁₀_le_u : Submodule.span ℝ s₁₀ ≤ Submodule.span ℝ (u : Set (NOne X)) := by
      rw [Submodule.span_le]
      intro w hw
      by_cases hwL : w = numClass L
      · subst hwL; exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      · have hw_f : w ∈ s₁_f := hs₁₀_fin.mem_toFinset.mpr hw
        have hw' : w ∈ s₁' := Finset.mem_erase.mpr ⟨hwL, hw_f⟩
        have hwt : w ∈ Submodule.span ℝ t := by
          rw [ht_span]
          exact Submodule.subset_span (show w ∈ (s₁' : Set (NOne X)) from hw')
        have ht_le_u : Submodule.span ℝ t ≤ Submodule.span ℝ (u : Set (NOne X)) := by
          rw [Submodule.span_le]
          intro y hy
          exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩)))
        exact ht_le_u hwt
    exact (Submodule.span_le.mpr fun w hw => hs₁₀_span hw).trans hs₁₀_le_u
  let b₀ : Module.Basis u ℝ (NOne X) := Module.Basis.mk hu_li (by
    rw [Subtype.range_coe_subtype]; exact hu_span.ge)
  have hu_card : Fintype.card u = n := by
    rw [← Module.finrank_eq_card_basis b₀]
  let e₀ : Fin n ≃ u := (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hu_card])).symm
  let i0' : Fin n := e₀.symm ⟨numClass L, Finset.mem_insert_self _ _⟩
  let eIdx : Fin n ≃ u := (Equiv.swap i0' i0).trans e₀
  let b : Module.Basis (Fin n) ℝ (NOne X) := b₀.reindex eIdx.symm
  have hb0 : b i0 = numClass L := by
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]
    have h1 : eIdx i0 = ⟨numClass L, Finset.mem_insert_self _ _⟩ := by
      dsimp only [eIdx, i0']
      rw [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.apply_symm_apply]
    rw [h1]
    simp [b₀]
  have hb_va : ∀ i : Fin n, ∃ M : X.Line, M.IsVeryAmple π ∧ b i = numClass M := fun i => by
    have hmem : (b i) ∈ s₁ := by
      simp only [b, Module.Basis.reindex_apply, b₀, Module.Basis.mk_apply]
      change (eIdx i).1 ∈ s₁
      rcases Finset.mem_insert.mp (eIdx i).2 with hL' | ht'
      · rw [hL']; exact Finset.mem_insert_self _ _
      · obtain ⟨wt, _, hwt⟩ := Finset.mem_image.mp ht'
        rw [← hwt]
        exact Finset.mem_coe.mp (hs₁₀_sub (hs₁_f_coe ▸ Finset.mem_coe.mpr (Finset.mem_of_mem_erase (ht_sub wt.2))))
    exact hs₁_va (b i) hmem
  choose A hA_va hA_eq using hb_va
  have hA0 : numClass (A i0) = numClass L := (hA_eq i0).symm.trans hb0
  let ξ : Fin n → ℝ := fun i => b.repr x i
  have hx_sum : x = ∑ i : Fin n, ξ i • numClass (A i) := by
    have hb : ∀ i : Fin n, numClass (A i) = b i := fun i => (hA_eq i).symm
    have hsum : ∑ i : Fin n, ξ i • numClass (A i) = ∑ i : Fin n, ξ i • b i :=
      Finset.sum_congr rfl fun i _ => by rw [hb i]
    rw [hsum]
    exact (b.sum_repr x).symm
  have hB_ineq : ∀ M : X.Line, M.IsVeryAmple π →
      a * B (numClass M) (numClass M) ≤ (B (numClass M) (numClass L)) ^ 2 := fun M hM => by
    have h := hodge_ineq_veryAmple π dim hL hM
    rw [intersectionBilinear_symm π dim (numClass M) (numClass L)]
    simpa only [B, a, intersectionBilinear_numClass] using h
  exact hodge_pq_contradiction π dim i0 hL ha_pos
    (fun u v => intersectionBilinear_symm π dim u v)
    (intersectionBilinear_numClass π dim L L)
    hB_ineq A hA_va hA0 ξ hx_sum.symm hpos hx

/-- Pairwise disjoint prime curves with negative self-intersection are linearly independent
in `NOne X`, giving the `finrank` lower bound. -/
theorem finrank_lt_of_disjoint_negative (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) {n : ℕ} (c : Fin n → X)
    (hc : ∀ i, Order.height (c i) = 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (closure {c i}) (closure {c j}))
    (hneg : ∀ i, intersection π dim (primeLine (c i)) (primeLine (c i)) < 0) :
    n ≤ Module.finrank ℝ (NOne X) := by
  have := IsProjective.isProper π
  have hrank := rank_two π dim
  have horth : ∀ i j : Fin n, i ≠ j →
      intersectionBilinear π dim (numClass (primeLine (c i))) (numClass (primeLine (c j))) = 0 := by
    intro i j hij
    rw [intersectionBilinear_numClass, intersection_comm, intersection_prime π dim (hc j)]
    have hne : c i ≠ c j := fun heq =>
      False.elim (by
        have h1 : c i ∈ closure ({c i} : Set X) := subset_closure rfl
        have h2 : c i ∈ closure ({c j} : Set X) := heq ▸ subset_closure rfl
        exact (hdisj i j hij).le_bot ⟨h1, h2⟩)
    have ht : (primeLine (c i)).Reg (primeEquation (c i)) :=
      (prime_curve_cut π dim (c i) (hc i)).reg
    have hunit : IsUnit ((incl (c j)).rawMap (primeEquation (c i)) (genericPoint (locus (c j)))) := by
      apply ((incl (c j)).isUnit_rawMap _ _).mpr
      rw [locus_generic, prime_equation_unit hrank (hc i)]
      exact fun hmem => hne (prime_eq_of_mem (hc i) (hc j) hmem).symm
    have hn : (incl (c j)).rawMap (primeEquation (c i)) ≠ 0 :=
      fun e => hunit.ne_zero (congrFun e _)
    have := IsProjective.of_isClosedImmersion (incl (c j))
    have := IsProjective.comp (incl (c j)) π
    have hf := finiteZeros (incl (c j) ≫ π) (locus_dim (c j) (hc j)).le (ht.pull (incl (c j))) hn
    rw [weight, degree_eq_zeros (incl (c j) ≫ π) (locus_dim (c j) (hc j))
      (ht.pull (incl (c j))) hn]
    have hfin0 : (∑ᶠ v : locus (c j),
        (Module.length ((locus (c j)).Os v)
          ((locus (c j)).Os v ⧸ Ideal.span {(incl (c j)).rawMap (primeEquation (c i)) v})).toNat) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
      have h0 : vanishing ((incl (c j)).rawMap (primeEquation (c i))) v = 0 := by
        rw [vanishing_eq_zero, (incl (c j)).isUnit_rawMap, prime_equation_unit hrank (hc i)]
        intro hmem
        have hv : incl (c j) v ∈ closure {c j} := by
          rw [← locus_range (c j)]
          exact Set.mem_range_self v
        exact (hdisj i j hij).le_bot ⟨hmem, hv⟩
      change (vanishing ((incl (c j)).rawMap (primeEquation (c i))) v).toNat = 0
      rw [h0]; rfl
    unfold zeros
    rw [hfin0]
    exact Nat.cast_zero
  have hli : LinearIndependent ℝ (fun i : Fin n => numClass (primeLine (c i))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hpair := congrArg (intersectionBilinear π dim (numClass (primeLine (c i)))) hg
    rw [map_sum, map_zero] at hpair
    simp only [map_smul, smul_eq_mul] at hpair
    rw [Finset.sum_eq_single i] at hpair
    · have hlt : intersectionBilinear π dim (numClass (primeLine (c i)))
          (numClass (primeLine (c i))) < 0 := by
        rw [intersectionBilinear_numClass]
        exact_mod_cast hneg i
      exact (mul_eq_zero.mp hpair).resolve_right hlt.ne
    · intro j _ hji
      rw [horth i j hji.symm, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have : FiniteDimensional ℝ (NOne X) := nOne_finite π
  simpa using hli.fintype_card_le_finrank

end HodgeIndexTheorem

/-- Public re-export of `numClass` in `DML.HodgeIndex` for downstream callers. -/
public abbrev numClass := @OAI.NumberTheory.Vojta.Geometry.numClass

end DML.HodgeIndex
