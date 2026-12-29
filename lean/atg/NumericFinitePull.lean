import NumericFiniteness
import CurvePositivity
import PrimeCurve

noncomputable section
namespace DML.Numeric
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

theorem curve_degree_zpow {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K)
    [IsProjective π] (hd : topologicalKrullDim X = 1) (L : X.Line) (n : ℤ) :
    degree (L ^ n) = n * degree L := by
  have h1 : degree (1 : X.Line) = 0 := by
    have hh := degree_mul π hd (1 : X.Line) 1
    rw [one_mul] at hh
    omega
  induction n using Int.induction_on with
  | zero => simp [h1]
  | succ n ih =>
    rw [zpow_add, zpow_one, degree_mul π hd, ih]
    ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, ← div_eq_mul_inv, degree_div π hd, ih]
    ring

/-- The degree functional on a curve after dominant pullback is a
positive rational multiple of the original degree. -/
theorem curve_pull_proportional {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) [IsProjective π] (dx : topologicalKrullDim X = 1)
    (q : Y ⟶ Sp K) [IsProjective q] (dy : topologicalKrullDim Y = 1)
    (u : Y ⟶ X) [IsFinite u] [IsDominant u] (A : X.Line) (ha : A.IsAmple) :
    0 < degree (u.lineMap A) ∧
      ∀ L : X.Line, degree (u.lineMap L) * degree A = degree (u.lineMap A) * degree L := by
  have : IsAffineHom u := inferInstance
  have ample_pos {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
      (ρ : Z ⟶ Sp K) [IsProjective ρ] (dz : topologicalKrullDim Z = 1)
      (L : Z.Line) (hL : L.IsAmple) : 0 < degree L := by
    have := IsProjective.isProper ρ
    obtain ⟨n,hn,hn'⟩ := hL.exists_isVeryAmple ρ
    have hh := degree_pos ρ dz hn'
    rw [Numeric.power_degree ρ dz] at hh
    exact pos_of_mul_pos_right hh (Int.natCast_nonneg _)
  have hA := ample_pos π dx A ha
  have hUA : 0 < degree (u.lineMap A) := ample_pos q dy _ (ha.pull_affine u)
  refine ⟨hUA, fun L => ?_⟩
  let M := L ^ (degree A) / A ^ (degree L)
  have hM : degree M = 0 := by
    dsimp [M]
    rw [degree_div π dx, curve_degree_zpow π dx, curve_degree_zpow π dx]
    ring
  have hM' : degree (u.lineMap M) = 0 := by
    have h1 : degree (1 : X.Line) = 0 := by
      have h := degree_mul π dx (1 : X.Line) 1
      rw [one_mul] at h
      omega
    have h2 : degree (1 : Y.Line) = 0 := by
      have h := degree_mul q dy (1 : Y.Line) 1
      rw [one_mul] at h
      omega
    have h₁ := pull_degree_le π dx q dy u (L := M) (M := 1) (by rw [hM,h1])
    have h₂ := pull_degree_le π dx q dy u (L := 1) (M := M) (by rw [hM,h1])
    rw [map_one,h2] at h₁ h₂
    omega
  dsimp [M] at hM'
  rw [map_div, map_zpow, map_zpow, degree_div q dy,
    curve_degree_zpow q dy, curve_degree_zpow q dy] at hM'
  linarith

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem weight_pull_proportional {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (_hf : f ≫ π = π)
    {x : X} (hx : Order.height x = 1) (H : X.Line) (hH : H.IsAmple) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ L : X.Line,
      (weight (f.lineMap L) x : ℝ) = γ * (weight L (f x) : ℝ) := by
  classical
  have := IsProjective.isProper π
  have hy : Order.height (f x) = 1 := (height_image π f x).trans hx
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.of_isClosedImmersion (incl (f x))
  have := IsProjective.comp (incl x) π
  have := IsProjective.comp (incl (f x)) π
  obtain ⟨u,hfin,hdom,hu⟩ := between x f
  have := hfin
  have := hdom
  have he (L : X.Line) : weight (f.lineMap L) x =
      degree (u.lineMap ((incl (f x)).lineMap L)) := by
    unfold weight
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, ← hu,
      Scheme.Hom.comp_lineMap]
    rfl
  obtain ⟨hpos,hprop⟩ := curve_pull_proportional
    (incl (f x) ≫ π) (locus_dim (f x) hy) (incl x ≫ π) (locus_dim x hx)
    u ((incl (f x)).lineMap H) (hH.pull_affine _)
  have hden := weight_pos (f x) π hy hH
  refine ⟨(weight (f.lineMap H) x : ℝ) / (weight H (f x) : ℝ), ?_, ?_⟩
  · apply div_pos
    · rw [he]
      exact_mod_cast hpos
    · exact_mod_cast hden
  intro L
  have hh := hprop ((incl (f x)).lineMap L)
  rw [← he L, ← he H] at hh
  change weight (f.lineMap L) x * weight H (f x) =
    weight (f.lineMap H) x * weight L (f x) at hh
  have hh' : (weight (f.lineMap L) x : ℝ) * (weight H (f x) : ℝ) =
      (weight (f.lineMap H) x : ℝ) * (weight L (f x) : ℝ) := by exact_mod_cast hh
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff (by exact_mod_cast hden.ne')).mpr hh'

/-- Height-one points of the ambient scheme. -/
abbrev PrimePoint (X : Scheme.{0}) := {x : X // Order.height x = 1}

def primeDegree {X : Scheme.{0}} (L : X.Line) (x : PrimePoint X) : ℝ :=
  (weight L x.val : ℝ)

/-- Numerical classes tested on reduced prime curves. -/
def PrimeNOne (X : Scheme.{0}) : Submodule ℝ (PrimePoint X → ℝ) :=
  Submodule.span ℝ (Set.range (primeDegree (X := X)))

private def primeTest {X : Scheme.{0}} (x : PrimePoint X) : Test X :=
  ⟨locus x.val, inferInstance, locus_dim x.val x.property, incl x.val, inferInstance⟩

private def primeRestrict (X : Scheme.{0}) : NOne X →ₗ[ℝ] (PrimePoint X → ℝ) :=
  LinearMap.pi fun x => (LinearMap.proj (primeTest x)).comp (NOne X).subtype

private theorem restrict_class {X : Scheme.{0}} (L : X.Line) :
    primeRestrict X (numClass L) = primeDegree L := rfl

theorem primeNOne_finite {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] :
    FiniteDimensional ℝ (PrimeNOne X) := by
  have := nOne_finite π
  have := (primeRestrict X).finiteDimensional_range
  apply Submodule.finiteDimensional_of_le (S₂ := (primeRestrict X).range)
  apply Submodule.span_le.mpr
  rintro _ ⟨L,rfl⟩
  exact ⟨numClass L, restrict_class L⟩

def primeNext {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [LocallyOfFiniteType π] (f : X ⟶ X) [IsFinite f]
    (x : PrimePoint X) : PrimePoint X :=
  ⟨f x.val, (height_image π f x.val).trans x.property⟩

private noncomputable def primeScale {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (H : X.Line) (hH : H.IsAmple) (x : PrimePoint X) : ℝ :=
  (weight_pull_proportional π f hf x.property H hH).choose

private theorem primeScale_spec {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (H : X.Line) (hH : H.IsAmple) (x : PrimePoint X) :
    0 < primeScale π f hf H hH x ∧ ∀ L : X.Line,
      (weight (f.lineMap L) x.val : ℝ) =
        primeScale π f hf H hH x * (weight L (f x.val) : ℝ) :=
  (weight_pull_proportional π f hf x.property H hH).choose_spec

private def primeAmbientPull {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (H : X.Line) (hH : H.IsAmple) : (PrimePoint X → ℝ) →ₗ[ℝ] (PrimePoint X → ℝ) := by
  have := IsProjective.isProper π
  have : LocallyOfFiniteType π := inferInstance
  exact
    { toFun := fun v x => primeScale π f hf H hH x * v (primeNext π f x)
      map_add' := fun v w => by ext x; exact mul_add _ _ _
      map_smul' := fun r v => by ext x; change _ * (r * _) = r * (_ * _); ring }

private theorem ambient_class {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (H : X.Line) (hH : H.IsAmple) (L : X.Line) :
    primeAmbientPull π f hf H hH (primeDegree L) = primeDegree (f.lineMap L) := by
  funext x
  exact ((primeScale_spec π f hf H hH x).2 L).symm

noncomputable def primePull {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (H : X.Line) (hH : H.IsAmple) : PrimeNOne X →ₗ[ℝ] PrimeNOne X := by
  let F := primeAmbientPull π f hf H hH
  have h : PrimeNOne X ≤ (PrimeNOne X).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨L,rfl⟩
    change F (primeDegree L) ∈ PrimeNOne X
    rw [ambient_class]
    exact Submodule.subset_span (Set.mem_range_self _)
  exact (F.comp (PrimeNOne X).subtype).codRestrict (PrimeNOne X) (fun v => h v.property)

theorem primePull_apply {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (H : X.Line) (hH : H.IsAmple) (x : PrimePoint X) :
    let _ := (IsProjective.isProper π)
    ∃ γ : ℝ, 0 < γ ∧ ∀ v : PrimeNOne X,
      (primePull π f hf H hH v).val x = γ * v.val (primeNext π f x) := by
  exact ⟨primeScale π f hf H hH x, (primeScale_spec π f hf H hH x).1, fun _ => rfl⟩

def primeClass {X : Scheme.{0}} (L : X.Line) : PrimeNOne X :=
  ⟨primeDegree L, Submodule.subset_span (Set.mem_range_self L)⟩

theorem primePull_class {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (H : X.Line) (hH : H.IsAmple) (L : X.Line) :
    primePull π f hf H hH (primeClass L) = primeClass (f.lineMap L) := by
  apply Subtype.ext
  exact ambient_class π f hf H hH L

theorem primePull_injective {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (H : X.Line) (hH : H.IsAmple) : Function.Injective (primePull π f hf H hH) := by
  classical
  have := IsProjective.isProper π
  have := IsProjective.isProper π
  have : LocallyOfFiniteType π := inferInstance
  have hsur : Function.Surjective f := range_eq_univ.mp
    (f.isClosedMap.isClosed_range.closure_eq.symm.trans f.denseRange.closure_range)
  intro v w he
  apply Subtype.ext
  funext y
  obtain ⟨x,hx⟩ := hsur y.val
  let x' : PrimePoint X := ⟨x, (height_image π f x).symm.trans (hx ▸ y.property)⟩
  have hh := congrArg (fun z : PrimeNOne X => z.val x') he
  change primeScale π f hf H hH x' * v.val (primeNext π f x') =
    primeScale π f hf H hH x' * w.val (primeNext π f x') at hh
  have heq : primeNext π f x' = y := Subtype.ext hx
  rw [heq] at hh
  exact mul_left_cancel₀ (primeScale_spec π f hf H hH x').1.ne' hh

theorem primePull_surjective {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (H : X.Line) (hH : H.IsAmple) : Function.Surjective (primePull π f hf H hH) := by
  have := primeNOne_finite π
  exact LinearMap.surjective_of_injective (primePull_injective π f hf H hH)

noncomputable def primePullEquiv {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (H : X.Line) (hH : H.IsAmple) : PrimeNOne X ≃ₗ[ℝ] PrimeNOne X :=
  LinearEquiv.ofBijective _ ⟨primePull_injective π f hf H hH, primePull_surjective π f hf H hH⟩

end DML.Numeric
