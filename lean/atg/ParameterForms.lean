module

public import ParameterBase
public import AxisGeneration
public import BinaryPullback

/-! A rational parameter is a quotient of homogeneous forms of one
degree. A commuting rational function gives a cross-product identity
of forms, initially without a degree comparison. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ}
    {p : space K} {u : Axes K}

structure FormPair (r : (space K).Fn) where
  n : ℕ
  A : Form K
  B : Form K
  ha : A.IsHomogeneous n
  hb : B.IsHomogeneous n
  ha₀ : A ≠ 0
  hb₀ : B ≠ 0
  ratio : r = formValue K A / formValue K B

theorem Parameter.forms [IsAlgClosed K] [CharZero K] (t : Parameter f) (hc : u.Centered p) :
    Nonempty (FormPair t.r) := by
  obtain ⟨P,Q,he⟩ := DML.Eigen.rational_expression u.coords u.coords_adjoin t.r
  have hP : aeval u.coords P ≠ 0 := fun h => t.nonzero (by rw [he,h,zero_div])
  have hQ : aeval u.coords Q ≠ 0 := fun h => t.nonzero (by rw [he,h,div_zero])
  let n := max P.totalDegree Q.totalDegree
  have hpn : P.totalDegree ≤ n := le_max_left ..
  have hqn : Q.totalDegree ≤ n := le_max_right ..
  have a : formValue K (u.homogenize P n) = _ := lift_value hc P hpn
  have b : formValue K (u.homogenize Q n) = _ := lift_value hc Q hqn
  have hu := pow_ne_zero n hc.gen_ne
  refine ⟨⟨n,_,_,u.homogenize_degree P hpn,u.homogenize_degree Q hqn,?_,?_,?_⟩⟩
  · intro h
    rw [h,map_zero] at a
    exact mul_ne_zero hu hP a.symm
  · intro h
    rw [h,map_zero] at b
    exact mul_ne_zero hu hQ b.symm
  · rw [a,b,mul_div_mul_left _ _ hu,he]

abbrev formEval (K : Type) [Field K] : Form K →ₐ[K] (space K).Fn :=
  ⟨formValue K,formValue_C⟩

namespace FormPair
variable {r : (space K).Fn} (w : FormPair r)
    [IsAlgClosed K] [CharZero K]

theorem binary_value (P : Polynomial K) (e : ℕ) (he : P.natDegree ≤ e) :
    formValue K (binaryEval P e w.A w.B) =
      (formValue K w.B)^e * Polynomial.aeval r P := by
  have h : formValue K (binaryEval P e w.A w.B) =
      binaryEval P e (formValue K w.A) (formValue K w.B) :=
    binaryEval_map (formEval K) P e w.A w.B
  rw [h,binaryEval_field P e he _ _ (formValue_ne w.hb w.hb₀),← w.ratio]

theorem transformed_ne (g : PlaneForms f d) (hf : f ≫ base K = base K)
    {A : Form K} {n : ℕ} (ha : A.IsHomogeneous n) (ha₀ : A ≠ 0) : g.subst A ≠ 0 := by
  have h := g.pull_value hf ha
  have hv : fieldPull f hf (formValue K A) ≠ 0 :=
    (map_ne_zero_iff _ (fieldPull f hf).injective).mpr (formValue_ne ha ha₀)
  intro hz
  rw [hz,map_zero] at h
  exact mul_ne_zero (pow_ne_zero n g.unit_ne) hv h.symm

omit [IsAlgClosed K] [CharZero K] in
theorem pull_ratio (g : PlaneForms f d) (hf : f ≫ base K = base K) :
    f.mapFn r = formValue K (g.subst w.A) / formValue K (g.subst w.B) := by
  rw [g.pull_value hf w.ha,g.pull_value hf w.hb,
    mul_div_mul_left _ _ (pow_ne_zero w.n g.unit_ne),← map_div₀,← w.ratio]
  rfl

end FormPair

theorem parameter_cross [IsAlgClosed K] [CharZero K]
    (t : Parameter f) (w : FormPair t.r) (g : PlaneForms f d) (hf : f ≫ base K = base K)
    {P Q : Polynomial K} (he : f.mapFn t.r = Polynomial.aeval t.r P / Polynomial.aeval t.r Q)
    (hq : Q ≠ 0) (e : ℕ) (hP : P.natDegree ≤ e) (hQ : Q.natDegree ≤ e) :
    g.subst w.A * binaryEval Q e w.A w.B =
      g.subst w.B * binaryEval P e w.A w.B := by
  have h₁ := g.subst_degree w.ha
  have h₂ := g.subst_degree w.hb
  apply formValue_injective (h₁.mul (binaryEval_homogeneous Q e w.n _ _ w.ha w.hb))
    (h₂.mul (binaryEval_homogeneous P e w.n _ _ w.ha w.hb))
  have hn := formValue_ne h₂ (FormPair.transformed_ne g hf w.hb w.hb₀)
  rw [w.pull_ratio g hf] at he
  have eq := (div_eq_div_iff hn (t.eval_ne hq)).mp he
  rw [map_mul,map_mul,w.binary_value _ _ hQ,w.binary_value _ _ hP]
  linear_combination (formValue K w.B)^e * eq

end DML.ProjectivePlane
