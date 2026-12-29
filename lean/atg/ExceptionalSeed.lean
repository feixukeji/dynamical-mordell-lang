module

public import PlaneMapAlternative
public import DivisorialEigen

/-! Express the divisorial case using the two parameters before the
last blowup. The input does not include a proximity matrix, numerical
weights or any intersection bounds. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}

theorem divisorial_chart_path [CharZero K] [IsAlgClosed K] {x y a b : F}
    (E : DivisorChart K V x y) (path : ChartPath K x y a b) (φ : F →ₐ[K] F)
    {d : ℕ} (hd : 1 < d) (he : ∀ q, V (φ q) = d • V q)
    (P : Fin 2 → Poly K) (Q : Poly K) (hP : ∀ i, (P i).totalDegree ≤ d)
    (hQ : Q.totalDegree ≤ d) (h₀ : constantCoeff Q ≠ 0)
    (hφ : ∀ i, φ (![a,b] i) = aeval ![a,b] (P i) / aeval ![a,b] Q) :
    CurveOrPencil K φ ![a,b] Q d := by
  have hx : V x = 1 := by
    have h : V (x/y * y) = 1 := by rw [V.map_mul,E.parameter_value,E.hy,zero_add]
    rwa [div_mul_cancel₀ _ E.parameter_ne] at h
  have ht : PointTower K V (x/y) y (x/y - algebraMap K F 0) y 0 0 := by
    simpa using (PointTower.stop (K := K) (V := V) (r := x/y) (t := y))
  have h := PointTower.of_right_chart V (0 : K) (Nat.one_pos)
    (by simpa using E.hy : V y = ↑((1:ℕ):ℤ)) E.parameter_ne ht
  obtain ⟨ha,hb,_,_,T⟩ := path.prepend E h (by rw [hx]; decide) (by rw [E.hy]; decide)
  exact divisorial_alternative E T hd he ha hb P Q hP hQ h₀ hφ

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry

theorem pullback_alternative {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    {a b : X.Fn} {d : ℕ} (hd : 1 < d) (P : Fin 2 → Poly K) (Q : Poly K)
    (hP : ∀ i, (P i).totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) (h₀ : constantCoeff Q ≠ 0) :
    letI := π.spFn.toAlgebra
    let φ : X.Fn →ₐ[K] X.Fn := ⟨f.mapFn,fun c => by
      change f.mapFn (π.spFn c) = π.spFn c
      rw [← f.spFn_comp,hf]⟩
    (∀ i, f.mapFn (![a,b] i) = aeval ![a,b] (P i) / aeval ![a,b] Q) →
    ((∃ (W : AddValuation X.Fn (WithTop ℤ)) (x y : X.Fn),
        DivisorChart K W x y ∧ ChartPath K x y a b ∧
        ∀ r, W (f.mapFn r) = d • W r) ∨
      ∃ (v : AddValuation X.Fn (WithTop ℝ)) (z : Fin 2 → X.Fn) (α γ : ℝ),
        IntermediateField.adjoin K ({z 0,z 1} : Set X.Fn) = ⊤ ∧
        ChartPath K (z 0) (z 1) a b ∧ TrivialOn K v ∧ 0 < α ∧ 0 < γ ∧
        Irrational (α/γ) ∧ v (z 0) = ↑α ∧ v (z 1) = ↑γ ∧
        ∀ i, v (f.mapFn (z i)) = d • v (z i)) →
    CurveOrPencil K φ ![a,b] Q d := by
  let := π.spFn.toAlgebra
  intro φ hφ input
  rcases input with ⟨W,x,y,E,h,he⟩|⟨v,z,α,γ,hz,h,hv,hα,hγ,hi,h₀',h₁,he⟩
  · exact divisorial_chart_path E h φ hd he P Q hP hQ h₀ hφ
  · exact irrational_alternative z hz h φ hd P Q hP hQ h₀ hφ v hv hα hγ hi h₀' h₁ he

end DML.Eigen
