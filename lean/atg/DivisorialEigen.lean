module

public import ExceptionalLocalization
public import PlaneGeometry

/-! A version for the function field of the actual variety. The
result includes a height-one prime with local ring equal, as a
subring of the function field, to the valuation ring. -/
@[expose] public noncomputable section
namespace DML.Eigen
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) (f : X ⟶ X)
    [IsDominant f] (hf : f ≫ π = π)

include hf in
theorem divisorial_eigen (z : Fin 2 → X.Fn) {d : ℕ} (hd : 0 < d)
    (v : AddValuation X.Fn (WithTop ℝ))
    (hv : ∀ c : K, c ≠ 0 → v (π.spFn c) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hi : Irrational (a/b))
    (hz₀ : v (z 0) = ↑a) (hz₁ : v (z 1) = ↑b)
    (he : ∀ i, v (f.mapFn (z i)) = d • v (z i)) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin K ({z 0,z 1} : Set X.Fn) = ⊤ →
    ∃ (W : AddValuation X.Fn (WithTop ℤ)) (m n : ℕ), 0 < m ∧ 0 < n ∧ m.Coprime n ∧
      W (z 0) = ↑(m:ℤ) ∧ W (z 1) = ↑(n:ℤ) ∧
      (∀ c : K, c ≠ 0 → W (π.spFn c) = 0) ∧
      (∀ r : X.Fn, W (f.mapFn r) = d • W r) ∧
      ∃ x y : X.Fn, BlowPath W (z 0,z 1) (x,y) ∧ W x = 1 ∧ W y = 1 ∧
        IntermediateField.adjoin K ({x,y} : Set X.Fn) = ⊤ ∧
        (exceptionalPrime K).IsPrime ∧ (exceptionalPrime K).height = 1 ∧
        (∀ Q : Polynomial (Polynomial K), Q ≠ 0 →
          W (evaluateChart (x/y) y Q) = ↑(Q.natTrailingDegree : ℤ)) ∧
        ∃ j : ExceptionalLocal K →+* X.Fn, Injective j ∧
          (∀ Q : Polynomial (Polynomial K), j (algebraMap _ (ExceptionalLocal K) Q) =
            evaluateChart (x/y) y Q) ∧ ∀ r, 0 ≤ W r ↔ r ∈ range j := by
  let := π.spFn.toAlgebra
  intro gen
  let φ : X.Fn →ₐ[K] X.Fn := ⟨f.mapFn,fun c => by
    change f.mapFn (π.spFn c) = π.spFn c
    rw [← f.spFn_comp,hf]⟩
  obtain ⟨M⟩ := irrational_eigen z gen φ hd v hv ha hb hi hz₀ hz₁ he
  exact ⟨M.W,M.m,M.n,M.hm,M.hn,M.primitive,M.coord₀,M.coord₁,M.trivial,M.eigen,
    M.x,M.y,M.path,M.hx,M.hy,M.gen,exceptionalPrime_isPrime K,exceptionalPrime_height K,
    M.order_chart,M.localMap,M.localMap_inj,M.localMap_apply,M.nonnegative_iff⟩

end DML.Eigen
