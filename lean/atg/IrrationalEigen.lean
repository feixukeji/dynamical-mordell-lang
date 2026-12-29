module

public import PrimitiveDirection
public import IrrationalWeight
public import ChartGeneration

/-! The irrational monomial case of Lemma 8.2. Only the two coordinate
equalities for the initial valuation are needed. The resulting discrete
valuation satisfies the eigenvalue equation on the whole field. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Filter Function Set
open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]

structure PrimitiveModel (K : Type) [Field K] [Algebra K F] (z : Fin 2 → F)
    (φ : F →ₐ[K] F) (d : ℕ) where
  W : AddValuation F (WithTop ℤ)
  m : ℕ
  n : ℕ
  hm : 0 < m
  hn : 0 < n
  primitive : m.Coprime n
  coord₀ : W (z 0) = ↑(m:ℤ)
  coord₁ : W (z 1) = ↑(n:ℤ)
  trivial : ∀ c : K, c ≠ 0 → W (algebraMap K F c) = 0
  eigen : ∀ f, W (φ f) = d • W f
  x : F
  y : F
  path : BlowPath W (z 0,z 1) (x,y)
  hx : W x = 1
  hy : W y = 1
  gen : IntermediateField.adjoin K ({x,y} : Set F) = ⊤
  direction : ∀ P : Polynomial K, P ≠ 0 → W (Polynomial.aeval (x/y) P) = 0

theorem irrational_eigen [IsAlgClosed K]
    (z : Fin 2 → F) (gen : IntermediateField.adjoin K ({z 0,z 1} : Set F) = ⊤)
    (φ : F →ₐ[K] F) {d : ℕ} (hd : 0 < d)
    (v : AddValuation F (WithTop ℝ)) (hv : TrivialOn K v)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hi : Irrational (a/b))
    (hz₀ : v (z 0) = ↑a) (hz₁ : v (z 1) = ↑b)
    (he : ∀ i, v (φ (z i)) = d • v (z i)) :
    Nonempty (PrimitiveModel K z φ d) := by
  have h : Realizes K z (a,b) v := ⟨hv,hz₀,hz₁,irrational_weight hb hi⟩
  let C : Chart K F := ⟨z,h.injective,rational_expression z gen⟩
  obtain ⟨m,n,hm,hn,hco,hch⟩ := Chart.chamber (C := C) h ha hb he
  choose V hV using fun i => Chart.realize_shear (C := C) h m n i hn
  obtain ⟨W,s⟩ := Chart.specialize (C := C) h ha hb hm hn V hV
  obtain ⟨x,y,path,hx,hy⟩ := exists_equal_unit_weights W s.first s.second hm hn hco
  have eq := Chart.eigen_limit (C := C) h ha hb hd hm hn hch
  have hg : IntermediateField.adjoin K ({x,y} : Set F) = ⊤ :=
    (BlowPath.adjoin_eq W (K := K) path).trans gen
  exact ⟨⟨W,m,n,hm,hn,hco,s.first,s.second,s.trivial,s.eigen hd eq,x,y,path,hx,hy,hg,
    Chart.terminal_parameter ha hb hm hn V hV s path hx hy⟩⟩

end DML.Eigen
