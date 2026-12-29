import GeometricQuadratic

/-! Two pullback identities determine the values of the coordinates
of the chart (s/t^(d-1),t), up to multiplication by local units. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Eigen
variable [IsDominant f] {W : AddValuation (space K).Fn (WithTop ℤ)}
    {x y : (space K).Fn}

omit [CharZero K] [IsAlgClosed K] in
theorem weighted_chart_values (hd : 1 < d) (hfix : f p = p)
    (hW : ∀ r : (space K).Os p, IsUnit r → W ((space K).toFn p r) = 0)
    (hx : W x = 1) (hy : W y = 1)
    (hnc : ∀ a b : (space K).Os p, IsUnit a →
      W ((space K).toFn p a + x/y * (space K).toFn p b) = 0)
    {s t A B U a b : (space K).Os p}
    (hA : IsUnit A) (hB : IsUnit B) (hU : IsUnit U) (ha : IsUnit a)
    (hs : (space K).toFn p s = (space K).toFn p A * (x*y^(d-1)))
    (ht : (space K).toFn p t = (space K).toFn p B * y)
    (hfs : fixedStalk f hfix s = U*s^d)
    (hft : fixedStalk f hfix t = a*t^d+s*b) :
    W (f.mapFn x) = ↑(d:ℤ) ∧ W (f.mapFn y) = ↑(d:ℤ) := by
  let j := (space K).toFn p
  have hyn : y ≠ 0 := W.ne_top_iff.mp (by rw [hy]; exact WithTop.coe_ne_top)
  have hpow : x/y * y^d = x*y^(d-1) := by
    conv_lhs => rw [show d = d-1+1 from (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm]
    rw [pow_succ',← mul_assoc,div_mul_cancel₀ _ hyn]
  have hunit (v : (space K).Os p) (hv : IsUnit v) : W (f.mapFn (j v)) = 0 := by
    unfold j
    rw [← fixedStalk_toFn f hfix]
    exact hW _ (hv.map _)
  have ht' : f.mapFn (j t) = (j (a*B^d) + x/y * j (A*b)) * y^d := by
    unfold j
    rw [← fixedStalk_toFn f hfix,hft,map_add,map_mul,map_mul,map_pow,hs,ht,mul_pow,
      map_mul,map_pow,map_mul,add_mul]
    rw [show x/y * ((space K).toFn p A * (space K).toFn p b) * y^d =
        (space K).toFn p A * (x/y*y^d) * (space K).toFn p b by ring,hpow]
    ring
  have hy' : W (f.mapFn y) = ↑(d:ℤ) := by
    have e := congrArg W ht'
    change W (f.mapFn ((space K).toFn p t)) = _ at e
    rw [ht,map_mul,W.map_mul,hunit B hB,zero_add,W.map_mul,hnc _ _ (ha.mul (hB.pow _)),
      zero_add,W.map_pow,hy,← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one] at e
    exact e
  have hv : W (j s) = ↑(d:ℤ) := by
    unfold j
    rw [hs,W.map_mul,hW _ hA,zero_add,W.map_mul,hx,W.map_pow,hy,
      ← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one,← WithTop.coe_add]
    congr 1
    omega
  have hu : W (f.mapFn (j s)) = d • (↑(d:ℤ) : WithTop ℤ) := by
    unfold j
    rw [← fixedStalk_toFn f hfix,hfs,map_mul,map_pow,W.map_mul,hW _ hU,zero_add,W.map_pow,hv]
  change j s = j A * (x*y^(d-1)) at hs
  rw [hs,map_mul f.mapFn,map_mul f.mapFn,map_pow f.mapFn,W.map_mul,hunit A hA,zero_add,
    W.map_mul,W.map_pow,hy'] at hu
  refine ⟨?_,hy'⟩
  have hn : (d-1) • (↑(d:ℤ) : WithTop ℤ) ≠ ⊤ := by
    rw [← WithTop.coe_nsmul]
    exact WithTop.coe_ne_top
  apply WithTop.add_right_cancel hn
  rw [hu,add_comm (↑(d:ℤ) : WithTop ℤ),← succ_nsmul,Nat.sub_add_cancel (by omega : 1 ≤ d)]

end DML.ProjectivePlane
