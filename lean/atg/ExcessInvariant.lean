module

public import ValuativeBezout
public import PrimeGap
public import HomogeneousPull
public import JacobianFormula

/-! For a rational plane map a prime violating the slope bound
pulls back to exactly its d-th power, up to a nonzero scalar. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}

def PowerCurve {z : Fin 2 → F} {φ : F →ₐ[K] F} {d : ℕ} (g : PlaneExpression z V φ d)
    (P : Poly K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ φ (aeval z P) * (aeval z g.Q)^P.totalDegree =
      algebraMap K F c * (aeval z P)^d

variable {x y a b : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y a b β A)
    {φ : F →ₐ[K] F} {d : ℕ} (hd : 1 < d)
    (he : ∀ q, V (φ q) = d • V q)
    (g : PlaneExpression ![a,b] V φ d)

include E S he
theorem excess_power_curve (hinj : Injective (aeval ![a,b] : Poly K →ₐ[K] F))
    {s : ℝ} (hs : 0 < s) (hsq : s^2 = β) (P : Poly K) (hp : Prime P)
    {i : ℤ} (hv : V (aeval ![a,b] P) = ↑i)
    (hbig : s * P.totalDegree < (i:ℝ)) : PowerCurve g P := by
  let z := ![a,b]
  obtain ⟨T,ht,heq⟩ := homogeneous_pull z φ d g.A g.Q g.degree g.denom
    g.denom_ne g.action P.totalDegree P le_rfl
  have hval : V (aeval z T) = ↑((d:ℤ)*i) := by
    rw [heq,V.map_mul,he,V.map_pow,g.unitValue,smul_zero,add_zero,
      show V (aeval z P) = ↑i from hv,← WithTop.coe_nsmul,nsmul_eq_mul]
  have hn : T ≠ 0 := fun e => WithTop.coe_ne_top (hval.symm.trans (by rw [e,map_zero,V.map_zero]))
  obtain ⟨k,R,rfl,hR⟩ := prime_power_factor P hp T hn
  have hr : R ≠ 0 := fun e => hR (by rw [e]; exact dvd_zero _)
  have hbound (Q : Poly K) (hq : Prime Q) (hne : ¬ P ∣ Q) :
      ∃ j : ℤ, V (aeval z Q) = ↑j ∧ (j:ℝ) ≤ s * Q.totalDegree := by
    have hz : aeval z Q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hq.ne_zero
    obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp (V.ne_top_iff.mpr hz)
    exact ⟨j,hj.symm,unique_excess_prime E S hs hsq P Q hp hq hne hv hj.symm hbig⟩
  obtain ⟨j,hj,hj'⟩ := slope_away hs E.trivial P hbound R hR
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ hp.ne_zero) hr,
    poly_degree_pow P hp.ne_zero] at ht
  rw [map_mul,map_pow,V.map_mul,V.map_pow,hj,show V (aeval z P) = ↑i from hv,
    ← WithTop.coe_nsmul,nsmul_eq_mul,← WithTop.coe_add,WithTop.coe_inj] at hval
  obtain ⟨hk,hr₀⟩ := power_rigidity hs (prime_degree_pos hp) ht hbig hj' hval
  have hr' := totalDegree_eq_zero_iff_eq_C.mp hr₀
  refine ⟨R.coeff 0,fun h => hr (hr'.trans (by rw [h,map_zero])),?_⟩
  change φ (aeval z P) * (aeval z g.Q)^P.totalDegree = _
  have hrc : aeval z R = algebraMap K F (R.coeff 0) :=
    (congrArg (aeval z : Poly K →ₐ[K] F) hr').trans (aeval_C z _)
  rw [← heq,hk,map_mul,map_pow,hrc,mul_comm]

include g in
theorem slope_or_curve (hinj : Injective (aeval ![a,b] : Poly K →ₐ[K] F))
    {s : ℝ} (hs : 0 < s) (hsq : s^2 = β) :
    SlopeBound K ![a,b] V s ∨ ∃ P, Prime P ∧ PowerCurve g P := by
  by_cases h : ∃ P, Prime P ∧ PowerCurve g P
  · exact Or.inr h
  left
  apply slope_of_prime hs E.trivial
  intro P hp
  obtain ⟨i,hi⟩ := WithTop.ne_top_iff_exists.mp
    (V.ne_top_iff.mpr ((map_ne_zero_iff _ hinj).mpr hp.ne_zero))
  exact ⟨i,hi.symm,le_of_not_gt fun hbig =>
    h ⟨P,hp,excess_power_curve E S he g hinj hs hsq P hp hi.symm hbig⟩⟩

end DML.Eigen
