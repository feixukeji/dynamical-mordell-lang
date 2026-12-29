module

public import SaturatedRestrict
public import HomogeneousPull
public import JacobianFormula

/-! Ratios of forms attaining the degree bound form a subfield. The
valuation is trivial on that field and pullback preserves it. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}
variable {z : Fin 2 → F} {s k : ℕ} {φ : F →ₐ[K] F} {d : ℕ}
    (hb : SlopeBound K z V (s:ℝ)) (triv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)

include hb in
theorem Saturated.value {P : Poly K} (h : Saturated z V s k P) (hp : P ≠ 0) :
    V (aeval z P) = ↑((s*k:ℕ):ℤ) := by
  refine le_antisymm ?_ h.2
  obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp
    (V.ne_top_iff.mpr (aeval_ne_zero_of_slopeBound hb hp))
  rw [← hj,WithTop.coe_le_coe]
  by_contra! hlt
  have he : ↑((s*k+1 : ℕ) : ℤ) ≤ V (aeval z P) := by
    rw [← hj,WithTop.coe_le_coe]; omega
  have hle := (hb P hp _ he).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.1) (Nat.cast_nonneg _))
  push_cast at hle
  linarith

theorem Saturated.pull {P : Poly K} (h : Saturated z V s k P)
    (g : PlaneExpression z V φ d) (he : ∀ r, V (φ r) = d • V r) :
    ∃ B : Poly K, Saturated z V s (d*k) B ∧
      aeval z B = φ (aeval z P) * (aeval z g.Q)^k := by
  obtain ⟨B,hd,heq⟩ := homogeneous_pull z φ d g.A g.Q g.degree g.denom g.denom_ne
    g.action k P h.1
  refine ⟨B,⟨hd,?_⟩,heq⟩
  rw [heq,V.map_mul,V.map_pow,g.unitValue,smul_zero,add_zero,he]
  have hm := nsmul_le_nsmul_right h.2 d
  rw [← WithTop.coe_nsmul,nsmul_eq_mul,← Nat.cast_mul,Nat.mul_left_comm] at hm
  exact hm

def Ratio (K : Type) [Field K] [Algebra K F] (z : Fin 2 → F)
    (V : AddValuation F (WithTop ℤ)) (s : ℕ) (a : F) : Prop :=
  ∃ (k : ℕ) (P Q : Poly K), Saturated z V s k P ∧ Saturated z V s k Q ∧
    aeval z Q ≠ 0 ∧ a = aeval z P / aeval z Q

namespace Ratio

include triv in
theorem constant (z : Fin 2 → F) (s : ℕ) (c : K) : Ratio K z V s (algebraMap K F c) :=
  ⟨0,C c,C 1,saturated_C z V s triv c,saturated_C z V s triv 1,by simp,by simp⟩

variable {a b : F}

theorem add (ha : Ratio K z V s a) (hb : Ratio K z V s b) : Ratio K z V s (a+b) := by
  obtain ⟨k,P,Q,hP,hQ,hq,rfl⟩ := ha
  obtain ⟨l,R,S,hR,hS,hs',rfl⟩ := hb
  exact ⟨k+l,P*S+Q*R,Q*S,(hP.mul hS).add (hQ.mul hR),hQ.mul hS,
    by rw [map_mul]; exact mul_ne_zero hq hs',by rw [div_add_div _ _ hq hs',map_add,
      map_mul,map_mul,map_mul]⟩

theorem mul (ha : Ratio K z V s a) (hb : Ratio K z V s b) : Ratio K z V s (a*b) := by
  obtain ⟨k,P,Q,hP,hQ,hq,rfl⟩ := ha
  obtain ⟨l,R,S,hR,hS,hs',rfl⟩ := hb
  exact ⟨k+l,P*R,Q*S,hP.mul hR,hQ.mul hS,by rw [map_mul]; exact mul_ne_zero hq hs',
    by rw [div_mul_div_comm,map_mul,map_mul]⟩

theorem inv (ha : Ratio K z V s a) : Ratio K z V s a⁻¹ := by
  by_cases hz : a = 0
  · simpa [hz] using ha
  obtain ⟨k,P,Q,hP,hQ,hq,rfl⟩ := ha
  exact ⟨k,Q,P,hQ,hP,fun he => hz (by rw [he,zero_div]),inv_div ..⟩

include hb in
theorem trivial (ha : Ratio K z V s a) (hn : a ≠ 0) : V a = 0 := by
  obtain ⟨k,P,Q,hP,hQ,hq,rfl⟩ := ha
  have hp : P ≠ 0 := fun e => hn (by rw [e,map_zero,zero_div])
  have hq' : Q ≠ 0 := fun e => hq (by rw [e,map_zero])
  rw [V.map_div,hP.value hb hp,hQ.value hb hq',← WithTop.LinearOrderedAddCommGroup.coe_sub,
    sub_self,WithTop.coe_zero]

theorem pull (ha : Ratio K z V s a) (g : PlaneExpression z V φ d)
    (he : ∀ r, V (φ r) = d • V r) : Ratio K z V s (φ a) := by
  obtain ⟨k,P,Q,hP,hQ,hq,rfl⟩ := ha
  obtain ⟨P',hP',hp'⟩ := hP.pull g he
  obtain ⟨Q',hQ',hq'⟩ := hQ.pull g he
  have hn := pow_ne_zero k g.denom_ne
  refine ⟨d*k,P',Q',hP',hQ',?_,?_⟩
  · rw [hq']
    exact mul_ne_zero ((map_ne_zero_iff φ φ.injective).mpr hq) hn
  rw [map_div₀,hp',hq',mul_div_mul_right _ _ hn]

end Ratio

def ratioField (z : Fin 2 → F) (s : ℕ)
    (ht : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0) : IntermediateField K F where
  carrier := {a | Ratio K z V s a}
  mul_mem' := fun ha hb => Ratio.mul ha hb
  add_mem' := fun ha hb => Ratio.add ha hb
  algebraMap_mem' := Ratio.constant ht z s
  inv_mem' _ := Ratio.inv

end DML.Eigen
