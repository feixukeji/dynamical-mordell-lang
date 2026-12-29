import SystemArithmetic
import SystemOrder
import FullCycleOrder
import SystemObstruction

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing MvPolynomial
open DML.Ramification DML.Extension
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

def ScalarIntegral {K : Type} [Field K] [CharZero K] (c : K) : Prop :=
  IsIntegral ℤ c ∧ IsIntegral ℤ c⁻¹ ∧ ∀ r : ℚ, c = algebraMap ℚ K r → c = -1

def pairCoefficient {K : Type} [Field K] (a b : K) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ constantCoeff P = 1 ∧
    (aeval ![a,b] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] K) P = 0

section
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {l : Line K}
    {hl : (⇑f) ⁻¹' l.carrier = l.carrier}

def BoundarySystem.cycleCoeff (S : BoundarySystem f l 2 hl) (p : BoundaryLabel f l) : K :=
  let q := labelStep hl p
  let a := S.σ q (S.a q)
  let b := S.σ q (S.b q)
  let u := S.σ q (S.u.val q.val)
  let A := S.σ p (S.a p)
  let v := S.σ p (S.u.val p.val)
  a*b^(2*2-1)/(v*u^2/A^2)

def BoundarySystem.pairCoeff₁ (S : BoundarySystem f l 2 hl) (p : BoundaryLabel f l) : K :=
  let q := labelStep hl p
  S.σ q (S.a q) * (S.σ p (S.b p))^2 /
    (S.σ q (S.b q) * S.σ p (S.u.val p.val))

def BoundarySystem.pairCoeff₂ (S : BoundarySystem f l 2 hl) (p : BoundaryLabel f l) : K :=
  let q := labelStep hl p
  S.σ p (S.a p) * (S.σ q (S.b q))^2 /
    (S.σ p (S.b p) * S.σ q (S.u.val q.val))

omit [IsAlgClosed K] [CharZero K] [IsFinite f] [IsDominant f] in
private theorem two_full_composite {p q : space K} (hfp : f p = q) (_hfq : f q = p)
    (hp : FullAt f p) (hq : FullAt f q) :
    localIdeal f p 2 ≤ maximalIdeal ((space K).Os p)^4 := by
  have hp' := full_fibre_iff.mp hp
  have hq' : fibreIdeal f (f p) ≤ maximalIdeal ((space K).Os (f p))^2 := by
    rw [hfp]
    exact full_fibre_iff.mp hq
  change fibreIdeal (morphismIterate f 2) p ≤ _
  have he : morphismIterate f 2 = f ≫ f := by simp [morphismIterate]
  rw [he, fibre_comp]
  calc
    _ ≤ ((maximalIdeal ((space K).Os (f p)))^2).map (f.mapOs p) := Ideal.map_mono hq'
    _ = (((maximalIdeal ((space K).Os (f p))).map (f.mapOs p))^2) := Ideal.map_pow ..
    _ ≤ ((maximalIdeal ((space K).Os p))^2)^2 := pow_le_pow_left' hp' _
    _ = _ := by rw [← pow_mul]

set_option backward.isDefEq.respectTransparency false in
theorem quadratic_system_arithmetic
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (S : BoundarySystem f l 2 hl) (hS : SystemObstruction l hl S) :
    ∃ p : BoundaryLabel f l, StrictReturns f p.val 2 ∧
      ((labelStep hl p = p ∧ S.σ p (S.b p) ≠ 0 ∧
          ScalarIntegral (S.σ p (S.a p) * (S.σ p (S.b p))^(2-1) / S.σ p (S.u.val p.val))) ∨
       (∃ q : BoundaryLabel f l, q = labelStep hl p ∧ p ≠ q ∧
         ((S.σ p (S.b p) = 0 ∧ S.σ q (S.b q) ≠ 0 ∧ ScalarIntegral (S.cycleCoeff p)) ∨
          (S.σ q (S.b q) = 0 ∧ S.σ p (S.b p) ≠ 0 ∧ ScalarIntegral (S.cycleCoeff q)) ∨
          (S.σ p (S.b p) ≠ 0 ∧ S.σ q (S.b q) ≠ 0 ∧
            pairCoefficient (S.pairCoeff₁ p) (S.pairCoeff₂ p))))) := by
  classical
  obtain ⟨p,hstrict,n,hn,hper⟩ := hS
  have per : ∃ n : ℕ, 0 < n ∧ ∃ j : BoundaryLabel f l, S.step^[n] (0,j) = (0,j) :=
    ⟨n,hn,p,hper⟩
  by_cases hfix : labelStep hl p = p
  · have hb : S.σ p (S.b p) ≠ 0 := fun h => system_fixed_zero_not_strict S p hfix h hstrict
    have hcy := (system_fixed_cycle_iff S p hfix).mp ⟨n,hn,hper⟩
    have ha := ((S.unitA p).map (S.σ p)).ne_zero
    have hu := (((S.u.isUnit.apply p.val)).map (S.σ p)).ne_zero
    have hc := (critical_cycle_iff (by decide : 1 < 2) ha hb hu).mp hcy
    obtain ⟨h1,h2⟩ := critical_integer _ _ (by decide : 1 < 2) hc
    exact ⟨p,hstrict,Or.inl ⟨hfix,hb,h1,h2,fun r hr =>
      hr.trans (critical_rational r 2 (by decide) (hr ▸ hc))⟩⟩
  · let q := labelStep hl p
    have hpq : p ≠ q := Ne.symm hfix
    have hq : labelStep hl q = p := labelStep_square hf (by decide) hp hl p
    have hfp : f p.val = q.val := rfl
    have hfq : f q.val = p.val := congrArg Subtype.val hq
    have hnot : S.σ p (S.b p) ≠ 0 ∨ S.σ q (S.b q) ≠ 0 := by
      by_contra! h
      have fp : FullAt f p.val := full_fibre_iff.mpr
        ((S.residue_order_iff (by decide) l hl p).mp h.1)
      have fq : FullAt f q.val := full_fibre_iff.mpr
        ((S.residue_order_iff (by decide) l hl q).mp h.2)
      have hret : (⇑f)^[2] p.val = p.val := by simpa [iterate_succ_apply, hfp] using hfq
      exact hstrict 2 (by decide) hret (two_full_composite hfp hfq fp fq)
    refine ⟨p,hstrict,Or.inr ⟨q,rfl,hpq,?_⟩⟩
    rcases eq_or_ne (S.σ p (S.b p)) 0 with h0 | h0
    · have h1 := hnot.resolve_left (not_not.mpr h0)
      have h := system_two_label_arithmetic hf (by decide : 1 < 2) hp l hl S p hpq h0 h1 per
      exact Or.inl ⟨h0,h1,h⟩
    · rcases eq_or_ne (S.σ q (S.b q)) 0 with h1 | h1
      · have hqp : q ≠ labelStep hl q := by rw [hq]; exact hpq.symm
        have hh : S.σ (labelStep hl q) (S.b (labelStep hl q)) ≠ 0 := by rw [hq]; exact h0
        have h := system_two_label_arithmetic hf (by decide : 1 < 2) hp l hl S q hqp h1 hh per
        exact Or.inr (Or.inl ⟨h1,h0,h⟩)
      · have h := system_two_label_dependence hf (by decide : 1 < 2) hp l hl S p hpq h0 h1 per
        exact Or.inr (Or.inr ⟨h0,h1,h⟩)

end
end DML.ProjectivePlane
