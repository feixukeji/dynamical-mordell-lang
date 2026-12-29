module

public import ReducedPencil
public import BinaryCoprime

/-! Reduced homogeneous semiconjugacy. Finiteness of the plane map
and coprimality of the binary forms force the base degree to equal d
and the two homogeneous identities to use the same scalar. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ} {g : PlaneForms f d}

structure Preserved (g : PlaneForms f d) where
  t : Parameter f
  w : FormPair t.r
  reduced : IsRelPrime w.A w.B
  P : Polynomial K
  Q : Polynomial K
  nonzeroP : P ≠ 0
  nonzeroQ : Q ≠ 0
  coprime : IsCoprime P Q
  degree : max P.natDegree Q.natDegree = d
  c : K
  unit : c ≠ 0
  first : g.subst w.A = C c * binaryEval P d w.A w.B
  second : g.subst w.B = C c * binaryEval Q d w.A w.B
  action : f.mapFn t.r = Polynomial.aeval t.r P / Polynomial.aeval t.r Q

theorem Parameter.preserved [IsAlgClosed K] [CharZero K] [IsFinite f]
    (t : Parameter f) (g : PlaneForms f d) (hf : f ≫ base K = base K)
    {p : space K} {u : Axes K} (hc : u.Centered p) : Nonempty (Preserved g) := by
  obtain ⟨w,hrel⟩ := t.reduced_forms hc
  obtain ⟨P,Q,hP,hQ,hcop,he⟩ := t.base_pair
  let e := max P.natDegree Q.natDegree
  have eq := parameter_cross t w g hf he hQ e (le_max_left ..) (le_max_right ..)
  have hn : binaryEval P e w.A w.B ≠ 0 := by
    intro h
    have hv := w.binary_value P e (le_max_left ..)
    rw [h,map_zero] at hv
    exact mul_ne_zero (pow_ne_zero _ (formValue_ne w.hb w.hb₀)) (t.eval_ne hP) hv.symm
  obtain ⟨hd,c,hc',h₁,h₂⟩ := normalized_identity (g.subst_degree w.ha)
    (binaryEval_homogeneous P e w.n _ _ w.ha w.hb)
    (FormPair.transformed_ne g hf w.ha w.ha₀) hn
    (g.coprime hf w.ha w.hb w.ha₀ w.hb₀ hrel)
    (binaryEval_relPrime P Q hP hQ hcop _ _ hrel) eq
  have ed : e = d := Nat.eq_of_mul_eq_mul_left (parameter_degree_pos t w)
    (hd.symm.trans (Nat.mul_comm ..))
  change g.subst w.B = C c * binaryEval Q e w.A w.B at h₂
  rw [ed] at h₁ h₂
  exact ⟨⟨t,w,hrel,P,Q,hP,hQ,hcop,ed,c,hc',h₁,h₂,he⟩⟩

theorem preserved_of_eigen [IsAlgClosed K] [CharZero K] [IsFinite f]
    (g : PlaneForms f d) (hf : f ≫ base K = base K) {p : space K} {u : Axes K}
    (hc : u.Centered p) (hfix : f p = p) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hv : EigenInput f u d) (hn : ¬ InvariantCurve f) :
    Nonempty (Preserved g) := by
  obtain ⟨t⟩ := (invariant_alternative hc hf hfix hd hp hv).resolve_left hn
  exact t.preserved g hf hc

end DML.ProjectivePlane
