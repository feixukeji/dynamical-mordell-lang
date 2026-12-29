module

public import DivisorChart
public import SimpleInvariant
public import ExceptionalFractions
public import ExceptionalPrime

@[expose] public noncomputable section
namespace DML.Eigen

private def residueChart (K : Type) [Field K] : Polynomial (Polynomial K) →+* RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.evalRingHom 0)

private theorem residueChart_ne {K : Type} [Field K] {Q : Polynomial (Polynomial K)}
    (hQ : Q ∉ exceptionalPrime K) : residueChart K Q ≠ 0 := by
  have hx : ¬ Polynomial.X ∣ Q := by
    simpa [exceptionalPrime, Ideal.mem_span_singleton] using hQ
  have hc : Q.coeff 0 ≠ 0 := mt Polynomial.X_dvd_iff.mpr hx
  simpa [residueChart, ← Polynomial.coeff_zero_eq_eval_zero] using
    (RatFunc.algebraMap_ne_zero hc)

private theorem normalized_rep {K F : Type} [Field K] [Field F] [Algebra K F]
    (V : AddValuation F (WithTop ℤ)) (r u : F) (hu : V u = 1)
    (hr : ∀ P : Polynomial K, P ≠ 0 → V (Polynomial.aeval r P) = 0)
    (a : F) (ha : V a = 0) (P Q : Polynomial (Polynomial K))
    (he : a = evaluateChart (K := K) r u P / evaluateChart (K := K) r u Q) :
    ∃ P' Q' : Polynomial (Polynomial K), Q' ∉ exceptionalPrime K ∧
      a * evaluateChart (K := K) r u Q' = evaluateChart (K := K) r u P' := by
  classical
  let e := evaluateChart (K := K) r u
  have hi : Function.Injective e := evaluateChart_injective V u r hu hr
  have ha0 : a ≠ 0 := V.ne_top_iff.mp (by rw [ha]; exact WithTop.coe_ne_top)
  have hQ : Q ≠ 0 := by
    intro h
    rw [h, map_zero, div_zero] at he
    exact ha0 he
  have hP : P ≠ 0 := by
    intro h
    rw [h, map_zero, zero_div] at he
    exact ha0 he
  have he' : a * e Q = e P := (eq_div_iff (map_ne_zero_iff e hi |>.mpr hQ)).mp he
  have hv : V (e P) = V (e Q) := by rw [← he', V.map_mul, ha, zero_add]
  rw [value_evaluateChart V u r hu hr P hP, value_evaluateChart V u r hu hr Q hQ] at hv
  have hn : P.natTrailingDegree = Q.natTrailingDegree := by exact_mod_cast hv
  obtain ⟨P',hP'⟩ := (trailingDegree_order P hP).1
  obtain ⟨Q',hQ'⟩ := (trailingDegree_order Q hQ).1
  rw [hn] at hP'
  have hQn : Q' ∉ exceptionalPrime K := by
    intro h
    have hx : Polynomial.X ∣ Q' := Ideal.mem_span_singleton.mp h
    apply (trailingDegree_order Q hQ).2
    conv_rhs => rw [hQ']
    rw [pow_succ]
    exact mul_dvd_mul_left _ hx
  refine ⟨P',Q',hQn,?_⟩
  have he'' : a * e (Polynomial.X ^ Q.natTrailingDegree * Q') =
      e (Polynomial.X ^ Q.natTrailingDegree * P') := by
    rw [← hQ', ← hP']
    exact he'
  have hu0 : e Polynomial.X ≠ 0 := by
    change (evaluateChart (K := K) r u) Polynomial.X ≠ 0
    simpa [evaluateChart] using (V.ne_top_iff.mp (by rw [hu]; exact WithTop.coe_ne_top))
  refine mul_left_cancel₀ (pow_ne_zero Q.natTrailingDegree hu0) ?_
  simp only [map_mul, map_pow] at he''
  calc
    _ = a * (e Polynomial.X ^ Q.natTrailingDegree * e Q') := by ring
    _ = _ := he''

theorem divisor_restriction {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AddValuation F (WithTop ℤ)} {x y : F} (E : DivisorChart K V x y)
    (L : IntermediateField K F) (hL : ∀ a ∈ L, a ≠ 0 → V a = 0) :
    Nonempty (L →ₐ[K] RatFunc K) := by
  classical
  let e := evaluateChart (K := K) (x/y) y
  have hi : Function.Injective e := evaluateChart_injective V y (x/y) E.hy E.direction
  let r := residueChart K
  have reps (a : L) : ∃ P Q : Polynomial (Polynomial K), r Q ≠ 0 ∧ (a : F) * e Q = e P := by
    by_cases ha : (a : F) = 0
    · exact ⟨0,1,by simp,by simp [ha]⟩
    obtain ⟨P,Q,h⟩ := exceptional_fractions x y E.parameter_ne E.gen (a : F)
    obtain ⟨P',Q',hQ',he⟩ := normalized_rep V (x/y) y E.hy E.direction
      (a : F) (hL _ a.property ha) P Q h
    exact ⟨P',Q',residueChart_ne hQ',he⟩
  choose p q hq he using reps
  let φ : L → RatFunc K := fun a => r (p a) / r (q a)
  have eval_rep (a : L) (P Q : Polynomial (Polynomial K)) (hQ : r Q ≠ 0)
      (ha : (a : F) * e Q = e P) : φ a = r P / r Q := by
    have hc : p a * Q = P * q a := by
      apply hi
      simp only [map_mul]
      rw [← he a, ← ha]
      ring
    have hc' := congrArg r hc
    simp only [map_mul] at hc'
    exact (div_eq_div_iff (hq a) hQ).mpr hc'
  let ψ : L →+* RatFunc K :=
    { toFun := φ
      map_zero' := by
        simpa using eval_rep 0 0 1 (by simp) (by simp)
      map_one' := by
        simpa using eval_rep 1 1 1 (by simp) (by simp)
      map_add' := by
        intro a b
        have hh := eval_rep (a+b) (p a * q b + q a * p b) (q a * q b)
          (by simpa using mul_ne_zero (hq a) (hq b)) (by
            simp only [map_mul,map_add,IntermediateField.coe_add]
            rw [← he a, ← he b]
            ring)
        rw [hh]
        simp only [map_add,map_mul]
        exact (div_add_div _ _ (hq a) (hq b)).symm
      map_mul' := by
        intro a b
        have hh := eval_rep (a*b) (p a * p b) (q a * q b)
          (by simpa using mul_ne_zero (hq a) (hq b)) (by
            simp only [map_mul,IntermediateField.coe_mul]
            rw [← he a, ← he b]
            ring)
        rw [hh]
        simp only [map_mul]
        exact (div_mul_div_comm _ _ _ _).symm }
  refine ⟨⟨ψ,?_⟩⟩
  intro c
  have hc := eval_rep (algebraMap K L c) (Polynomial.C (Polynomial.C c)) 1
    (by simp) (by simp [e,evaluateChart])
  change φ (algebraMap K L c) = algebraMap K (RatFunc K) c
  simpa [r,residueChart] using hc

end DML.Eigen
