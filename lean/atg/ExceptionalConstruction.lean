module

public import ChartFractions
public import TrailingOrder

/-! Construct the normalized exceptional order, using ordinary
polynomial trailing degree and extension to fractions. -/
@[expose] public noncomputable section
namespace DML.Eigen

theorem divisor_of_injection {K F : Type} [Field K] [Field F] [Algebra K F]
    {x y : F} (hy : y ≠ 0) (gen : IntermediateField.adjoin K {x,y} = ⊤)
    (hi : Function.Injective (evaluateChart (K := K) (x/y) y)) :
    ∃ W : AddValuation F (WithTop ℤ), DivisorChart K W x y := by
  obtain ⟨v,hv⟩ := trailing_order K
  obtain ⟨W,hw⟩ := extend_order _ hi (exceptional_fractions x y hy gen) v
    (fun a ha => by rw [hv a ha]; exact WithTop.coe_ne_top)
  refine ⟨W,gen,?_,?_⟩
  · have h := hw Polynomial.X
    rw [hv _ Polynomial.X_ne_zero] at h
    simpa [evaluateChart] using h
  intro P hP
  have h := hw (Polynomial.C P)
  rw [hv _ (by simpa using hP)] at h
  simpa [evaluateChart] using h

end DML.Eigen
