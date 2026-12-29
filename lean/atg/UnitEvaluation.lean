module

public import LayerCurve
public import RepeatedValues

/-! Compare linear relations at the generic point and at rational
sections. The result applies to a possibly singular affine or
quasi-projective curve. -/
@[expose] public noncomputable section
namespace DML.LogCurve
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Vojta.Geometry

variable {k B ι : Type} [Field k] [CommRing B] {C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] (π : C ⟶ Sp k)

omit [AlgebraicGeometry.IsIntegral C] in
theorem eval_base (s : sectionsOf π) (a : k) :
    (⟨s.val⟩ : C.pt k).eval (π.spCoord a) = a := by
  rw [π.eval_spCoord,show π.pt (⟨s.val⟩ : C.pt k) = Sp.pt (RingHom.id k) from
    Scheme.pt.ext (s.property.trans Sp.map_id.symm),Sp.toRingHom_pt]
  rfl

theorem atGen_zero (h : DenseSections π) (v : C.Raw) (reg : ∀ x, C.RegAt x v)
    (ev : ∀ s : sectionsOf π, (⟨s.val⟩ : C.pt k).eval v = 0) : C.atGen v = 0 := by
  by_contra hn
  have hu : genericPoint C ∈ C.unitOpen v :=
    (reg _).mem_unitOpen.mpr (show IsUnit (C.atGen v) from isUnit_iff_ne_zero.mpr hn)
  obtain ⟨_,⟨s,hs,⟨z,rfl⟩⟩,hz⟩ := h.exists_mem_open (C.unitOpen v).isOpen ⟨_,hu⟩
  let x : C.pt k := ⟨s⟩
  have hx : x.support ∈ C.unitOpen v := by
    rw [Subsingleton.elim z (show Sp k from IsLocalRing.closedPoint k)] at hz
    exact hz
  exact (((reg _).mem_unitOpen.mp hx).map x.evalOs).ne_zero (ev ⟨s,hs⟩)

theorem relation_generic [Fintype ι] (h : DenseSections π) (v : C ⟶ Sp B)
    (b : ι → Bˣ) (a : ι → k)
    (eq : ∀ s : sectionsOf π, ∑ i, a i * scalar v (b i) s.val = 0) :
    ∑ i, π.spFn (a i) * v.spFn (b i) = 0 := by
  let f : C.Raw := ∑ i, π.spCoord (a i) * v.spCoord (b i)
  have hr (x : C) : C.RegAt x f := (C.regAtSubring x).sum_mem fun i _ =>
    (π.regAt_spCoord _ x).mul (v.regAt_spCoord _ x)
  have he (s : sectionsOf π) : (⟨s.val⟩ : C.pt k).eval f = 0 := by
    simp only [f,map_sum,map_mul,eval_base π s,v.eval_spCoord]
    exact eq s
  simpa only [f,map_sum,map_mul,← Scheme.Hom.spFn_apply] using atGen_zero π h f hr he

theorem scalar_of_generic (v : C ⟶ Sp B) (b : B) (r : k) (h : v.spFn b = π.spFn r)
    (s : sectionsOf π) : scalar v b s.val = r := by
  have he (x : C) : v.spCoord b x = π.spCoord r x := by
    apply C.toFn_injective x
    rw [(v.regAt_spCoord b x).toFn,(π.regAt_spCoord r x).toFn]
    exact h
  have hv : v.spCoord b = π.spCoord r := funext he
  have eq := eval_base π s r
  rw [← hv,v.eval_spCoord] at eq
  exact eq

theorem curve_ratio [CharZero k] [Fintype ι] [Nonempty ι] (dense : DenseSections π)
    {Y : Scheme.{0}} (ρ : Y ⟶ Sp k) [IsProjective ρ] [GeometricallyIntegral ρ]
    (hd : topologicalKrullDim Y = 1) (j : C ⟶ Y) [IsOpenImmersion j] [IsDominant j]
    (hj : j ≫ ρ = π) (hn : ¬ GeomLogGeneral ρ (range j)ᶜ)
    (v : C ⟶ Sp B) (b : ι → Bˣ) (a : ι → k) (ha : ∀ i, a i ≠ 0)
    (eq : ∀ s : sectionsOf π, ∑ i, a i * scalar v (b i) s.val = 0) :
    ∃ i l, i ≠ l ∧ ∃ r : k, ∀ s : sectionsOf π, scalar v (↑(b i / b l)) s.val = r := by
  have hu (i) : v.spFn (b i) ≠ 0 := ((b i).isUnit.map _).ne_zero
  obtain ⟨i,l,hi,r,he⟩ := open_dependence π dense ρ hd j hj hn _ hu
    (fun i x => ⟨v.spFn_mem x _,by rw [← map_units_inv]; exact v.spFn_mem _ _⟩)
    a ha (relation_generic π dense v b a eq)
  refine ⟨i,l,hi,r,scalar_of_generic π v _ r ?_⟩
  rw [div_eq_mul_inv,Units.val_mul,map_mul,map_units_inv,he,mul_assoc,mul_inv_cancel₀ (hu l),
    mul_one]

end DML.LogCurve
