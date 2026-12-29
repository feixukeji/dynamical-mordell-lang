module

public import PrimeEquation

/-! Divisibility along prime divisors implies effectivity of the
quotient line bundle on a smooth variety. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

theorem product_regular {ι : Type} [Fintype ι] (L : ι → X.Line) (s : ι → X.Raw)
    (hs : ∀ i, (L i).Reg (s i)) : (∏ i, L i).Reg (∏ i, s i) := by
  classical
  suffices ∀ t : Finset ι, (∏ i ∈ t, L i).Reg (∏ i ∈ t, s i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    exact fun x => regAt_one _ x
  | insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (hs i).mul ih

variable [AlgebraicGeometry.IsIntegral X] {K : Type} [Field K]
    {π : X ⟶ Sp K} (h : SmoothN π 2)

theorem regular_ratio {M L : X.Line} {s t : X.Raw} (hs : M.Reg s) (ht : L.Reg t)
    (x : X) (hn : s x ≠ 0) (hd : s x ∣ t x) :
    (L / M).Regular x (X.atGen t / X.atGen s) := by
  obtain ⟨b,hb⟩ := hd
  refine ⟨b,?_⟩
  have ne : X.toFn x (s x) ≠ 0 := (map_ne_zero_iff _ (X.toFn_injective x)).mpr hn
  have e := congrArg (X.toFn x) hb
  rw [map_mul,(ht x).toFn] at e
  rw [div_eq_mul_inv,coeff_mul,coeff_inv,div_eq_mul_inv]
  apply mul_left_cancel₀ ne
  rw [← e,(hs x).toFn]
  have ha : X.atGen s ≠ 0 := by
    rw [(hs x).toFn] at ne
    exact right_ne_zero_of_mul ne
  have hm := M.coeff_ne_zero x
  field_simp

include h in
theorem effective_ratio {M L : X.Line} {s t : X.Raw} (hs : M.Reg s) (ht : L.Reg t)
    (hn : ∀ x, s x ≠ 0) (htn : ∀ x, t x ≠ 0)
    (hd : ∀ x : X, Order.height x = 1 → s x ∣ t x) :
    Eff (L / M) := by
  have := h.smooth
  have dim : topologicalKrullDim X = 2 := by
    have e := π.rdim_eq_dim (genericPoint X)
    rw [h.rdim] at e
    exact_mod_cast e.symm
  apply (eff_iff_dvr π).mpr
  exact ⟨_,div_ne_zero (show X.atGen t ≠ 0 from htn _) (show X.atGen s ≠ 0 from hn _),
    fun x _ => regular_ratio hs ht x (hn x) (hd x (height_dvr π dim x))⟩

end DML.Ramification
