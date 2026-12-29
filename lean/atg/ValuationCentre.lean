module

public import StalkCost
public import StalkFraction
public import FixedStalk

/-! A translated divisorial chart is centred on the actual local
ring, and its normalised colength is bounded away from zero. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {u : Axes K} {p : space K} {W : AddValuation (space K).Fn (WithTop ℤ)}
    {x y : (space K).Fn}

theorem value_germ (hc : u.Centered p) (hcl : IsClosed {p})
    (E : DivisorChart K W x y) (path : ChartPath K x y (u.coords 0) (u.coords 1))
    (r : (space K).Os p) :
    0 ≤ W ((space K).toFn p r) ∧ (IsUnit r ↔ W ((space K).toFn p r) = 0) := by
  obtain ⟨hz,_⟩ := chart_cost E path
  obtain ⟨P,Q,hQ,he,hr⟩ := Axes.stalk_fraction hc hcl r
  rw [he,W.map_div,constant_value E.trivial hz Q hQ,sub_zero,hr]
  refine ⟨chart_nonnegative E.trivial (fun i => (hz i).le) P,
    constant_value E.trivial hz P,?_⟩
  have ht (A : Poly K) :
      0 < W (aeval u.coords A - algebraMap K (space K).Fn (constantCoeff A)) := by
    induction A using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C,constantCoeff_C,sub_self,W.map_zero]
      exact WithTop.coe_lt_top _
    | add a b ha hb =>
      rw [map_add,map_add,map_add,add_sub_add_comm]
      exact (lt_min ha hb).trans_le (W.map_add ..)
    | mul_X a i _ =>
      rw [map_mul,map_mul,constantCoeff_X,mul_zero,map_zero,sub_zero,aeval_X,W.map_mul]
      exact (hz i).trans_le (le_add_of_nonneg_left
        (chart_nonnegative E.trivial (fun j => (hz j).le) a))
  intro h h0
  have hh := ht P
  rw [h0,map_zero,sub_zero,h] at hh
  exact lt_irrefl _ hh

theorem centred_cost (hc : u.Centered p) (hcl : IsClosed {p})
    (E : DivisorChart K W x y) (path : ChartPath K x y (u.coords 0) (u.coords 1)) :
    ∃ (V : NonnegativeOrder ((space K).Os p)) (c : ℕ), 0 < c ∧
      (∀ r, V.v r = W ((space K).toFn p r)) ∧
      maximalIdeal ((space K).Os p) ≤ V.cut 1 ∧
      (∀ n, V.cost n ≠ ⊤) ∧ (∀ n : ℕ, (n:ℕ∞)*n ≤ V.cost (c*n)) := by
  have hv := value_germ hc hcl E path
  let V : NonnegativeOrder ((space K).Os p) :=
    ⟨W.comap ((space K).toFn p),fun r => (hv r).1⟩
  have hm : maximalIdeal ((space K).Os p) ≤ V.cut 1 := by
    intro r hr
    have hpos := lt_of_le_of_ne (hv r).1 (Ne.symm (fun e =>
      (mem_nonunits_iff.mp hr) ((hv r).2.mpr e)))
    change ↑((1:ℕ):ℤ) ≤ W ((space K).toFn p r)
    cases he : W ((space K).toFn p r) with
    | top => exact le_top
    | coe i =>
      rw [he,← WithTop.coe_zero,WithTop.coe_lt_coe] at hpos
      rw [WithTop.coe_le_coe]; omega
  have := (base K).isRegularLocalRing p
  have := (base K).isDomain_os p
  have e := (base K).rdim_eq p
  rw [(rank_two (base K) (surface K)).rdim,height_zero_of_closed hcl,
    zero_add,Scheme.coheight_of_regular] at e
  have hf := V.cost_finite (Nat.cast_injective (R := ℕ∞) e.symm) hm
  obtain ⟨_,β,hb,ho⟩ := chart_cost E path
  exact ⟨V,2*β,by omega,fun _ => rfl,hm,hf,stalk_cost hc hcl V (fun _ => rfl) hf hb ho⟩

end DML.ProjectivePlane
