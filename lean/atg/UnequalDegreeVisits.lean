import UnequalGrowth
import CostNorthcott
import BackwardCost
import CurveHeightSteps
import CanonicalCurveEtale
import CurveHeightSteps

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Specialization DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG)
    {X Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π] (w₁ : SmoothN π 1)
    (ρ : Y ⟶ Sp K) [IsProjective ρ] [Smooth ρ] [GeometricallyIntegral ρ] (w₂ : SmoothN ρ 1)
    (q : Z ⟶ Sp K) [IsProjective q]
    (p : Z ⟶ X) (r : Z ⟶ Y) [IsFinite r]
    (u : X ⟶ X) [IsFinite u] [IsDominant u] (v : Y ⟶ Y) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ)
    {A : X.Line} {B : Y.Line} (ha : A.IsAmple) (hb : B.IsAmple)
    (hab : coverDegree v < coverDegree u)
    (x : X.pt K) (y : Y.pt K)
    (hx : x.hom ≫ π = 𝟙 _) (hy : y.hom ≫ ρ = 𝟙 _)
    (hi : Function.Injective (fun n : ℕ => (u.pt^[n]) x))

include fg w₁ w₂ hu hv ha hb hab hx hy hi

set_option maxHeartbeats 2400000 in
theorem unequal_degree_curve_visits :
    ∀ᶠ n in atTop, ¬ ∃ z : Z.pt K, z.hom ≫ q = 𝟙 _ ∧
      p.pt z = (u.pt^[n]) x ∧ r.pt z = (v.pt^[n]) y := by
  classical
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have := IsProjective.isProper q
  obtain ⟨G⟩ := exists_tests fg
  let g : Geometric K K (AlgebraicClosure ℚ) :=
    ⟨G.I,G.large,G.e,G.w,G.one_le,G.zero,G.one,G.add,G.mul,G.bound,G.northcott⟩
  obtain ⟨m,hm,ι,s,hs⟩ := Geometric.generated_power ha
  obtain ⟨n,hn,κ,t,ht⟩ := Geometric.generated_power hb
  have ha' : (A^m).IsAmple := ha.pow hm
  have hb' : (B^n).IsAmple := hb.pow hn
  let a := coverDegree u
  let b := coverDegree v
  have hb1 : 1 ≤ b := DML.Ramification.finite_cover_degree_pos v
  have hab' : b < a := hab
  let l₁ := 2*a+b
  let l₂ := a+2*b
  have hl₁ : l₁ < 3*coverDegree u := by dsimp [l₁]; change 2*a+b<3*a; omega
  have hl₂ : 3*coverDegree v < l₂ := by dsimp [l₂]; change 3*b<a+2*b; omega
  let α : ℝ := (l₁:ℝ)/3
  let β : ℝ := (l₂:ℝ)/3
  have hβ : 1 ≤ β := by dsimp [β,l₂]; push_cast; exact (by nlinarith [show (1:ℝ) ≤ (b:ℝ) by exact_mod_cast hb1, show (b:ℝ) < (a:ℝ) by exact_mod_cast hab'])
  have hαβ : β < α := by dsimp [β,α,l₂,l₁]; push_cast; linarith [show (b:ℝ) < (a:ℝ) by exact_mod_cast hab']
  let x₁ (n : ℕ) := (u.pt^[n]) x
  let x₂ (n : ℕ) := (v.pt^[n]) y
  have h₁ (n : ℕ) : (x₁ n).hom ≫ π = Sp.map (algebraMap K K) := by
    rw [show algebraMap K K = RingHom.id K from rfl,Sp.map_id]
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [show x₁ (n+1) = u.pt (x₁ n) by simp [x₁,iterate_succ_apply']]
      change ((x₁ n).hom ≫ u) ≫ π = _
      rw [Category.assoc,hu,ih]
  have h₂ (n : ℕ) : (x₂ n).hom ≫ ρ = Sp.map (algebraMap K K) := by
    rw [show algebraMap K K = RingHom.id K from rfl,Sp.map_id]
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [show x₂ (n+1) = v.pt (x₂ n) by simp [x₂,iterate_succ_apply']]
      change ((x₂ n).hom ≫ v) ≫ ρ = _
      rw [Category.assoc,hv,ih]
  let h₁' (n : ℕ) (i : g.I) := g.cost s (x₁ n) i / g.w i
  let h₂' (n : ℕ) (i : g.I) := g.cost t (x₂ n) i / g.w i
  obtain ⟨C,hC,hstep⟩ := g.curve_step_lower π w₁ ha' hs u hu 3 l₁ (by decide) hl₁
  obtain ⟨D,hD,hup⟩ := g.curve_step_upper ρ w₂ hb' ht v hv 3 l₂ (by decide) hl₂
  have hstep₁ (n : ℕ) : ∀ᶠ i in g.large, α*h₁' n i ≤ h₁' (n+1) i + C := by
    filter_upwards [hstep (x₁ n) (h₁ n)] with i h
    have hwi : 0 < g.w i := zero_lt_one.trans_le (g.one_le i)
    change α*(g.cost s (x₁ n) i / g.w i) ≤ g.cost s (x₁ (n+1)) i / g.w i + C
    have hh := div_le_div_of_nonneg_right h hwi.le
    rw [mul_div_assoc,add_div,mul_div_cancel_right₀ _ hwi.ne'] at hh
    simpa only [x₁,iterate_succ_apply',α,Nat.cast_ofNat] using hh
  have hstep₂ (n : ℕ) : ∀ᶠ i in g.large, h₂' (n+1) i ≤ β*h₂' n i + D := by
    filter_upwards [hup (x₂ n) (h₂ n)] with i h
    have hwi : 0 < g.w i := zero_lt_one.trans_le (g.one_le i)
    change g.cost t (x₂ (n+1)) i / g.w i ≤ β*(g.cost t (x₂ n) i / g.w i) + D
    have hh := div_le_div_of_nonneg_right h hwi.le
    rw [add_div,mul_div_assoc,mul_div_cancel_right₀ _ hwi.ne'] at hh
    simpa only [x₂,iterate_succ_apply',β,Nat.cast_ofNat] using hh
  have hescape (R : ℝ) : ∃ n, ∃ᶠ i in g.large, R < h₁' n i := by
    by_contra! h
    have hf := g.finite_bounded_cost_points π hs R ha'
    apply (Set.infinite_range_of_injective hi)
    apply hf.subset
    rintro _ ⟨n,rfl⟩
    refine ⟨?_,?_⟩
    · rw [h₁ n,show algebraMap K K = RingHom.id K from rfl,Sp.map_id]
    · filter_upwards [h n] with i he
      exact (div_le_iff₀ (zero_lt_one.trans_le (g.one_le i))).mp he
  have hbound (n : ℕ) : ∃ R : ℝ, ∀ᶠ i in g.large, h₂' n i ≤ R := by
    have ho : (x₂ n).hom ≫ ρ = 𝟙 _ := by
      rw [h₂ n,show algebraMap K K = RingHom.id K from rfl,Sp.map_id]
    obtain ⟨R,_,h⟩ := g.rational_cost ρ t (fun _ : Fin 1 => x₂ n) (fun _ => ho)
    refine ⟨R,?_⟩
    filter_upwards [h (x₂ n) (h₂ n) 0 rfl] with i hi'
    exact (div_le_iff₀ (zero_lt_one.trans_le (g.one_le i))).mpr hi'
  obtain ⟨k,hk,E,hE,hcmp⟩ := g.height_comparison q (hb'.pull_affine r) (ht.pull r) (hs.pull p)
  let P (n : ℕ) := ∃ z : Z.pt K, z.hom ≫ q = 𝟙 _ ∧ p.pt z = x₁ n ∧ r.pt z = x₂ n
  have hcompare (n : ℕ) (hn : P n) : ∀ᶠ i in g.large, h₁' n i ≤ k*h₂' n i+E := by
    obtain ⟨z,hz,hpz,hrz⟩ := hn
    have hz' : z.hom ≫ q = Sp.map (algebraMap K K) := by
      rw [hz,show algebraMap K K = RingHom.id K from rfl,Sp.map_id]
    filter_upwards [hcmp z hz'] with i h
    have hwi : 0 < g.w i := zero_lt_one.trans_le (g.one_le i)
    change g.cost s (x₁ n) i / g.w i ≤ (k:ℝ)*(g.cost t (x₂ n) i / g.w i) + E
    have hh := div_le_div_of_nonneg_right h hwi.le
    rw [add_div,mul_div_assoc,mul_div_cancel_right₀ _ hwi.ne'] at hh
    simpa only [Geometric.cost,Scheme.pt.eval_pt,← hpz,← hrz] using hh
  exact DML.Height.unequal_growth_avoid g.large h₁' h₂' hβ hαβ hC (Nat.cast_nonneg k) hE hstep₁ hstep₂ hescape hbound P hcompare

end DML.Product
