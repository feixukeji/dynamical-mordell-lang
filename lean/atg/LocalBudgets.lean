module

public import GeometricBounds

/-! Local estimates on the chart where all the specified coordinates have
absolute value at most one. The error is integrated using OAI's Emb.Budget. -/
@[expose] public noncomputable section
namespace DML.Specialization.Geometric
open Set Filter OAI.NumberTheory.Transcendence.Arith Emb Real

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] (g : Geometric K E L)
    {n : ℕ}

def Local (u : Fin n → E) (x : E) (C : ℝ) : Prop :=
  ∀ᶠ i in g.large, ∃ b : Emb L → ℝ, Budget b (C * g.w i) ∧
    ∀ v : Emb L, (∀ j, v.abv (g.e i (u j)) ≤ 1) → v.abv (g.e i x) ≤ exp (b v)

theorem local_coord (u : Fin n → E) (j : Fin n) : g.Local u (u j) 0 := by
  unfold Local
  refine Eventually.of_forall fun i => ⟨_,(budget_arch (le_refl (0:ℝ))).mono
    (by rw [zero_mul]),fun v hv => ?_⟩
  exact (hv j).trans (one_le_exp (v.arch_nonneg le_rfl))

theorem local_base (x : K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fin n → E, g.Local u (algebraMap K E x) C := by
  obtain ⟨C,hC,h⟩ := g.bound x
  refine ⟨C,hC,fun _ => ?_⟩
  unfold Local
  filter_upwards [h] with i hi
  have hf := finite_range (fun _ : Unit => g.e i (algebraMap K E x))
  exact ⟨_,(budget_logsAff hf).mono hi,fun v _ => v.abv_le_exp_logsAff hf ()⟩

variable {g} {u : Fin n → E} {x y : E} {A B : ℝ}

theorem Local.mul (h : g.Local u x A) (k : g.Local u y B) : g.Local u (x*y) (A+B) := by
  unfold Local at *
  filter_upwards [g.mul x y,h,k] with i he hi ki
  obtain ⟨a,ha,hx⟩ := hi
  obtain ⟨b,hb,hy⟩ := ki
  rw [he,add_mul]
  exact ⟨_,ha.add hb,fun v hv => v.abv_mul_le (hx v hv) (hy v hv)⟩

theorem Local.add (h : g.Local u x A) (k : g.Local u y B) :
    g.Local u (x+y) (log 2 + (A+B)) := by
  unfold Local at *
  filter_upwards [g.add x y,h,k] with i he hi ki
  obtain ⟨a,ha,hx⟩ := hi
  obtain ⟨b,hb,hy⟩ := ki
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rw [he,add_mul,add_mul]
  refine ⟨_,((budget_arch hl).mono (le_mul_of_one_le_right hl (g.one_le i))).add
    (ha.add hb),fun v hv => v.abv_add_le ?_ ?_⟩
  · exact (hx v hv).trans (exp_le_exp.mpr (le_add_of_nonneg_right (hb.nonneg v)))
  · exact (hy v hv).trans (exp_le_exp.mpr (le_add_of_nonneg_left (ha.nonneg v)))

variable (g) {F : Type} [Field F] [Algebra K F]

/-- Uniformity in all evaluations defined on the indicated subring of
the function field. Only the generators have to be bounded locally. -/
def Controlled (z : Fin n → F) (x : F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Subring F) (φ : R →+* E)
    (hR : ∀ a ∈ Algebra.adjoin K (range z), a ∈ R),
    (∀ c : K, φ ⟨algebraMap K F c,hR _ (Subalgebra.algebraMap_mem _ c)⟩ =
      algebraMap K E c) →
    ∀ hx : x ∈ R, g.Local (fun j => φ ⟨z j,hR _ (Algebra.subset_adjoin (mem_range_self j))⟩)
      (φ ⟨x,hx⟩) C

theorem controlled_ring {z : Fin n → F} {x : F} (hx : x ∈ Algebra.adjoin K (range z)) :
    g.Controlled z x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact ⟨0,le_rfl,fun _ _ _ _ _ => g.local_coord _ j⟩
  | algebraMap c =>
    obtain ⟨C,hC,h⟩ := g.local_base (n := n) c
    refine ⟨C,hC,fun R φ hR he _ => ?_⟩
    rw [he]
    exact h _
  | add x y hx hy ih ik =>
    obtain ⟨A,ha,h⟩ := ih
    obtain ⟨B,hb,k⟩ := ik
    refine ⟨_,add_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (add_nonneg ha hb),
      fun R φ hR he _ => ?_⟩
    have hh := (h R φ hR he (hR x hx)).add (k R φ hR he (hR y hy))
    rw [← map_add] at hh
    exact hh
  | mul x y hx hy ih ik =>
    obtain ⟨A,ha,h⟩ := ih
    obtain ⟨B,hb,k⟩ := ik
    refine ⟨_,add_nonneg ha hb,fun R φ hR he _ => ?_⟩
    have hh := (h R φ hR he (hR x hx)).mul (k R φ hR he (hR y hy))
    rw [← map_mul] at hh
    exact hh

end DML.Specialization.Geometric
