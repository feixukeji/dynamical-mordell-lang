module

public import RatioEvaluation
public import LocalProjective

/-! A projective height comparison on proper integral schemes over a
finitely generated field. The specialization error is uniform in the
geometric point, with the large set depending on the point. -/
@[expose] public noncomputable section
namespace DML.Specialization.Geometric
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Emb

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] (g : Geometric K E L) {n m : ℕ}

theorem projective_power (x : Fin n → L) (d : ℕ) :
    projectiveHeight (fun j => x j ^ d) = d * projectiveHeight x := by
  by_cases hn : Nonempty (Fin n)
  · rw [← mean_logs (finite_range _),← mean_logs (finite_range _),← mean_const_mul]
    congr 1
    funext v
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
      (fun j => v.abv (x j)) Finset.univ_nonempty
    have eq : (⨆ j, v.abv (x j)) = v.abv (x k) :=
      ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun j => hk j (Finset.mem_univ _))
        (fun _ h => ⟨k,h⟩)
    have eq' : (⨆ j, v.abv (x j ^ d)) = v.abv (x k) ^ d := by
      simp only [map_pow]
      exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt
        (fun j => pow_le_pow_left₀ (v.abv.nonneg _) (hk j (Finset.mem_univ _)) d)
        (fun _ h => ⟨k,h⟩)
    simp only [logs,eq,eq',Real.log_pow]
  have he := not_nonempty_iff.mp hn
  rw [Subsingleton.elim x 0,Subsingleton.elim (fun j : Fin n => (0 : Fin n → L) j ^ d) 0,
    projectiveHeight_zero,mul_zero]

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProper π]
    {H : X.Line} {s : Fin n → X.Raw} (hs : H.Generates s)

def cost (s : Fin n → X.Raw) (p : X.pt E) (i : g.I) :=
  projectiveHeight (fun j => g.e i (p.eval (s j)))

include hs in
theorem section_bound {t : Fin m → X.Raw} (ht : ∀ j, H.Reg (t j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ᶠ i in g.large, g.cost t p i ≤ g.cost s p i + C * g.w i := by
  choose C hC h using fun k : Fin n × Fin m => local_section g π hs (ht k.2) k.1
  refine ⟨∑ k, C k,Finset.sum_nonneg fun j _ => hC j,?_⟩
  intro p hp
  obtain ⟨j,hj⟩ := hs.exists_isUnit p.support
  have hn : (fun j => p.eval (s j)) ≠ 0 := Function.ne_iff.mpr
    ⟨j,(hj.map p.evalOs).ne_zero⟩
  exact g.local_projective (y := fun j => p.eval (t j)) hn hC
    (fun k l => h (k,l) p hp)

omit [AlgebraicGeometry.IsIntegral X] in
theorem cost_pow (s : Fin n → X.Raw) (p : X.pt E) (d : ℕ) :
    ∀ᶠ i in g.large, g.cost (fun j => s j ^ d) p i = d * g.cost s p i := by
  filter_upwards [eventually_all.mpr (fun j => g.pow (p.eval (s j)) d)] with i hi
  simp only [cost,map_pow,hi,projective_power]

omit [AlgebraicGeometry.IsIntegral X] in
theorem cost_scale (s : Fin n → X.Raw) (p : X.pt E) (u : X.Rawˣ) :
    ∀ᶠ i in g.large, g.cost (fun j => u.val * s j) p i = g.cost s p i := by
  filter_upwards [eventually_all.mpr (fun j => g.mul (p.eval u.val) (p.eval (s j))),
    g.ne_zero (u.isUnit.map p.eval).ne_zero] with i hi hn
  simp only [cost,map_mul,hi]
  exact projectiveHeight_mul (finite_range _) hn

include hs in
theorem polarized_step (f : X ⟶ X) {d : ℕ} (hp : (f.lineMap H).Isomorphic (H^d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ᶠ i in g.large, d * g.cost s p i ≤ g.cost s (f.pt p) i + C * g.w i := by
  obtain ⟨u,hu⟩ := hp.symm
  let a : X.Rawˣ := u
  have ht (j : Fin n) : (f.lineMap H).Reg (a.val * s j ^ d) := by
    rw [← hu]
    apply LineBundle.reg_principal_mul.mpr
    exact (hs.reg j).pow d
  obtain ⟨C,hC,h⟩ := g.section_bound π (hs.pull f) ht
  refine ⟨C,hC,fun p hp => ?_⟩
  filter_upwards [h p hp,g.cost_scale (fun j => s j ^ d) p a,g.cost_pow s p d] with i hi he hf
  rw [he,hf] at hi
  simpa only [cost,Scheme.pt.eval_pt] using hi

end DML.Specialization.Geometric
