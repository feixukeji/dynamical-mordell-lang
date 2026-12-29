module

public import SectionHeight

/-! Uniform bounds for the entire geometric inverse tree over a finite
list of rational points. No bound on the degree of a lift is used. -/
@[expose] public noncomputable section
namespace DML.Specialization.Geometric
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] (g : Geometric K E L) {n r : ℕ}
    {X : Scheme.{0}} (π : X ⟶ Sp K)

theorem rational_value (u : X.pt K) (hu : u.hom ≫ π = 𝟙 _) (p : X.pt E)
    (hp : p.hom ≫ π = Sp.map (algebraMap K E)) (he : p.support = u.support) (t : X.Raw) :
    p.eval t = algebraMap K E (u.eval t) := by
  let b := t - π.spCoord (u.eval t)
  have h : u.eval b = 0 := by
    unfold b
    rw [map_sub,π.eval_spCoord,show π.pt u = Sp.pt (RingHom.id K) from
      Scheme.pt.ext (hu.trans Sp.map_id.symm),Sp.toRingHom_pt,RingHom.id_apply,sub_self]
  have hb : p.eval b = 0 := by
    rw [p.eval_eq_zero_iff,he]
    exact (u.eval_eq_zero_iff b).mp h
  unfold b at hb
  rw [map_sub,π.eval_spCoord,show π.pt p = Sp.pt (algebraMap K E) from Scheme.pt.ext hp,
    Sp.toRingHom_pt,sub_eq_zero] at hb
  exact hb

theorem rational_cost (s : Fin n → X.Raw) (u : Fin r → X.pt K)
    (hu : ∀ j, (u j).hom ≫ π = 𝟙 _) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ j, p.support = (u j).support → ∀ᶠ i in g.large, g.cost s p i ≤ B * g.w i := by
  choose A ha h using fun j k => g.bound ((u j).eval (s k))
  refine ⟨∑ j, ∑ k, A j k,Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => ha j k,?_⟩
  intro p hp j he
  filter_upwards [eventually_all.mpr (h j)] with i hi
  unfold cost
  simp only [rational_value π _ (hu j) p hp he]
  refine (projectiveHeight_le_affineHeight _).trans ((affineHeight_le_sum _).trans ?_)
  refine (Finset.sum_le_sum (fun k _ => hi k)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun a _ =>
    Finset.sum_nonneg fun k _ => ha a k) (Finset.mem_univ j)) (g.nonneg i)

variable [AlgebraicGeometry.IsIntegral X] [IsProper π] {H : X.Line}
    (f : X ⟶ X) (hf : f ≫ π = π) {d : ℕ} (hp : (f.lineMap H).Isomorphic (H^d))
    (hd : 1 < d)

include hp hd hf in
theorem backward_cost {s : Fin n → X.Raw} (hs : H.Generates s) (u : Fin r → X.pt K)
    (hu : ∀ j, (u j).hom ≫ π = 𝟙 _) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : X.pt E, p.hom ≫ π = Sp.map (algebraMap K E) →
      ∀ j l, (⇑f)^[l] p.support = (u j).support →
      ∀ᶠ i in g.large, g.cost s p i ≤ B * g.w i := by
  obtain ⟨A,ha,h⟩ := g.rational_cost π s u hu
  obtain ⟨C,hc,k⟩ := g.polarized_step π hs f hp
  refine ⟨A+C,add_nonneg ha hc,?_⟩
  intro p he j l
  induction l generalizing p with
  | zero =>
    intro hz
    filter_upwards [h p he j hz] with i hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (g.nonneg i))
  | succ l ih =>
    intro hz
    have he' : (f.pt p).hom ≫ π = Sp.map (algebraMap K E) := by
      change (p.hom ≫ f) ≫ π = _
      rw [Category.assoc,hf,he]
    have hz' : (⇑f)^[l] (f.pt p).support = (u j).support := by
      rw [Scheme.pt.support_pt]; exact hz
    filter_upwards [ih (f.pt p) he' hz',k p he] with i hi hk
    have hnon : 0 ≤ g.cost s p i := projectiveHeight_nonneg _
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith [mul_le_mul_of_nonneg_right hd' hnon,mul_nonneg ha (g.nonneg i)]

end DML.Specialization.Geometric
