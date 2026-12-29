module

public import CutGrowth

/-! A prime curve with positive self-intersection is big. We work
directly with sections and restriction to two Cartier divisors,
without using surface Riemann--Roch as an additional input. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {k : Type} [Field k] [IsAlgClosed k] {X C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral C]
    {π : X ⟶ Sp k} [IsProjective π] {j : C ⟶ X} [IsClosedImmersion j]
    {A B : X.Line} {s : X.Raw}

theorem positive_cut_twist (hc : Cut j B s) (ha : A.IsVeryAmple π)
    (dim : topologicalKrullDim X = 2) (hdim : topologicalKrullDim C = 1)
    (hp : 0 < degree (j.lineMap B)) : ∃ n : ℕ, Eff (B^n / A) := by
  have := IsProjective.isProper π
  obtain ⟨a,har,hu⟩ := ha.globallyGenerated (j (genericPoint C))
  have hn : a ≠ 0 := fun e => hu.ne_zero (congrFun e _)
  obtain ⟨D,i,_,hi⟩ := exists_cut_of_ne har hn
  have := IsProjective.of_isClosedImmersion i
  have := IsProjective.comp i π
  have hdimD := hyperplane_dimension π dim hi hn
  have hne : j.rawMap a ≠ 0 :=
    fun e => ((j.isUnit_rawMap _ _).mpr hu).ne_zero (congrFun e _)
  obtain ⟨W,l,_,hl⟩ := exists_cut (hc.reg.pull i) (transversal_cut hc hi hne)
  let F (t n : ℕ) := hd π (A^t * B^n / A)
  let b (t n : ℕ) := hd (i ≫ π) (i.lineMap A ^ t * i.lineMap B ^ n)
  have eq (t n : ℕ) : F (t+1) n = hd π (A^t * B^n) := by
    unfold F
    rw [pow_succ,mul_right_comm,mul_div_cancel_right]
  suffices ∃ n, 0 < F 0 n by
    obtain ⟨n,h⟩ := this
    exact ⟨n,(eff_iff_hd π).mpr (by simpa only [F,pow_zero,one_mul] using h)⟩
  apply survives_hyperplane F b (zeros (i.rawMap s))
  · intro t n
    rw [eq]
    have h := (hi.restriction π (A^t * B^n)).2.1
    rw [map_mul,map_pow,map_pow] at h
    exact h
  · intro n
    have ht : Tendsto (fun t : ℕ => (t : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (hi.eventually ha (B^n))] with t he
    rw [eq]
    rw [zpow_natCast,map_mul,map_pow,map_pow] at he
    exact he
  · intro t n
    exact (cut_bound (i ≫ π) hl (i.lineMap A) t n).trans_eq
      (hl.hd_eq_zeros (i ≫ π) hdimD _)
  · filter_upwards [cut_first hl (ha.pull_immersion i) 0] with t he
    exact he.trans (hl.hd_eq_zeros (i ≫ π) hdimD _)
  · intro n
    obtain ⟨N,hN⟩ := eventually_atTop.mp (curve_curvature hc ha hdim hp n)
    refine eventually_atTop.mpr ⟨N+1,fun t ht => ?_⟩
    obtain _|t := t
    · omega
    simp only [eq]
    exact hN t (by omega)

theorem big_of_positive_cut (π : X ⟶ Sp k) [IsProjective π] (hc : Cut j B s)
    (dim : topologicalKrullDim X = 2) (hdim : topologicalKrullDim C = 1)
    (hp : 0 < degree (j.lineMap B)) : Big B := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have : Nontrivial X := nontrivial_of_dim (by rw [dim]; decide)
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨n,he⟩ := positive_cut_twist hc ha dim hdim hp
  have hb : Big (B ^ n) := by simpa using (ample_of_very ha).big.mul_eff he
  cases n with
  | zero => exact (not_big_one π (by simpa using hb)).elim
  | succ n => exact hb.of_pow (by omega)

theorem big_prime (h : SmoothN π 2) (x : X) (hx : Order.height x = 1)
    (hp : 0 < weight (primeLine x) x) : Big (primeLine x) := by
  have := h.smooth
  have dim : topologicalKrullDim X = 2 := by
    have e := π.rdim_eq_dim x
    rw [h.rdim] at e
    exact_mod_cast e.symm
  have hc : Cut (incl x) (primeLine x) (primeEquation x) :=
    ⟨cuts_cartier (prime_cartier h x hx),fun y => IsRegular.of_ne_zero (prime_equation_ne h hx y)⟩
  exact big_of_positive_cut π hc dim (locus_dim x hx) hp

end DML.Ramification
