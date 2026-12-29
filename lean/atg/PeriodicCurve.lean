module

public import TraceComparison

/-! Restriction to a periodic curve handles its transverse ramification,
even if that curve itself is totally invariant. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] (h : SmoothN π 2)
    (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H^d))
    {x y : X} (hx : Order.height x = 1) (hi : NonReturning f x) (hy : Order.height y = 1)
    (c : CurveModel π y) (g : c.C ⟶ c.C) [IsFinite g] [IsDominant g]
    {a : ℕ} (ha : 0 < a) (hp : (⇑f)^[a] y = y)
    (he : g ≫ c.map = c.map ≫ morphismIterate f a)

omit [IsProjective π] in
include h hx hi hy ha hp he hd in
theorem trace_bound [Flat g]
    (hg : g ≫ c.map ≫ π = c.map ≫ π) (hr : coverDegree g = d^a) (m : ℕ) :
    ∀ᶠ b in 𝓝 (d:ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∀ z : c.C, IsClosed {z} →
      z ∉ exceptionalPoints g → ∀ k,
      (depth f x (c.map z) (m+a*k) : ℝ) ≤ C * b^(m+a*k) := by
  have hne := trace_proper h f hx hi hy c ha hp m
  obtain ⟨r,C,hr',hrd,hC,hb⟩ := trace_growth g (traceIdeal f c x m) c.smooth hg
    (one_lt_pow₀ hd ha.ne') hr hne
  have hc : ContinuousAt (fun b : ℝ => b^a) (d:ℝ) := by fun_prop
  rw [Nat.cast_pow] at hrd
  filter_upwards [continuousAt_const.eventually_lt hc hrd,
    eventually_gt_nhds (by exact_mod_cast hd : (1 : ℝ) < d)] with b hbr h1
  refine ⟨C+1,by linarith,?_⟩
  intro z hz hn k
  have := iterate_dominant g k
  have ht : genericPoint c.C ∉ ((traceIdeal f c x m).comap (morphismIterate g k)).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change morphismIterate g k (genericPoint c.C) ∉ (traceIdeal f c x m).support
    rwa [(morphismIterate g k).genericPoint_map]
  have he' := (trace_support _ c.smooth ht).2 z
  have hl := depth_trace_le h f hx c g he hz m k he'
  have hl' : (depth f x (c.map z) (m+a*k) : ℝ) ≤ traceLength g (traceIdeal f c x m) z k + 1 := by
    exact_mod_cast hl
  have hpow : r^k ≤ b^(m+a*k) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hr') hbr.le k).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1.le (by omega)
  rw [add_mul,one_mul]
  exact hl'.trans (add_le_add ((hb z hz hn k).trans
    (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hC))) (one_le_pow₀ h1.le))

include h hf hH hpol hy ha hp hd in
omit [AlgebraicGeometry.IsIntegral X] in
theorem periodic_model : ∃ (c : CurveModel π y) (g : c.C ⟶ c.C),
    IsFinite g ∧ Flat g ∧ ∃ _ : IsDominant g,
    g ≫ c.map = c.map ≫ morphismIterate f a ∧
    g ≫ c.map ≫ π = c.map ≫ π ∧ coverDegree g = d^a ∧ (exceptionalPoints g).Finite := by
  have := h.smooth
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [h.rdim,h.rdim])
  have := (finite_flat_iterate f a).1
  obtain ⟨c⟩ := CurveModel.exists_model π y hy
  obtain ⟨g,_,_,he⟩ := c.next c (morphismIterate f a) ((iterate_apply f a y).trans hp)
  let q := c.map ≫ π
  have := c.smooth.smooth
  have : Flat g := g.flat_of_smooth_lqf q q (fun z => by rw [c.smooth.rdim,c.smooth.rdim])
  have hg : g ≫ q = q := by
    unfold q
    rw [← Category.assoc,he,Category.assoc,iterate_over f π hf]
  have he' := pull_polarization c.map he (polarized_iterate f hpol a)
  have hr : coverDegree g = d^a := by
    have hpos := ample_degree_pos c.smooth (hH.pull_affine c.map)
    have hdim := dim_curve c.smooth
    have hb := flat_projection q hdim q hdim g hg (c.map.lineMap H)
    rw [degree_congr q hdim he',Numeric.power_degree q hdim] at hb
    exact_mod_cast (mul_right_cancel₀ hpos.ne' hb.symm)
  have hcrit := finite_curve_ramification g c.smooth hg
  have hexc : (exceptionalPoints g).Finite := hcrit.subset fun z hz =>
    exceptional_ramified g q (by rw [hr]; exact one_lt_pow₀ hd ha.ne') hz
  exact ⟨c,g,inferInstance,inferInstance,inferInstance,he,hg,hr,hexc⟩

include h hf hH hpol hx hi hy ha hp hd in
theorem periodic_curve_bound :
    ∀ᶠ b in 𝓝 (d:ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ z in cofinite, IsClosed {z} →
      z ∈ closure {y} → ∀ k, (depth f x z k : ℝ) ≤ C * b^k := by
  obtain ⟨c,g,_,_,_,he,hg,hr,hexc⟩ := periodic_model h f hf hH hd hpol hy ha hp
  have hgen := eventually_all.mpr (fun m : Fin a =>
    trace_bound h f hd hx hi hy c g ha hp he hg hr m.val)
  filter_upwards [hgen,eventually_gt_nhds (by exact_mod_cast hd : (1 : ℝ) < d)] with b hb hb'
  choose C hC hh using hb
  obtain ⟨B,hB⟩ := (finite_range C).bddAbove
  refine ⟨max 1 B,le_max_left ..,?_⟩
  filter_upwards [(hexc.image c.map).eventually_cofinite_notMem] with z hz
  intro hc hm k
  obtain ⟨u,rfl⟩ := (locus_range y).ge hm
  have := c.birat.isDominant
  obtain ⟨v,rfl⟩ := c.j.surjective u
  have hv : v ∉ exceptionalPoints g := fun h => hz ⟨v,h,rfl⟩
  have hcl := IntegralFibers.reflects_closed c.map v hc
  let m : Fin a := ⟨k%a,Nat.mod_lt k ha⟩
  have hk := hh m v hcl hv (k/a)
  rw [show m.val + a*(k/a) = k from Nat.mod_add_div _ _] at hk
  exact hk.trans (mul_le_mul_of_nonneg_right
    ((hB (mem_range_self m)).trans (le_max_right ..)) (pow_nonneg (zero_le_one.trans hb'.le) k))

end DML.Ramification
