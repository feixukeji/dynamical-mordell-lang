import NumericCurvePull
import PullbackBig

noncomputable section
namespace DML.Numeric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem numClass_pull_scaled {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π]
    (q : Y ⟶ Sp K) [IsProjective q] (u : Y ⟶ X) (hu : u ≫ π = q)
    {A H : X.Line} (ha : H.IsAmple) {d : ℤ}
    (hn : numClass A = (d:ℝ) • numClass H) :
    numClass (u.lineMap A) = (d:ℝ) • numClass (u.lineMap H) := by
  apply Subtype.ext
  funext t
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  have := IsProjective.comp t.i q
  have he := degree_pull_num_scaled π (t.i ≫ q) t.dim (t.i ≫ u)
    (by rw [Category.assoc,hu]) ha hn
  change (degree (t.i.lineMap (u.lineMap A)) : ℝ) =
    (d:ℝ) * (degree (t.i.lineMap (u.lineMap H)) : ℝ)
  simp only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] at he
  exact_mod_cast he

set_option backward.isDefEq.respectTransparency false in
theorem numClass_of_weight_scaling {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π]
    {A H : X.Line} (ha : H.IsAmple) {d : ℤ}
    (hn : ∀ z : X, Order.height z = 1 → weight A z = d * weight H z) :
    numClass A = (d:ℝ) • numClass H := by
  apply Subtype.ext
  funext t
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  have := IsProjective.comp t.i π
  let z := t.i (genericPoint t.C)
  have hz : Order.height z = 1 := by
    rw [show z = t.i (genericPoint t.C) from rfl,t.i.height_of_isClosedImmersion]
    exact WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint t.C)
      (fun y => genericPoint_specializes y)).symm.trans t.dim)
  have hr : range (⇑t.i) = range (⇑(incl z)) := by
    rw [locus_range]
    have h := (genericPoint_spec t.C).image t.i.continuous
    rw [image_univ,t.i.isClosedMap.isClosed_range.closure_eq] at h
    exact h.symm
  obtain ⟨v,_,hv⟩ := presentation_iso hr
  have : IsFinite v := inferInstance
  have : IsDominant v := inferInstance
  have := IsProjective.of_isClosedImmersion (incl z)
  have := IsProjective.comp (incl z) π
  obtain ⟨_,hf⟩ := curve_pull_proportional (incl z ≫ π) (locus_dim z hz) (t.i ≫ π) t.dim
    v ((incl z).lineMap H) (ha.pull_affine _)
  have he := hf ((incl z).lineMap A)
  simp only [← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,hv] at he
  change degree (t.i.lineMap A) * weight H z = degree (t.i.lineMap H) * weight A z at he
  rw [hn z hz] at he
  have hpos := weight_pos z π hz ha
  have hh : degree (t.i.lineMap A) = d * degree (t.i.lineMap H) := by
    apply mul_right_cancel₀ hpos.ne'
    calc
      _ = degree (t.i.lineMap H) * (d * weight H z) := he
      _ = _ := by ring
  change (degree (t.i.lineMap A) : ℝ) = (d:ℝ) * (degree (t.i.lineMap H) : ℝ)
  exact_mod_cast hh

end DML.Numeric

namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Numeric

set_option backward.isDefEq.respectTransparency false in
theorem numClass_iterate_scaled {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π]
    (q : Y ⟶ Sp K) [IsProjective q] (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ}
    (hp : numClass (f.lineMap H) = (d:ℝ) • numClass H)
    (u : Y ⟶ X) (hu : u ≫ π = q) (n : ℕ) :
    numClass ((u ≫ morphismIterate f n).lineMap H) = (d:ℝ)^n • numClass (u.lineMap H) := by
  induction n with
  | zero => simp [morphismIterate]
  | succ n ih =>
    have ho : (u ≫ morphismIterate f n) ≫ π = q := by
      rw [Category.assoc,iterate_over f π hf,hu]
    have h := numClass_pull_scaled π q (u ≫ morphismIterate f n) ho ha
      (d := (d:ℤ)) (by simpa only [Int.cast_natCast] using hp)
    have he : morphismIterate f (n+1) = morphismIterate f n ≫ f := by
      rw [← iterate_add_hom]
      simp [morphismIterate]
    rw [he,← Category.assoc,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,h,ih,Int.cast_natCast,
      smul_smul,pow_succ,mul_comm]

end DML.Ramification
