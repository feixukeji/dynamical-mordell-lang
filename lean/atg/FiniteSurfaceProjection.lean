import IntersectionProjectionFormula

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral D] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)
    (q : D ⟶ Sp K) [IsProjective q] [Smooth q] (dd : topologicalKrullDim D = 2)
    (f : D ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = q)

include dim dd hf

set_option backward.isDefEq.respectTransparency false in
theorem finite_surface_very_ample_projection {A : X.Line} (ha : A.IsVeryAmple π) :
    intersection q dd (f.lineMap A) (f.lineMap A) =
      (coverDegree f : ℤ) * intersection π dim A A := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := IsProjective.isProper q
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have hw := rank_two π dim
  have hwd := rank_two q dd
  have : Flat f := f.flat_of_smooth_lqf q π (fun x => by rw [hw.rdim,hwd.rdim])
  obtain ⟨Y,Z,j,i,_,_,hfin,s,t,hj,hi⟩ := very_ample_complete_intersection π dim ha
  let P := i ≫ j ≫ π
  have : IsFinite P := hfin
  let j' := pullback.fst f j
  let g := pullback.snd f j
  let i' := pullback.fst g i
  let k := pullback.snd g i
  have sj : IsPullback j' g f j := .of_hasPullback ..
  have si : IsPullback i' k g i := .of_hasPullback ..
  have sk : IsPullback (i' ≫ j') k f (i ≫ j) := si.paste_horiz sj
  have : IsClosedImmersion j' := MorphismProperty.of_isPullback sj.flip inferInstance
  have : IsClosedImmersion i' := MorphismProperty.of_isPullback si.flip inferInstance
  have : Flat g := MorphismProperty.of_isPullback sj inferInstance
  have : IsFinite g := MorphismProperty.of_isPullback sj inferInstance
  have : Flat k := MorphismProperty.of_isPullback si inferInstance
  have : IsFinite k := MorphismProperty.of_isPullback si inferInstance
  have hcomp : i' ≫ j' ≫ q = k ≫ P := by
    calc
      _ = (i' ≫ j') ≫ f ≫ π := by rw [hf,Category.assoc]
      _ = (k ≫ i ≫ j) ≫ π := by rw [← Category.assoc,sk.w]
      _ = _ := by simp [P,Category.assoc]
  have : IsFinite (i' ≫ j' ≫ q) := hcomp.symm ▸ inferInstanceAs (IsFinite (k ≫ P))
  have hj' := flat_cut_pullback f j j' g sj hj
  have hi' := flat_cut_pullback g i i' k si hi
  have he : g.lineMap (j.lineMap A) = j'.lineMap (f.lineMap A) := by
    change (g.lineMap.comp j.lineMap) A = (j'.lineMap.comp f.lineMap) A
    rw [← Scheme.Hom.comp_lineMap,← Scheme.Hom.comp_lineMap,sj.w]
  rw [he] at hi'
  let z : Sp K := Classical.ofNonempty
  have h₁ := complete_intersection_length π dim j i hj hi z
  have h₂ := complete_intersection_length q dd j' i' hj' hi' z
  rw [hcomp] at h₂
  have : Flat P := Flat.of_stalkMap _ fun x =>
    RingHom.Flat.of_isField (by
      exact Scheme.isField_os_of_isMax (show IsMax (P x) from fun _ _ => (Subsingleton.elim _ _).le)) _
  have hr : (k ≫ P).finrank z = P.finrank z * coverDegree f := by
    apply k.finrank_comp
    intro w _
    rw [Scheme.Hom.finrank_pullback_snd,Scheme.Hom.finrank_pullback_snd,rank_eq_degree]
  rw [hr,Nat.cast_mul,← h₁,mul_comm] at h₂
  exact h₂

theorem finite_surface_pull_self (B : X.Line) :
    intersection q dd (f.lineMap B) (f.lineMap B) =
      (coverDegree f : ℤ) * intersection π dim B B := by
  have := IsProjective.isProper π
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  have hA := finite_surface_very_ample_projection π dim q dd f hf ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ample_of_very ha).eventually_isVeryAmple_mul B π)
  have he (n : ℕ) (hn : N ≤ n) :
      2*(n:ℤ)*(intersection q dd (f.lineMap A) (f.lineMap B) -
        (coverDegree f : ℤ)*intersection π dim A B) +
      (intersection q dd (f.lineMap B) (f.lineMap B) -
        (coverDegree f : ℤ)*intersection π dim B B) = 0 := by
    have h := finite_surface_very_ample_projection π dim q dd f hf (hN n hn)
    rw [map_mul,map_pow,intersection_twist q dd,intersection_twist π dim,hA] at h
    nlinarith
  have h₁ := he N le_rfl
  have h₂ := he (N+1) (Nat.le_succ _)
  push_cast at h₂
  have hh : intersection q dd (f.lineMap A) (f.lineMap B) =
      (coverDegree f : ℤ)*intersection π dim A B := by nlinarith
  rw [hh,sub_self,mul_zero,zero_add] at h₁
  exact sub_eq_zero.mp h₁

theorem finite_surface_projection_formula (L M : X.Line) :
    intersection q dd (f.lineMap L) (f.lineMap M) =
      (coverDegree f : ℤ) * intersection π dim L M := by
  have h' := finite_surface_pull_self π dim q dd f hf (L*M)
  have e₁ := intersection_twist q dd (f.lineMap L) (f.lineMap M) 1
  have e₂ := intersection_twist π dim L M 1
  simp only [pow_one,Nat.cast_one,one_pow,mul_one,one_mul] at e₁ e₂
  rw [map_mul,e₁,e₂,finite_surface_pull_self π dim q dd f hf L,
    finite_surface_pull_self π dim q dd f hf M] at h'
  linarith

end DML.Ramification
