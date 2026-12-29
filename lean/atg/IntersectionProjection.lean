import BertiniIntersection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)

include dim hf

set_option backward.isDefEq.respectTransparency false in
theorem very_ample_intersection_projection {A : X.Line} (ha : A.IsVeryAmple π) :
    intersection π dim (f.lineMap A) (f.lineMap A) =
      (coverDegree f : ℤ) * intersection π dim A A := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hw := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun x => by rw [hw.rdim,hw.rdim])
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
  have hcomp : i' ≫ j' ≫ π = k ≫ P := by
    calc
      _ = (i' ≫ j') ≫ f ≫ π := by rw [hf,Category.assoc]
      _ = (k ≫ i ≫ j) ≫ π := by rw [← Category.assoc,sk.w]
      _ = _ := by simp [P,Category.assoc]
  have : IsFinite (i' ≫ j' ≫ π) := hcomp.symm ▸ inferInstanceAs (IsFinite (k ≫ P))
  have hj' := flat_cut_pullback f j j' g sj hj
  have hi' := flat_cut_pullback g i i' k si hi
  have he : g.lineMap (j.lineMap A) = j'.lineMap (f.lineMap A) := by
    change (g.lineMap.comp j.lineMap) A = (j'.lineMap.comp f.lineMap) A
    rw [← Scheme.Hom.comp_lineMap,← Scheme.Hom.comp_lineMap,sj.w]
  rw [he] at hi'
  let z : Sp K := Classical.ofNonempty
  have h₁ := complete_intersection_length π dim j i hj hi z
  have h₂ := complete_intersection_length π dim j' i' hj' hi' z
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

theorem polarized_degree_exact {H : X.Line} (ha : H.IsAmple) {d : ℕ}
    (hp : (f.lineMap H).Isomorphic (H^d)) : coverDegree f = d^2 := by
  have := IsProjective.isProper π
  obtain ⟨n,hn,hA⟩ := ha.exists_isVeryAmple π
  have hi := very_ample_intersection_projection π dim f hf hA
  have hpos := very_ample_intersection_pos π dim hA
  have he : (f.lineMap (H^n)).Isomorphic ((H^n)^d) := by
    rw [map_pow,← pow_mul,Nat.mul_comm n d,pow_mul]
    exact hp.pow n
  have hA' (L : X.Line) : intersection π dim L (f.lineMap (H^n)) =
      intersection π dim L ((H^n)^d) :=
    intersection_numeric π dim _ _ _ (fun _ hx => weight_congr_prime π hx he)
  rw [hA',intersection_comm π dim (f.lineMap (H^n)) ((H^n)^d),
    hA',← zpow_natCast,intersection_zpow,
    intersection_comm π dim ((H^n)^(d:ℤ)) (H^n),intersection_zpow] at hi
  have hh : (d:ℤ)^2 * intersection π dim (H^n) (H^n) =
      (coverDegree f : ℤ) * intersection π dim (H^n) (H^n) := by
    rw [pow_two,mul_assoc]
    exact hi
  exact_mod_cast (mul_right_cancel₀ hpos.ne' hh).symm

end DML.Ramification
