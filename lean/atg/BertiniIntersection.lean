import FlatCut
import AmpleIntersection
import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) {A : X.Line} (ha : A.IsVeryAmple π)

include dim ha

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem very_ample_complete_intersection :
    ∃ (Y Z : Scheme.{0}) (j : Y ⟶ X) (i : Z ⟶ Y),
      IsClosedImmersion j ∧ IsClosedImmersion i ∧ IsFinite (i ≫ j ≫ π) ∧
      ∃ (s t : X.Raw), Cut j A s ∧ Cut i (j.lineMap A) (j.rawMap t) := by
  classical
  have := IsProjective.isProper π
  have h : π.SNC (fun (_ : Empty) => ⊤) := Scheme.Hom.snc_empty.mpr inferInstance
  obtain ⟨ι, _, u, hu, _⟩ := LineBundle.isVeryAmple_iff.mp ha
  let := Fintype.ofFinite ι
  have hj := hu.hasCoords.jetSeparatesAt π
  obtain ⟨c,I,hI,hfirst⟩ := (h.bertini A.reg_zero hu.reg hj).exists
  let s : X.Raw := ∑ a, π.spCoord (c a) * u a
  have hs : Cuts I A s := ⟨π.reg_sum_spCoord hu.reg c, by simpa only [zero_add] using hI⟩
  let j := I.subschemeι
  have hc : Cut j A s :=
    ⟨by rwa [I.ker_subschemeι], fun x =>
      isRegular_iff_mem_nonZeroDivisors.mpr (hs.regular (hfirst.isCartier none) x)⟩
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j π
  have hsm := (hfirst.stratum_one none (I.ker_subschemeι)).smooth
  have hrd (z : I.subscheme) : (j ≫ π).rdim z = 1 := by
    have he := (hfirst.sncAt (j z)).rdim_stratum_range
      (e := fun _ : Unit => none) (fun _ _ _ => Subsingleton.elim _ _)
      (by rw [iSup_const]; exact I.ker_subschemeι)
    rw [(rank_two π dim).rdim,Nat.card_unique] at he
    omega
  have hy : topologicalKrullDim I.subscheme ≤ 1 := by
    rw [(j ≫ π).dim_eq_iSup_rdim]
    exact iSup_le fun z => by rw [hrd]; rfl
  obtain ⟨d,J,hJ,hsecond⟩ := (hfirst.bertini A.reg_zero hu.reg hj).exists
  let t : X.Raw := ∑ a, π.spCoord (d a) * u a
  have ht : Cuts J A t := ⟨π.reg_sum_spCoord hu.reg d, by simpa only [zero_add] using hJ⟩
  let C := J.comap j
  have hCart : C.IsCartier := by
    have hrest := hsecond.stratum_one (some none) (i := j) (I.ker_subschemeι)
    exact hrest.isCartier ⟨none,by simp⟩
  let i := C.subschemeι
  have hcut := ht.comap j
  have hi : Cut i (j.lineMap A) (j.rawMap t) :=
    ⟨by rwa [C.ker_subschemeι],fun z =>
      isRegular_iff_mem_nonZeroDivisors.mpr (hcut.regular hCart z)⟩
  have := (hi.discrete (j ≫ π) hy).2
  have := IsProjective.of_isClosedImmersion i
  have := IsProjective.comp i (j ≫ π)
  have := IsProjective.isProper (i ≫ j ≫ π)
  have : LocallyQuasiFinite (i ≫ j ≫ π) :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ => Set.toFinite _
  have : IsFinite (i ≫ j ≫ π) := IsFinite.of_isProper_of_locallyQuasiFinite _
  exact ⟨_,_,j,i,inferInstance,inferInstance,inferInstance,s,t,hc,hi⟩

end DML.Ramification
