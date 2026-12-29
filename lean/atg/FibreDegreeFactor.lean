import FibreNumericalClass
import CurveMapCanonical
import ProjectiveExt

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K]
    {X B T : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral T]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (q : T ⟶ Sp K) [IsProjective q] (v : SmoothN q 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ ρ = π) (s : B ⟶ X) (hs : s ≫ p = 𝟙 B)
    (r : X ⟶ T) (hr : r ≫ q = π)
    (H : T.Line) (ha : H.IsAmple)

include dim w v hp hs hr ha

set_option backward.isDefEq.respectTransparency false in
omit [AlgebraicGeometry.IsIntegral B] in
theorem fibre_degree_zero_factor
    (hzero : ∀ (i : Sp K ⟶ B), i ≫ ρ = 𝟙 _ →
      degree ((pullback.fst p i).lineMap (r.lineMap H)) = 0) :
    ∃ g : B ⟶ T, g ≫ q = ρ ∧ r = p ≫ g := by
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have := IsProjective.isProper q
  have := IsProjective.isProper p
  let g := s ≫ r
  have hsπ : s ≫ π = ρ := by rw [← hp,← Category.assoc,hs,Category.id_comp]
  have hg : g ≫ q = ρ := by dsimp [g]; rw [Category.assoc,hr,hsπ]
  have hpg : (p ≫ g) ≫ q = π := by rw [Category.assoc,hg,hp]
  have : LocallyOfFiniteType (r ≫ q) := by rw [hr]; infer_instance
  refine ⟨g,hg,?_⟩
  apply ext_of_apply_eq q univ isOpen_univ.isLocallyClosed dense_univ
  · intro x _ hx
    let y := p x
    have hy : IsClosed {y} := by simpa only [y,image_singleton] using p.isClosedMap {x} hx
    let i := pointOfClosedPoint ρ y hy
    have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
    let k : Sp K := closedPoint K
    have hik : i k = y := pointOfClosedPoint_apply ..
    let j := pullback.fst p i
    let ρ' := pullback.snd p i
    have sq : IsPullback j ρ' p i := .of_hasPullback ..
    have : IsProjective ρ' := IsProjective.of_isPullback sq inferInstance
    have := IsProjective.isProper ρ'
    have : GeometricallyIntegral ρ' := MorphismProperty.of_isPullback sq inferInstance
    have := GeometricallyIntegral.isIntegral_of_subsingleton ρ'
    have hsm := fibre_smoothn π dim ρ w p hp i
    have hj : j ≫ π = ρ' := by rw [← hp,← Category.assoc,sq.w,Category.assoc,hi,Category.comp_id]
    let u := j ≫ r
    have hu : u ≫ q = ρ' := by dsimp [u]; rw [Category.assoc,hr,hj]
    have hz : degree (u.lineMap H) = 0 := by
      simpa only [u,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] using hzero i hi
    have hconst : ∀ a b : (pullback p i : Scheme), u a = u b := by
      by_contra! hnc
      obtain ⟨_,_⟩ := curve_map_nonconstant q v ρ' hsm u hu hnc
      obtain ⟨n,_,hA⟩ := (ha.pull_affine u).exists_isVeryAmple ρ'
      have hh := degree_pos ρ' (dim_curve hsm) hA
      rw [DML.Numeric.power_degree ρ' (dim_curve hsm),hz,mul_zero] at hh
      exact lt_irrefl _ hh
    obtain ⟨a,ha',_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := i) x k hik.symm
    have hy' : p (s y) = i k := by rw [hik,← Scheme.Hom.comp_apply,hs]; rfl
    obtain ⟨b,hb',_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := i) (s y) k hy'
    have h := hconst a b
    change r (j a) = r (j b) at h
    change r x = r (s (p x))
    dsimp [j] at h
    rw [ha',hb'] at h
    exact h
  · rw [hr,hpg]

end DML.Ramification
