import SmoothFibreData
import ProjectiveExt

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ ρ = π) (s : B ⟶ X) (hs : s ≫ p = 𝟙 B)
    (hB : 0 ≤ degree (canonical ρ))
    (hF : ∀ i : Sp K ⟶ B, i ≫ ρ = 𝟙 _ → degree (canonical (pullback.snd p i)) < 0)
    (f : X ⟶ X) (hf : f ≫ π = π)

include dim w hp hs hB hF hf

theorem rational_fibration_factor :
    ∃ g : B ⟶ B, g ≫ ρ = ρ ∧ f ≫ p = p ≫ g := by
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have := IsProjective.isProper p
  let g := s ≫ f ≫ p
  have hsπ : s ≫ π = ρ := by rw [← hp,← Category.assoc,hs,Category.id_comp]
  have hg : g ≫ ρ = ρ := by dsimp [g]; rw [Category.assoc,Category.assoc,hp,hf,hsπ]
  refine ⟨g,hg,?_⟩
  have hfp : (f ≫ p) ≫ ρ = π := by rw [Category.assoc,hp,hf]
  have hpg : (p ≫ g) ≫ ρ = π := by rw [Category.assoc,hg,hp]
  have : LocallyOfFiniteType ((f ≫ p) ≫ ρ) := by rw [hfp]; infer_instance
  apply ext_of_apply_eq ρ univ isOpen_univ.isLocallyClosed dense_univ
  · intro x _ hx
    let y := p x
    have hy : IsClosed {y} := by simpa only [y,image_singleton] using p.isClosedMap {x} hx
    let i := pointOfClosedPoint ρ y hy
    have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
    let k : Sp K := closedPoint K
    have hik : i k = y := pointOfClosedPoint_apply ..
    let j := pullback.fst p i
    let r := pullback.snd p i
    have sq : IsPullback j r p i := .of_hasPullback ..
    have : IsProjective r := IsProjective.of_isPullback sq inferInstance
    have : GeometricallyIntegral r := MorphismProperty.of_isPullback sq inferInstance
    have := GeometricallyIntegral.isIntegral_of_subsingleton r
    have hr := fibre_smoothn π dim ρ w p hp i
    have hj : j ≫ π = r := by rw [← hp,← Category.assoc,sq.w,Category.assoc,hi,Category.comp_id]
    let u := j ≫ f ≫ p
    have hu : u ≫ ρ = r := by dsimp [u]; rw [Category.assoc,Category.assoc,hp,hf,hj]
    have hc := curve_map_constant ρ w r hr u hu (hF i hi) hB
    obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := i) x k hik.symm
    have hy' : p (s y) = i k := by
      rw [hik,← Scheme.Hom.comp_apply,hs]
      rfl
    obtain ⟨v,hv,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := i) (s y) k hy'
    have he := hc z v
    change p (f (j z)) = p (f (j v)) at he
    change p (f x) = p (f (s (p x)))
    dsimp [j] at he
    rw [hz,hv] at he
    exact he
  · rw [hfp,hpg]

end DML.Ramification
