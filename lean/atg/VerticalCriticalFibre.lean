import RelativePicard
import SmoothFibreData
import PrimeRamification
import DirectionCritical

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)

include dim w hp

theorem vertical_prime_fibre_ideal [IsDominant p] {x : X} (hx : Order.height x = 1)
    (hy : IsClosed {p x}) : DML.Extension.fibreIdeal p x = maximalIdeal (X.Os x) := by
  classical
  have := IsProjective.isProper ρ
  let y := p x
  let i := pointOfClosedPoint ρ y hy
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  let k : Sp K := closedPoint K
  have hik : i k = y := pointOfClosedPoint_apply ..
  let L := cartierLine (incl y).ker
  let t := cartierSection (incl y).ker
  have ht : Cut (incl y) L t := closed_point_cut ρ w (dim_curve w) y hy
  have hr : range (⇑i) = range (incl y) := by
    rw [locus_range,hy.closure_eq]
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      rw [Subsingleton.elim a k,hik]
      rfl
    · rintro rfl
      exact ⟨k,hik⟩
  obtain ⟨u,hu,he⟩ := presentation_iso hr
  have := hu
  have sq : IsPullback u i (incl y) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using he⟩
  have hk : i.ker = (incl y).ker := by
    simpa using Scheme.IdealSheafData.ker_of_closed_pullback sq.flip
  have hci : Cut i L t :=
    ⟨⟨ht.toCuts.reg,fun z => by rw [hk]; exact ht.toCuts.stalk z⟩,ht.regular⟩
  have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) := inferInstance
  have hd := dim_curve (fibre_smoothn π dim ρ w p hp i)
  have hxr : x ∈ range (⇑(pullback.fst p i)) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨k,hik⟩
  have hcut := vertical_cut_of_pullback π p i (pullback.fst p i) (pullback.snd p i)
    (.of_hasPullback ..) hci hd hx hxr
  have he' := hcut.toCuts.stalk x
  rw [stalk_at_prime] at he'
  unfold DML.Extension.fibreIdeal
  rw [← stalk_at_prime y,ht.toCuts.stalk y,Ideal.map_span,Set.image_singleton,
    ← Scheme.Hom.rawMap_apply]
  exact he'.symm

variable [IsProjective π] [CharZero K] [IsDominant p]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] (hc : f ≫ p = p ≫ g)

include hf hc

theorem vertical_critical_projects {x : X} (hx : x ∈ primes f)
    (hy : IsClosed {p x}) : ¬ g.EtaleAt (p x) := by
  intro het
  have := IsProjective.isProper π
  have hy' : IsClosed {p (f x)} := by
    have he : p (f x) = g (p x) := congrArg (fun h : X ⟶ B => h x) hc
    rw [he]
    exact image_closed g hy
  have h₁ := vertical_prime_fibre_ideal π dim ρ w p hp hx.1 hy
  have h₂ := vertical_prime_fibre_ideal π dim ρ w p hp ((height_image π f x).trans hx.1) hy'
  have he := congrArg (fun t : X ⟶ B => DML.Extension.fibreIdeal t x) hc
  rw [DML.Extension.fibre_comp,DML.Extension.fibre_comp,h₂,
    show DML.Extension.fibreIdeal g (p x) = maximalIdeal (B.Os (p x)) from het.map_maximalIdeal] at he
  change _ = DML.Extension.fibreIdeal p x at he
  rw [h₁] at he
  exact DML.Extension.map_maximalIdeal_ne_of_not_etale π dim f hf x hx.2 he

end DML.Ramification
