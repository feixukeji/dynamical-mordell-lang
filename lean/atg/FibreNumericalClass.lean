import RelativePicard
import VerticalPicard
import SmoothFibreData
import IntersectionProjectionFormula

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B)

include w

include π in
set_option maxHeartbeats 1600000 in
omit [AlgebraicGeometry.IsIntegral X] [Smooth π] in
theorem pull_curve_degree_numeric {L M : B.Line} (h : degree L = degree M)
    {x : X} (hx : Order.height x = 1) :
    weight (p.lineMap L) x = weight (p.lineMap M) x := by
  have := IsProjective.isProper ρ
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.jacobsonSpace ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  by_cases he : p x = genericPoint B
  · let u := incl x ≫ p
    have hgen : u (genericPoint (locus x)) = genericPoint B := by
      change p (incl x (genericPoint (locus x))) = genericPoint B
      rw [locus_generic,he]
    have : IsDominant u := ⟨fun y => (genericPoint_specializes y).mem_closed isClosed_closure
      (subset_closure ⟨_,hgen⟩)⟩
    apply le_antisymm
    · simpa only [u,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,weight] using
        (pull_degree_le ρ (dim_curve w) (incl x ≫ π) (locus_dim x hx) u h.le)
    · simpa only [u,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,weight] using
        (pull_degree_le ρ (dim_curve w) (incl x ≫ π) (locus_dim x hx) u h.ge)
  · have hn : closure {p x} ≠ (univ : Set B) := fun hh =>
      he ((show IsGenericPoint (p x) univ from hh).eq (genericPoint_spec B))
    have hc := (finite_closed_curve (dim_curve w) isClosed_closure hn).2
      (subset_closure (mem_singleton _))
    rw [vertical_weight_zero π ρ p hx _ (vertical_constant p hc rfl),
      vertical_weight_zero π ρ p hx _ (vertical_constant p hc rfl)]

variable [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)

theorem closed_point_line_degree (i : Sp K ⟶ B) [IsClosedImmersion i] :
    degree (cartierLine i.ker) = 1 := by
  let z : Sp K := IsLocalRing.closedPoint K
  let y := i z
  have hy : IsClosed {y} := by simpa only [y,image_singleton] using i.isClosedMap {z} isClosed_singleton
  have hr : range (⇑i) = range (incl y) := by
    rw [locus_range,hy.closure_eq]
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact congrArg i (Subsingleton.elim a z)
    · rintro rfl
      exact mem_range_self z
  obtain ⟨u,hu,he⟩ := presentation_iso hr
  have := hu
  have sq : IsPullback u i (incl y) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using he⟩
  have hk : i.ker = (incl y).ker := by
    simpa using Scheme.IdealSheafData.ker_of_closed_pullback sq.flip
  rw [hk]
  exact closed_point_degree ρ w (dim_curve w) y hy

include dim hp

theorem fibre_degree_intersection (i : Sp K ⟶ B) [IsClosedImmersion i]
    (H : X.Line) :
    degree ((pullback.fst p i).lineMap H) =
      intersection π dim (p.lineMap (cartierLine i.ker)) H := by
  have := IsProjective.isProper ρ
  have := IsProjective.isProper p
  have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) := inferInstance
  have : IsProjective (pullback.snd p i) := IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
  have : IsDominant p := by
    have hs : Function.Surjective (⇑p) := by
      intro y
      have hz := (p.range_fiberι y).le ⟨genericPoint (p.fiber y),rfl⟩
      exact ⟨_,hz⟩
    exact ⟨hs.denseRange⟩
  let j := pullback.fst p i
  let C := pullback p i
  let x := j (genericPoint C)
  have dj := dim_curve (fibre_smoothn π dim ρ w p hp i)
  have hx : Order.height x = 1 := by
    rw [show x = j (genericPoint C) from rfl,j.height_of_isClosedImmersion]
    exact WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint C)
      (fun z => genericPoint_specializes z)).symm.trans dj)
  have hr : range (⇑j) = closure {x} := by
    have he := (genericPoint_spec C).image j.continuous
    rw [image_univ,j.isClosedMap.isClosed_range.closure_eq] at he
    exact he.symm
  have hx' : p x ∈ range (⇑i) := by
    apply (Scheme.Pullback.range_fst p i).le
    exact mem_range_self (genericPoint C)
  have he := vertical_prime_line π dim ρ w p i dj hx hx'
  obtain ⟨u,hu,hu'⟩ := presentation_iso (hr.trans (locus_range x).symm)
  have := hu
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  have := IsProjective.of_isClosedImmersion j
  have : IsProjective (j ≫ π) := IsProjective.comp j π
  have eq : u ≫ (incl x ≫ π) = j ≫ π := by rw [← Category.assoc,hu']
  have hdeg : coverDegree u = 1 := by
    rw [← rank_eq_degree u (genericPoint _),u.finrank_eq_one_of_isIso]
    rfl
  have hh := flat_projection (incl x ≫ π) (locus_dim x hx) (j ≫ π) dj u eq
    ((incl x).lineMap H)
  rw [hdeg,Nat.cast_one,one_mul,← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,hu'] at hh
  rw [intersection_iso_left π dim he,intersection_prime π dim hx]
  exact hh

theorem all_fibres_degree (i i' : Sp K ⟶ B) [IsClosedImmersion i] [IsClosedImmersion i']
    (H : X.Line) :
    degree ((pullback.fst p i).lineMap H) = degree ((pullback.fst p i').lineMap H) := by
  rw [fibre_degree_intersection π dim ρ w p hp i H,fibre_degree_intersection π dim ρ w p hp i' H,
    intersection_comm π dim _ H,intersection_comm π dim _ H]
  apply intersection_numeric
  intro x hx
  exact pull_curve_degree_numeric π ρ w p (by rw [closed_point_line_degree ρ w i,closed_point_line_degree ρ w i']) hx

end DML.Ramification
