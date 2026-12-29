import RelativeCanonicalAction
import RelativeXiNef

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    {y : B} (hy : IsClosed {y}) (i : Sp K ⟶ B) [IsClosedImmersion i]
    (e : (pullback p i : Scheme) ≅ source K) (he : e.hom ≫ lineBase K = pullback.snd p i)
    (hrel : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L)

include dim w hp hs hx hr hy he hrel

theorem relative_canonical_nonpos (hself : ∀ z : X, Order.height z = 1 →
    0 ≤ weight (primeLine z) z) {z : X} (hz : Order.height z = 1) :
    weight (canonical p) z ≤ 0 := by
  classical
  let S := primeLine x
  let F := p.lineMap (cartierLine (incl y).ker)
  obtain ⟨⟨N,hN,hK⟩,-,-⟩ :=
    relative_canonical_coordinates π dim ρ w p hp s hs hx hr hy i e he hrel
  obtain ⟨m,M,hM⟩ := hrel (primeLine z)
  obtain ⟨hCC,hCF,hCS⟩ := relative_coordinates_actual π dim ρ w p hp s hs hx hr m M hM hy
  have hk := relative_numerical_span π ρ w p hy (-2) N hK hz
  change weight (canonical p) z = -2 * weight S z + degree N * weight F z at hk
  have hFz : weight F z = m := by
    rw [← intersection_prime π dim hz F]
    exact hCF
  have hSz : weight S z = m * intersection π dim S S + degree M := by
    rw [← intersection_prime π dim hz S]
    exact hCS
  have hnum : 0 ≤ m * intersection π dim S S + 2 * degree M := by
    by_cases hhor : p z = genericPoint B
    · have := IsProjective.isProper ρ
      obtain ⟨A,hA⟩ := IsProjective.exists_isAmple ρ
      have hpos := horizontal_weight_pos π ρ w p hA hz hhor
      rw [pulled_degree_multiple π ρ w p hy A hz,hFz] at hpos
      have hApos : 0 < degree A := by
        obtain ⟨n,hn,hA'⟩ := hA.exists_isVeryAmple ρ
        have hh := degree_pos ρ (dim_curve w) hA'
        rw [DML.Numeric.power_degree ρ (dim_curve w)] at hh
        exact pos_of_mul_pos_right hh (Int.natCast_nonneg _)
      have hm : 0 < m := pos_of_mul_pos_right hpos hApos.le
      have hh := hself z hz
      rw [← intersection_prime π dim hz, hCC] at hh
      nlinarith [mul_pos hm (show 0 < m by exact hm)]
    · have := IsProjective.isProper ρ
      have := LocallyOfFiniteType.jacobsonSpace ρ
      have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
      have hcl : IsClosed {p z} := by
        have hn : closure {p z} ≠ (univ : Set B) := fun hh =>
          hhor ((show IsGenericPoint (p z) univ from hh).eq (genericPoint_spec B))
        exact (finite_closed_curve (dim_curve w) isClosed_closure hn).2 (subset_closure (mem_singleton _))
      have hm0 : m = 0 := by
        rw [vertical_weight_zero π ρ p hz (p z) (vertical_constant p hcl rfl) _] at hFz
        exact hFz.symm
      have hne : x ≠ z := by
        intro he
        subst z
        have he := section_weight_pull π ρ (dim_curve w) p hp s hs hx hr
          (cartierLine (incl y).ker)
        rw [closed_point_degree ρ w (dim_curve w) y hy] at he
        change weight F x = 1 at he
        omega
      have hpos := distinct_prime_nonnegative π dim hx hz hne
      change 0 ≤ weight S z at hpos
      rw [hSz,hm0,zero_mul,zero_add] at hpos
      rw [hm0,zero_mul,zero_add]
      omega
  rw [hk,hFz,hSz,hN]
  nlinarith

variable (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] [IsDominant g] (hg : g ≫ ρ = ρ) (hc : f ≫ p = p ≫ g)

include hf hg hc

theorem elliptic_finite_zero_class_dml [GeometricallyIntegral π]
    (hbase : degree (canonical ρ) = 0)
    (hself : ∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z)
    (hfin : (ZeroPrime (canonical p)).Finite) : FieldDML π f hf := by
  have wp : SmoothN p 1 := ⟨inferInstance,fibration_rdim π dim ρ w p hp⟩
  have := w.smooth
  obtain ⟨⟨N,hN,hL⟩,hLL,hLF⟩ :=
    relative_canonical_coordinates π dim ρ w p hp s hs hx hr hy i e he hrel
  obtain ⟨b,hb,hact⟩ :=
    relative_canonical_action π dim ρ w p hp s hs hx hr hy i e he f hf g hg hc hrel
  let L := canonical p
  let R := canonical π / f.lineMap (canonical π)
  let M := L⁻¹
  have hcan : (canonical π).Isomorphic (L * p.lineMap (canonical ρ)) := by
    rw [← hp]
    exact relative_canonical_comp p ρ ⟨1,wp.rdim⟩ ⟨1,w.rdim⟩
  have hdeg (z : X) (hz : Order.height z = 1) : weight (canonical π) z = weight L z := by
    rw [weight_congr_prime π hz hcan,weight_mul_prime π hz,
      pulled_degree_multiple π ρ w p hy (canonical ρ) hz,hbase,zero_mul,add_zero]
  have hdegf (z : X) (hz : Order.height z = 1) :
      weight (f.lineMap (canonical π)) z = weight (f.lineMap L) z := by
    have := IsProjective.isProper π
    obtain ⟨A,hA⟩ := IsProjective.exists_isAmple π
    obtain ⟨c,hc',hprop⟩ := DML.Numeric.weight_pull_proportional π f hf hz A hA
    have h := (hprop (canonical π)).trans ((congrArg (fun t : ℤ => c*(t:ℝ))
      (hdeg (f z) ((height_image π f z).trans hz))).trans (hprop L).symm)
    exact_mod_cast h
  have hR (z : X) (hz : Order.height z = 1) : weight R z = weight (L^(1-b)) z := by
    dsimp [R]
    rw [div_eq_mul_inv,weight_mul_prime π hz,← zpow_neg_one,weight_zpow_prime π hz,
      hdeg z hz,hdegf z hz,hact z hz,weight_zpow_prime π hz]
    ring
  have hzero : intersection π dim R M = 0 := by
    have h' : intersection π dim R M = intersection π dim (L^(1-b)) M := by
      rw [intersection_comm π dim R M,intersection_comm π dim (L^(1-b)) M]
      exact intersection_numeric π dim R _ M hR
    rw [h',intersection_zpow_left]
    dsimp [M]
    rw [← zpow_neg_one,intersection_zpow,hLL,mul_zero,mul_zero]
  have hM (z : X) (hz : Order.height z = 1) : weight M z = -weight L z := by
    dsimp [M]
    rw [← zpow_neg_one,weight_zpow_prime π hz,neg_one_mul]
  have hsc (z : X) (hz : Order.height z = 1) :
      weight (f.lineMap M) z = b*weight M z := by
    dsimp [M]
    rw [map_inv,← zpow_neg_one,weight_zpow_prime π hz,hact z hz,
      ← zpow_neg_one,weight_zpow_prime π hz]
    ring
  have hnef (z : X) (hz : Order.height z = 1) : 0 ≤ weight M z := by
    rw [hM z hz]
    exact neg_nonneg.mpr (relative_canonical_nonpos π dim ρ w p hp s hs hx hr hy i e he hrel hself hz)
  have hfinM : (ZeroPrime M).Finite := hfin.subset (by
    rintro z ⟨hz,hn⟩
    refine ⟨hz,?_⟩
    rw [hM z hz] at hn
    exact neg_eq_zero.mp hn)
  exact finite_zero_class_dml π dim f hf M hb hsc hnef hzero hfinM

end DML.Ramification
