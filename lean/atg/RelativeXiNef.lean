import RelativeAnticanonical
import RelativePicardP1
import HorizontalPositive
import ZeroIntersectionDML

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Numeric DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_xi_degree_nonnegative_aux {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [IsDominant p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (y : B) (hy : IsClosed {y})
    [AlgebraicGeometry.IsIntegral (pullback p (incl y) : Scheme)]
    (dy : topologicalKrullDim (pullback p (incl y) : Scheme) = 1)
    {w : X} (hw : Order.height w = 1) (hw' : p w = y)
    (hgen : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L)
    (hxi : (- (1/2 : ℝ)) • primeDegree (canonical p) =
      primeDegree (primeLine x) -
      (((intersection π dim (primeLine x) (primeLine x) : ℤ) : ℝ) / 2) •
        primeDegree (p.lineMap (cartierLine (incl y).ker)))
    (hself : ∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z)
    (z : X) (hz : Order.height z = 1) :
    0 ≤ (-(1/2 : ℝ)) * (intersection π dim (canonical p) (primeLine z) : ℝ) := by
  classical
  let S := primeLine x
  let F := p.lineMap (cartierLine (incl y).ker)
  obtain ⟨m,N,hC⟩ := hgen (primeLine z)
  obtain ⟨hCC,hCF,hCS⟩ := relative_intersection_coordinates π dim ρ hρ p hp
    s hs hx hr y hy dy hw hw' m N hC
  have hFz : weight F z = m := by
    rw [← intersection_prime π dim hz F]
    exact hCF
  have hSz : weight S z = m * intersection π dim S S + degree N := by
    rw [← intersection_prime π dim hz S]
    exact hCS
  have hval := congrFun hxi (⟨z,hz⟩ : PrimePoint X)
  change -(1/2 : ℝ) * (weight (canonical p) z : ℝ) =
    (weight S z : ℝ) - (intersection π dim S S : ℝ) / 2 * (weight F z : ℝ) at hval
  rw [intersection_comm π dim (canonical p) (primeLine z), intersection_prime π dim hz]
  have hm : 0 ≤ m ∧ (m = 0 → 0 ≤ degree N) := by
    by_cases hgenz : p z = genericPoint B
    · have := IsProjective.isProper ρ
      obtain ⟨H,hH⟩ := IsProjective.exists_isAmple ρ
      have hpos := horizontal_weight_pos π ρ hρ p hH hz hgenz
      rw [pulled_degree_multiple π ρ hρ p hy H hz, hFz] at hpos
      have hHpos : 0 < degree H := by
        obtain ⟨n,hn,hH'⟩ := hH.exists_isVeryAmple ρ
        have he := degree_pos ρ (dim_curve hρ) hH'
        rw [DML.Numeric.power_degree ρ (dim_curve hρ)] at he
        exact pos_of_mul_pos_right he (Int.natCast_nonneg _)
      have hmpos := pos_of_mul_pos_right hpos hHpos.le
      exact ⟨hmpos.le,fun h => (hmpos.ne' h).elim⟩
    · have := IsProjective.isProper ρ
      have := LocallyOfFiniteType.jacobsonSpace ρ
      have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
      have hcl : IsClosed {p z} := by
        have hn : closure {p z} ≠ (univ : Set B) := fun hh =>
          hgenz ((show IsGenericPoint (p z) univ from hh).eq (genericPoint_spec B))
        exact (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve
          (dim_curve hρ) isClosed_closure hn).2 (subset_closure (mem_singleton _))
      have hm0 : m = 0 := by
        rw [vertical_weight_zero π ρ p hz (p z) (vertical_constant p hcl rfl) _] at hFz
        exact hFz.symm
      have hne : x ≠ z := by
        intro he
        subst z
        have he := section_weight_pull π ρ (dim_curve hρ) p hp s hs hx hr
          (cartierLine (incl y).ker)
        rw [closed_point_degree ρ hρ (dim_curve hρ) y hy] at he
        change weight F x = 1 at he
        rw [hm0] at hFz
        omega
      have hn := distinct_prime_nonnegative π dim hx hz hne
      change 0 ≤ weight S z at hn
      rw [hSz,hm0,zero_mul,zero_add] at hn
      exact ⟨hm0.ge,fun _ => hn⟩
  have hnum : 0 ≤ m * intersection π dim S S + 2 * degree N := by
    by_cases hm0 : m = 0
    · rw [hm0,zero_mul,zero_add]
      exact mul_nonneg (by decide) (hm.2 hm0)
    · have hcc : 0 ≤ m^2 * intersection π dim S S + 2*m*degree N := by
        rw [← hCC, intersection_prime π dim hz]
        exact hself z hz
      have hmpos : 0 < m := lt_of_le_of_ne hm.1 (Ne.symm hm0)
      nlinarith
  have hn' : (0 : ℝ) ≤ (m : ℝ) * (intersection π dim S S : ℝ) + 2 * (degree N : ℝ) := by
    exact_mod_cast hnum
  rw [hSz, hFz] at hval
  push_cast at hval
  linarith

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_xi_degree_nonnegative {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [IsDominant p] [GeometricallyIntegral p]
    (hpbase : p ≫ ρ = π) (hp : SmoothN p 1)
    [AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme)]
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (eη : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅
      ProjectiveLine (Sp B.Fn))
    (heη : eη.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (y : B) (hy : IsClosed {y}) (i : Sp K ⟶ B) [IsClosedImmersion i]
    (hi : i (IsLocalRing.closedPoint K) = y)
    (e : (pullback p i : Scheme) ≅ source K)
    (he : e.hom ≫ lineBase K = pullback.snd p i)
    [AlgebraicGeometry.IsIntegral (pullback p (incl y) : Scheme)]
    (dy : topologicalKrullDim (pullback p (incl y) : Scheme) = 1)
    {w : X} (hw : Order.height w = 1) (hw' : p w = y)
    (hself : ∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z)
    (z : X) (hz : Order.height z = 1) :
    0 ≤ (-(1/2 : ℝ)) * (intersection π dim (canonical p) (primeLine z) : ℝ) := by
  classical
  have hgen (L : X.Line) : ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L := by
    obtain ⟨N,m,hN⟩ := DML.Picard.relative_picard_of_p1 π dim ρ hρ p hpbase
      s hs hx hr eη heη L
    exact ⟨m,N,hN⟩
  obtain ⟨m,N,hK⟩ := hgen (canonical p)
  have hxi := (relative_anticanonical_p1 π dim ρ hρ p hpbase hp
    s hs hx hr y hy i hi e he dy hw hw' hK).2.2.2.2.2
  exact relative_xi_degree_nonnegative_aux π dim ρ hρ p hpbase s hs hx hr y hy
    dy hw hw' hgen hxi hself z hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem relative_xi_degree_zero_critical {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ B) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hne : ∀ z : X, Order.height z = 1 →
      0 ≤ (-(1/2 : ℝ)) * (intersection π dim (canonical p) (primeLine z) : ℝ))
    (hzero : intersection π dim (canonical π / f.lineMap (canonical π)) (canonical p) = 0) :
    ∀ z ∈ primes f, (-(1/2 : ℝ)) *
      (intersection π dim (canonical p) (primeLine z) : ℝ) = 0 := by
  have hN (z : X) (hz : Order.height z = 1) :
      0 ≤ weight ((canonical p)^(-1 : ℤ)) z := by
    rw [weight_zpow_prime π hz]
    have hh := hne z hz
    rw [intersection_comm π dim (canonical p), intersection_prime π dim hz] at hh
    have hh' : (0 : ℝ) ≤ -(weight (canonical p) z : ℝ) := by linarith
    have hh'' : (0 : ℤ) ≤ -weight (canonical p) z := by exact_mod_cast hh'
    simpa using hh''
  have he : intersection π dim (canonical π / f.lineMap (canonical π))
      ((canonical p)^(-1 : ℤ)) = 0 := by
    rw [intersection_zpow, hzero, mul_zero]
  intro z hz
  have hh := zero_intersection_critical π dim f hf ((canonical p)^(-1 : ℤ)) hN he z hz
  rw [weight_zpow_prime π hz.1] at hh
  have hw : weight (canonical p) z = 0 := by simpa using hh
  rw [intersection_comm π dim (canonical p), intersection_prime π dim hz.1, hw]
  norm_num

end DML.Ramification
