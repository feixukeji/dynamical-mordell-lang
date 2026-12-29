import RelativeCanonicalFiniteDML

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    {y : B} (hy : IsClosed {y}) (i : Sp K ⟶ B) [IsClosedImmersion i]
    (e : (CategoryTheory.Limits.pullback p i : Scheme) ≅ source K)
    (he : e.hom ≫ lineBase K = CategoryTheory.Limits.pullback.snd p i)
    (hrel : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L)

include dim w hp hs hx hr hy he hrel

theorem zero_canonical_intersection {z z' : X}
    (hz : z ∈ ZeroPrime (canonical p)) (hz' : z' ∈ ZeroPrime (canonical p)) :
    intersection π dim (primeLine z) (primeLine z') = 0 := by
  let S := primeLine x
  let F := p.lineMap (cartierLine (incl y).ker)
  obtain ⟨⟨N,hN,hK⟩,-,-⟩ :=
    relative_canonical_coordinates π dim ρ w p hp s hs hx hr hy i e he hrel
  have data (v : X) (hv : v ∈ ZeroPrime (canonical p)) :
      ∃ m : ℤ, ∃ M : B.Line, (S^m * p.lineMap M).Isomorphic (primeLine v) ∧
        intersection π dim (primeLine v) F = m ∧
        intersection π dim (primeLine v) S = m * intersection π dim S S + degree M ∧
        2*degree M = -m*intersection π dim S S := by
    obtain ⟨m,M,hM⟩ := hrel (primeLine v)
    obtain ⟨_,hCF,hCS⟩ := relative_coordinates_actual π dim ρ w p hp s hs hx hr m M hM hy
    have hK' := relative_numerical_span π ρ w p hy (-2) N hK hv.1
    have hFv : weight F v = m := (intersection_prime π dim hv.1 F).symm.trans hCF
    have hSv : weight S v = m*intersection π dim S S + degree M :=
      (intersection_prime π dim hv.1 S).symm.trans hCS
    change weight (canonical p) v = -2*weight S v + degree N*weight F v at hK'
    rw [hv.2,hSv,hFv,hN] at hK'
    exact ⟨m,M,hM,hCF,hCS,by nlinarith⟩
  obtain ⟨m,M,hM,hMF,hMS,hMd⟩ := data z hz
  obtain ⟨n,N',hN',hNF,hNS,hNd⟩ := data z' hz'
  rw [← intersection_iso_left π dim hM,intersection_mul_left,intersection_zpow_left,
    intersection_pulled_degree π dim ρ w p y hy M,
    intersection_comm π dim S (primeLine z'),intersection_comm π dim F (primeLine z'),hNS,hNF]
  nlinarith [congrArg (fun a : ℤ => n*a) hMd,congrArg (fun a : ℤ => m*a) hNd]

theorem zero_canonical_disjoint {z z' : X}
    (hz : z ∈ ZeroPrime (canonical p)) (hz' : z' ∈ ZeroPrime (canonical p)) (hne : z ≠ z') :
    Disjoint (closure {z}) (closure {z'}) := by
  have hw := zero_canonical_intersection π dim ρ w p hp s hs hx hr hy i e he hrel hz' hz
  have hww := intersection_prime π dim hz'.1 (primeLine z)
  have hw0 : weight (primeLine z) z' = 0 := hww.symm.trans hw
  have := IsProjective.isProper π
  have h := rank_two π dim
  have ht : (primeLine z).Reg (primeEquation z) := (prime_curve_cut π dim z hz.1).reg
  have hunit : IsUnit ((incl z').rawMap (primeEquation z) (genericPoint (locus z'))) := by
    apply ((incl z').isUnit_rawMap _ _).mpr
    rw [locus_generic,prime_equation_unit h hz.1]
    exact fun ee => hne (prime_eq_of_mem hz.1 hz'.1 ee).symm
  have hn : (incl z').rawMap (primeEquation z) ≠ 0 := fun ee => hunit.ne_zero (congrFun ee _)
  have := IsProjective.of_isClosedImmersion (incl z')
  have := IsProjective.comp (incl z') π
  have hf := finiteZeros (incl z' ≫ π) (locus_dim z' hz'.1).le (ht.pull (incl z')) hn
  rw [weight,degree_eq_zeros (incl z' ≫ π) (locus_dim z' hz'.1) (ht.pull (incl z')) hn] at hw0
  apply Set.disjoint_left.mpr
  intro t ht₁ ht₂
  obtain ⟨v,rfl⟩ := (locus_range z').ge ht₂
  have hnu : ¬ IsUnit ((incl z').rawMap (primeEquation z) v) := by
    rw [(incl z').isUnit_rawMap,prime_equation_unit h hz.1]
    exact fun ee => ee ht₁
  have hp := hf.pos v hnu
  omega

end DML.Ramification
