import UnequalRationalOrbit
import UnequalDegreeVisits

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order Filter TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem unequal_degree_rational_orbit {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG)
    {T X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (τ : T ⟶ Sp K) [IsProjective τ] (dt : topologicalKrullDim T ≤ 2)
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (w₁ : SmoothN π 1)
    (ρ : Y ⟶ Sp K) [IsProjective ρ] [Smooth ρ] [GeometricallyIntegral ρ]
    (w₂ : SmoothN ρ 1)
    (p : T ⟶ X) (r : T ⟶ Y) (hp : p ≫ π = τ) (hr : r ≫ ρ = τ)
    (F : T ⟶ T) (u : X ⟶ X) [IsFinite u] [IsDominant u]
    (v : Y ⟶ Y) [IsFinite v] [IsDominant v]
    (hc : F ≫ p = p ≫ u) (hc' : F ≫ r = r ≫ v)
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ)
    {A : X.Line} {B : Y.Line} (ha : A.IsAmple) (hb : B.IsAmple)
    (hab : coverDegree v < coverDegree u)
    (x : T.pt K) (hx : x.hom ≫ τ = 𝟙 _)
    (hi : Function.Injective (fun n : ℕ => (u.pt^[n]) (p.pt x)))
    (hj : Function.Injective (fun n : ℕ => (v.pt^[n]) (r.pt x)))
    (W : Set T) (hW : IsClosed W) : DML.Visits F x.support W := by
  classical
  have := IsProjective.isProper τ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType τ
  by_contra bad
  obtain ⟨_,Z,C,h⟩ := DML.direct_obstruction dt F.continuous hW bad
  have hdim := (DML.surface_heights dt h).2
  let c : T := C.isIrreducible.genericPoint
  have hcl : closure {c} = (C : Set T) := C.isIrreducible.closure_genericPoint C.isClosed
  have hc1 : Order.height c = 1 := (irreducible_generic_height C).trans hdim
  let Q := locus c
  let j := incl c
  let q := j ≫ τ
  let p' := j ≫ p
  let r' := j ≫ r
  have : IsProjective j := IsProjective.of_isClosedImmersion j
  have : IsProjective q := inferInstanceAs (IsProjective (j ≫ τ))
  have dq : topologicalKrullDim Q = 1 := locus_dim c hc1
  have hx' : (p.pt x).hom ≫ π = 𝟙 _ := by
    change (x.hom ≫ p) ≫ π = _
    rw [Category.assoc,hp,hx]
  have hy' : (r.pt x).hom ≫ ρ = 𝟙 _ := by
    change (x.hom ≫ r) ≫ ρ = _
    rw [Category.assoc,hr,hx]
  have hsc : Function.Semiconj (Scheme.pt.support (X := T) (A := K)) F.pt F :=
    fun z => Scheme.pt.support_pt F z
  have hhit : ∃ᶠ n in atTop, (((F.pt^[n]) x).support ∈ closure {c}) := by
    apply h.target.hits.mono
    intro n hn
    rw [hcl,hsc.iterate_right n x]
    exact hn
  have lift (n : ℕ) (hn : ((F.pt^[n]) x).support ∈ closure {c}) :
      ∃ z : Q.pt K, z.hom ≫ q = 𝟙 _ ∧ p'.pt z = (u.pt^[n]) (p.pt x) ∧
        r'.pt z = (v.pt^[n]) (r.pt x) := by
    obtain ⟨z,hz⟩ := section_lift_locus c _ hn
    have hz' : z.hom ≫ j = ((F.pt^[n]) x).hom := congrArg Scheme.pt.hom hz
    refine ⟨z,?_,?_,?_⟩
    · dsimp [q]
      rw [← Category.assoc,hz',section_orbit_over τ F (by
        rw [← hp,← Category.assoc,hc,Category.assoc,hu]) x hx n]
    · rw [← section_projection_iterate p F u hc x n]
      apply Scheme.pt.ext
      change z.hom ≫ (j ≫ p) = ((F.pt^[n]) x).hom ≫ p
      rw [← Category.assoc,hz']
    · rw [← section_projection_iterate r F v hc' x n]
      apply Scheme.pt.ext
      change z.hom ≫ (j ≫ r) = ((F.pt^[n]) x).hom ≫ r
      rw [← Category.assoc,hz']
  have hdense : IsDominant r' := by
    apply dominant_of_frequent_hits ρ (dim_curve w₂) r'
      (fun n => (((v.pt^[n]) (r.pt x))).support)
      (section_orbit_support_injective ρ v hv (r.pt x) hy' hj)
    apply hhit.mono
    intro n hn
    obtain ⟨z,hz,_,hrz⟩ := lift n hn
    exact ⟨z.support, (Scheme.pt.support_pt r' z).symm.trans (congrArg Scheme.pt.support hrz)⟩
  have : IsFinite r' := dominant_curve_finite q dq ρ (dim_curve w₂) r'
    (by dsimp [r',q]; rw [Category.assoc,hr])
  have hstop := unequal_degree_curve_visits fg π w₁ ρ w₂ q p' r' u v hu hv ha hb hab
    (p.pt x) (r.pt x) hx' hy' hi
  obtain ⟨n,hn,hno⟩ := (hhit.and_eventually hstop).exists
  exact hno (lift n hn)

end DML.Product
