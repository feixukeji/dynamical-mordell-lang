import DefectAscent
import PencilOrder

/-! Arbitrary extensions of the ground field are allowed. The maximal
cycles may move. On each such cycle it suffices to test one-step
pullback of the maximal ideal at every point. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

open DML.Extension IsLocalRing

variable (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

include hf hd hp

theorem full_cycle_field (h : ∀ z ∈ maximalCycles f d,
    localIdeal f z 1 ≤ maximalIdeal ((space K).Os z)^d) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨z,hz,hn⟩ := closed_order_defect f hf hd hp bad
  exact hn (h z hz)

omit [IsAlgClosed K] in
theorem geometric_full_cycle_field
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (h : ∀ z ∈ maximalCycles g d,
      localIdeal g z 1 ≤ maximalIdeal ((space (AlgebraicClosure K)).Os z)^d) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨z,hz,hn⟩ := geometric_order_defect f hf hd hp bad g hg he
  exact hn (h z hz)

theorem pencil_iff_full [IsFinite f] [IsDominant f] {p : space K} (hc : IsClosed {p}) :
    Pencil f p d ↔ (⇑f) ⁻¹' {p} = {p} ∧
      localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^d :=
  ⟨fun h => ⟨pencil_singleton hc h,full_of_pencil hc h hf (by omega) hp⟩,
    fun ⟨hs,ho⟩ => pencil_of_full f hf hp hc hs ho⟩

theorem pencil_single_maximal {p : space K} (hc : IsClosed {p}) (h : Pencil f p d)
    (hs : maximalCycles f d ⊆ {p}) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨z,hz,hn⟩ := closed_order_defect f hf hd hp bad
  have e : z = p := hs hz
  subst z
  exact hn (full_of_pencil hc h hf (by omega) hp)

theorem preserved_pencil_field {p : space K} (hc : IsClosed {p}) (h : Pencil f p d)
    (hn : NoInvariantLines f) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨B⟩ := pencil_dynamics hc h hf (by omega) hp
  exact bad (pencil_single_maximal f hf hd hp hc h
    ((maximal_subset f d).trans (pencil_exceptional B h hf hd hp hn).le))

omit [IsAlgClosed K] in
theorem geometric_pencil_field
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    {p : space (AlgebraicClosure K)} (hc : IsClosed {p}) (h : Pencil g p d)
    (hn : NoInvariantLines g) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨z,hz,hne⟩ := geometric_order_defect f hf hd hp bad g hg he
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  have sq := dynamic_square (base K) _ _ _ (plane_square (geomBase K)) f hf g hg he
  have : IsFinite g := MorphismProperty.of_isPullback sq (inferInstance : IsFinite f)
  have : AlgebraicGeometry.Surjective g :=
    MorphismProperty.of_isPullback sq (inferInstance : AlgebraicGeometry.Surjective f)
  have : IsDominant g := ⟨g.surjective.denseRange⟩
  have gp := change_weight f hp _ g he
  obtain ⟨B⟩ := pencil_dynamics hc h hg (by omega) gp
  have eq : z = p := (pencil_exceptional B h hg hd gp hn).le (maximal_subset g d hz)
  subst z
  exact hne (full_of_pencil hc h hg (by omega) gp)

end DML.ProjectivePlane
