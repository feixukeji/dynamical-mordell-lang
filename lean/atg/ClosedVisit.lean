module

public import Remaining
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! A bad scheme-point orbit eventually contains a closed point. Its residue
field is finite over the base, so passing to a rational orbit does not
increase the dimension. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set Order TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry

/-- On an irreducible closed curve, at most one point is not closed. -/
theorem closed_or_generic {X : Type*} [TopologicalSpace X] [T0Space X] [CompactSpace X]
    (C : IrreducibleCloseds X) (hc : height C = 1) {x : X} (hx : x ∈ C) :
    IsClosed ({x} : Set X) ∨ closure {x} = (C : Set X) := by
  let A : IrreducibleCloseds X := ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
  have hle : A ≤ C := closure_minimal (singleton_subset_iff.mpr hx) C.isClosed
  rcases hle.eq_or_lt with h|h
  · exact Or.inr (congrArg (fun Z : IrreducibleCloseds X => (Z : Set X)) h)
  left
  obtain ⟨y,hy,hyc⟩ := A.isClosed.exists_closed_singleton A.isIrreducible.nonempty
  let B : IrreducibleCloseds X := ⟨{y},isIrreducible_singleton,hyc⟩
  have hba : B ≤ A := singleton_subset_iff.mpr hy
  have he : B = A := by
    apply hba.eq_or_lt.resolve_right
    intro hlt
    have h1 : 1 ≤ height A := (le_add_self : 1 ≤ height B + 1).trans (height_add_one_le hlt)
    have h2 : 2 ≤ height C := (add_le_add_left h1 1).trans (height_add_one_le h)
    rw [hc] at h2
    exact (by decide : ¬(2 : ℕ∞) ≤ 1) h2
  have hxy : x = y := (show x ∈ B from he.symm ▸ (show x ∈ A from subset_closure rfl))
  exact hxy.symm ▸ hyc

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- For an arbitrary scheme point it suffices to find one closed visit
on a bad progression. Preperiodic trajectories need no field extension. -/
theorem closed_tail [AlgebraicGeometry.IsNoetherian X]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) {x : X} {Y : Set X}
    (hy : IsClosed Y) (hb : ¬ Visits f x Y) :
    ∃ m : ℕ, IsClosed {((⇑f)^[m] x)} ∧ ¬ Visits f ((⇑f)^[m] x) Y := by
  obtain ⟨k,m,hk,Z,C,h⟩ := obstruction_of_bad f.continuous hy hb
  have hc := (surface_heights hd h).2
  obtain ⟨i,hi⟩ := h.target.hits.exists
  obtain ⟨j,hj,hj'⟩ := frequently_atTop.mp h.target.hits (i+1)
  have pick : ∃ n : ℕ, IsClosed {((⇑f)^[k])^[n] ((⇑f)^[m] x)} := by
    rcases closed_or_generic C hc hi with h1|h1
    · exact ⟨i,h1⟩
    rcases closed_or_generic C hc hj' with h2|h2
    · exact ⟨j,h2⟩
    have eq := h1.trans h2.symm
    exact ((show i ≠ j by omega) (h.distinct
      ((specializes_iff_closure_subset.mpr eq.ge).antisymm
        (specializes_iff_closure_subset.mpr eq.le)).eq)).elim
  obtain ⟨n,hn⟩ := pick
  rw [ap_apply] at hn
  exact ⟨_,hn,fun hbad => hb (Visits.of_shift _ hbad)⟩

def RationalDML (K : Type) [Field K] : Prop :=
  ∀ {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
    topologicalKrullDim X ≤ 2 → ∀ f : X ⟶ X, f ≫ π = π →
      ∀ (u : sectionsOf π) (z : Sp K) (Y : Set X), IsClosed Y → Visits f (u.val z) Y

theorem closed_point_base_change (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (x : X) (hx : IsClosed {x})
    (h : ∀ (L : Type) [Field L] (a : Sp L ⟶ Sp K) [IsFinite a], RationalDML L)
    (Y : Set X) (hy : IsClosed Y) : Visits f x Y := by
  have := IsQuasiProjective.locallyOfFiniteType π
  let L := X.residueField x
  let i : Sp L ⟶ X := X.fromSpecResidueField x
  let a : Sp L ⟶ Sp K := i ≫ π
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hx
  have ha : IsFinite a := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr
    (locallyOfFiniteType_comp i π)
  let j := pullback.fst π a
  let q := pullback.snd π a
  have sq : IsPullback j q π a := .of_hasPullback ..
  have hj : IsFinite j := MorphismProperty.of_isPullback sq.flip ha
  have hq : IsQuasiProjective q := MorphismProperty.of_isPullback sq
    (inferInstance : IsQuasiProjective π)
  let g := sq.lift (j ≫ f) q (by rw [Category.assoc,hf,sq.w])
  have hg : g ≫ j = j ≫ f := sq.lift_fst ..
  have hgq : g ≫ q = q := sq.lift_snd ..
  let u : sectionsOf q := ⟨sq.lift i (𝟙 _) (by rw [Category.id_comp]),sq.lift_snd ..⟩
  have hu : u.val ≫ j = i := sq.lift_fst ..
  let z : Sp L := Classical.ofNonempty
  have hpt : j (u.val z) = x := by
    rw [← Scheme.Hom.comp_apply,hu]
    exact X.fromSpecResidueField_apply x z
  have hu' := h L a q (j.dim_le_of_locallyQuasiFinite.trans hd) g hgq u z _
    (hy.preimage j.continuous)
  exact hpt ▸ (lift_visits j hg (u.val z) Y).mp hu'

theorem qp_iff_finite_rational :
    QuasiProjectiveDML K ↔
      ∀ (L : Type) [Field L] (a : Sp L ⟶ Sp K) [IsFinite a], RationalDML L := by
  constructor
  · intro hall L _ a ha X π _ hd f hf u z Y hy
    have := IsProjective.of_finite a
    have := IsProjective.isQuasiProjective a
    exact hall (π ≫ a) hd f (by rw [← Category.assoc,hf]) (u.val z) Y hy
  · intro h X π _ hd f hf x Y hy
    have := qp_noetherian π
    by_contra hb
    obtain ⟨m,hx,hn⟩ := closed_tail hd f hy hb
    exact hn (closed_point_base_change π hd f hf _ hx h Y hy)

end DML
