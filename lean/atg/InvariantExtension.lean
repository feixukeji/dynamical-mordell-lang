module

public import FiniteExceptional
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! A closed rational point stays a single closed point under extension of the base field. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F]
    {X Y : Scheme.{0}} (π : X ⟶ Sp K) (q : Y ⟶ Sp F)
    (j : Y ⟶ X) (e : Sp F ⟶ Sp K) (sq : IsPullback j q π e)
    [IsProjective π]

local instance : LocallyOfFiniteType π := by
  have := IsProjective.isProper π
  infer_instance

def closedPointLift (x : X) (hx : IsClosed {x}) : Sp F ⟶ Y :=
  sq.lift (e ≫ pointOfClosedPoint π x hx) (𝟙 _) (by simp [Category.assoc])

private lemma u_j (x : X) (hx : IsClosed {x}) :
    closedPointLift π q j e sq x hx ≫ j = e ≫ pointOfClosedPoint π x hx :=
  sq.lift_fst _ _ _

private lemma u_q (x : X) (hx : IsClosed {x}) :
    closedPointLift π q j e sq x hx ≫ q = 𝟙 _ :=
  sq.lift_snd _ _ _

private theorem u_pullback (x : X) (hx : IsClosed {x}) :
    IsPullback (closedPointLift π q j e sq x hx) e j (pointOfClosedPoint π x hx) := by
  let i := pointOfClosedPoint π x hx
  have hi : i ≫ π = 𝟙 _ := pointOfClosedPoint_comp π x hx
  have hw : closedPointLift π q j e sq x hx ≫ j = e ≫ i := u_j π q j e sq x hx
  let c : Limits.PullbackCone j i := Limits.PullbackCone.mk _ _ hw
  apply IsPullback.of_isLimit (c := c)
  refine Limits.PullbackCone.IsLimit.mk hw
    (fun s => s.fst ≫ q) ?_ ?_ ?_
  · intro s
    apply sq.hom_ext
    · simp only [Category.assoc, u_j]
      change s.fst ≫ q ≫ e ≫ i = s.fst ≫ j
      rw [← Category.assoc q, ← sq.w, Category.assoc, ← Category.assoc s.fst j,
        s.condition]
      rw [Category.assoc, ← Category.assoc i π, hi, Category.id_comp]
    · simp [Category.assoc, u_q]
  · intro s
    rw [Category.assoc, ← sq.w, ← Category.assoc, s.condition]
    rw [Category.assoc, hi, Category.comp_id]
  · intro s m hm _
    rw [← hm, Category.assoc, u_q, Category.comp_id]

theorem fiber_eq_singleton (x : X) (hx : IsClosed {x}) :
    (⇑j) ⁻¹' {x} = {closedPointLift π q j e sq x hx (Classical.ofNonempty : Sp F)} := by
  ext y
  constructor
  · intro hy
    have hy' : j y = pointOfClosedPoint π x hx (Classical.ofNonempty : Sp K) :=
      (Set.mem_singleton_iff.mp hy).trans (pointOfClosedPoint_apply π x hx _).symm
    obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback
      (u_pullback π q j e sq x hx) y (Classical.ofNonempty : Sp K) hy'
    apply Set.mem_singleton_iff.mpr
    rw [← hz, Subsingleton.elim z (Classical.ofNonempty : Sp F)]
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    change j ((closedPointLift π q j e sq x hx) _) ∈ ({x} : Set X)
    rw [← Scheme.Hom.comp_apply, u_j, Scheme.Hom.comp_apply, pointOfClosedPoint_apply]
    exact Set.mem_singleton _

include sq in
theorem fiber_finite_closed (x : X) (hx : IsClosed {x}) :
    ((⇑j) ⁻¹' {x}).Finite ∧ ∀ y ∈ (⇑j) ⁻¹' {x}, IsClosed {y} := by
  rw [fiber_eq_singleton π q j e sq x hx]
  refine ⟨Set.finite_singleton _, ?_⟩
  intro y hy
  have hc : IsClosed ((⇑j) ⁻¹' {x}) := hx.preimage j.continuous
  rw [fiber_eq_singleton π q j e sq x hx] at hc
  rw [Set.mem_singleton_iff] at hy
  rwa [hy]

include sq in
theorem preimage_finite_nonempty_closed {S : Set X} (hS : S.Finite)
    (hne : S.Nonempty) (hcl : ∀ x ∈ S, IsClosed {x}) :
    ((⇑j) ⁻¹' S).Finite ∧ ((⇑j) ⁻¹' S).Nonempty ∧
      ∀ y ∈ (⇑j) ⁻¹' S, IsClosed {y} := by
  classical
  have hf : ((⇑j) ⁻¹' S).Finite := by
    refine (hS.biUnion (fun x hx => (fiber_finite_closed π q j e sq x (hcl x hx)).1)).subset ?_
    intro y hy
    exact Set.mem_iUnion₂.mpr ⟨j y, hy, Set.mem_singleton _⟩
  obtain ⟨x, hx⟩ := hne
  have hy : j (closedPointLift π q j e sq x (hcl x hx) (Classical.ofNonempty : Sp F)) = x := by
    rw [← Scheme.Hom.comp_apply, u_j, Scheme.Hom.comp_apply, pointOfClosedPoint_apply]
  refine ⟨hf, ⟨_, show j _ ∈ S from hy ▸ hx⟩, ?_⟩
  intro y hy
  exact (fiber_finite_closed π q j e sq (j y) (hcl _ hy)).2 y (Set.mem_singleton _)

theorem preimage_invariant {S : Set X} (f : X ⟶ X) (g : Y ⟶ Y)
    (hf : (⇑f) ⁻¹' S = S) (hg : g ≫ j = j ≫ f) :
    (⇑g) ⁻¹' ((⇑j) ⁻¹' S) = (⇑j) ⁻¹' S := by
  ext y
  change j (g y) ∈ S ↔ j y ∈ S
  have he := congrArg (fun m : Y ⟶ X => m y) hg
  change j (g y) = f (j y) at he
  rw [he]
  exact Set.ext_iff.mp hf (j y)

end DML.Extension
