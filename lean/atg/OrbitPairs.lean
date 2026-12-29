module

public import SparseRelation
public import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-! Realize synchronized orbit pairs and the graphs of the iterates
on the scheme-theoretic product over the given field. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {K : Type} [Field K]

theorem iterate_add_hom (f : X ⟶ X) (n m : ℕ) :
    morphismIterate f n ≫ morphismIterate f m = morphismIterate f (n+m) := by
  induction m with
  | zero => simp [morphismIterate]
  | succ m ih => rw [morphismIterate,← Category.assoc,ih,Nat.add_succ,morphismIterate]

theorem equal_on_sections (ρ : Y ⟶ Sp K) (a b : Sp K ⟶ Y)
    (ha : a ≫ ρ = 𝟙 _) (hb : b ≫ ρ = 𝟙 _) (z : Sp K) (h : a z = b z) :
    a = b := by
  have he : (⟨a⟩ : Y.pt K) = ⟨b⟩ := Scheme.pt.rational_ext ρ
    (Scheme.pt.ext (ha.trans Sp.map_id.symm))
    (Scheme.pt.ext (hb.trans Sp.map_id.symm))
    (by rw [Subsingleton.elim z (show Sp K from IsLocalRing.closedPoint K)] at h; exact h)
  exact congrArg Scheme.pt.hom he

theorem closed_coincidence (ρ : Y ⟶ Sp K) [IsSeparated ρ]
    (a b : X ⟶ Y) (h : a ≫ ρ = b ≫ ρ) :
    ∃ D : Set X, IsClosed D ∧ (∀ x ∈ D, a x = b x) ∧
      ∀ (u : Sp K ⟶ X) (z : Sp K), u ≫ a ≫ ρ = 𝟙 _ → a (u z) = b (u z) → u z ∈ D := by
  let d := pullback.lift a b h
  have ha : d ≫ pullback.fst ρ ρ = a := pullback.lift_fst ..
  have hb : d ≫ pullback.snd ρ ρ = b := pullback.lift_snd ..
  have hc : IsClosed (range (pullback.diagonal ρ)) := (pullback.diagonal ρ).isClosedMap.isClosed_range
  refine ⟨d ⁻¹' range (pullback.diagonal ρ),hc.preimage d.continuous,?_,?_⟩
  · rintro x ⟨y,hy⟩
    rw [← ha,← hb,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,← hy,
      ← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,pullback.diagonal_fst,pullback.diagonal_snd]
  · intro u z hu he
    have eq := equal_on_sections ρ (u ≫ a) (u ≫ b)
      (by rw [Category.assoc,hu]) (by rw [Category.assoc,← h,hu]) z he
    have hdiag : u ≫ d = (u ≫ a) ≫ pullback.diagonal ρ := by
      apply pullback.hom_ext
      · rw [Category.assoc,ha,Category.assoc,pullback.diagonal_fst,Category.comp_id]
      · rw [Category.assoc,hb,Category.assoc,pullback.diagonal_snd,Category.comp_id,eq]
    exact ⟨(u ≫ a) z,by rw [← Scheme.Hom.comp_apply,← hdiag,Scheme.Hom.comp_apply]⟩

namespace Candidate
variable [CharZero K] (c : Candidate K)

abbrev square := pullback c.π c.π
abbrev left := pullback.fst c.π c.π
abbrev right := pullback.snd c.π c.π

theorem square_noetherian : AlgebraicGeometry.IsNoetherian c.square := by
  have := IsQuasiProjective.locallyOfFiniteType c.π
  have : QuasiCompact c.π := IsQuasiProjective.quasiCompact
  have := qp_noetherian c.π
  exact OAI.NumberTheory.Vojta.isNoetherian_of_finiteType c.left

def joint (n m : ℕ) : c.X ⟶ c.square :=
  pullback.lift (morphismIterate c.f n) (morphismIterate c.f m)
    ((iterate_over _ _ c.over n).trans (iterate_over _ _ c.over m).symm)

theorem joint_left (n m : ℕ) : c.joint n m ≫ c.left = morphismIterate c.f n :=
  pullback.lift_fst ..

theorem joint_right (n m : ℕ) : c.joint n m ≫ c.right = morphismIterate c.f m :=
  pullback.lift_snd ..

def both : c.square ⟶ c.square := pullback.lift (c.left ≫ c.f) (c.right ≫ c.f)
  (by rw [Category.assoc,Category.assoc,c.over]; exact pullback.condition)

theorem joint_step (n m : ℕ) : c.joint n m ≫ c.both = c.joint (n+1) (m+1) := by
  apply pullback.hom_ext
  · rw [Category.assoc,show c.both ≫ c.left = _ from pullback.lift_fst ..,
      ← Category.assoc,c.joint_left,c.joint_left]; rfl
  · rw [Category.assoc,show c.both ≫ c.right = _ from pullback.lift_snd ..,
      ← Category.assoc,c.joint_right,c.joint_right]; rfl

theorem joint_diag (n b : ℕ) : morphismIterate c.f n ≫ c.joint 0 b = c.joint n (n+b) := by
  apply pullback.hom_ext
  · rw [Category.assoc,c.joint_left,c.joint_left,iterate_add_hom,Nat.add_zero]
  · rw [Category.assoc,c.joint_right,c.joint_right,iterate_add_hom]

def grid : c.PairGrid c.square where
  pair n m := c.joint n m c.x
  F := c.both
  cont := c.both.continuous
  step n m := by rw [← Scheme.Hom.comp_apply,c.joint_step]
  graph b := c.joint 0 b
  graph_cont b := (c.joint 0 b).continuous
  diag b n := by rw [orb,← iterate_apply,← Scheme.Hom.comp_apply,c.joint_diag]

theorem pair_left (n m : ℕ) : c.left (c.grid.pair n m) = c.orb n := by
  change c.left (c.joint n m c.x) = _
  rw [← Scheme.Hom.comp_apply,c.joint_left,iterate_apply]
  rfl

theorem pair_right (n m : ℕ) : c.right (c.grid.pair n m) = c.orb m := by
  change c.right (c.joint n m c.x) = _
  rw [← Scheme.Hom.comp_apply,c.joint_right,iterate_apply]
  rfl

end Candidate
end DML
