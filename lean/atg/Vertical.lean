module

public import OrbitPairs

/-! The first step of the deletion lemma for arbitrary nonconstant
maps defined on an open. A repeated vertical layer forces equality
on a graph of an iterate, contrary to total density. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] {Y : Scheme.{0}}

def Vertical {X : Scheme.{0}} {U : X.Opens} (v : U.toScheme ⟶ Y) (C : Set X) : Prop :=
  ∀ a b : U.toScheme, U.ι a ∈ C → U.ι b ∈ C → v a = v b

namespace Candidate
variable (c : Candidate K) (s : sectionsOf c.π) (z : Sp K) (hx : s.val z = c.x)
    {U : c.X.Opens} (ρ : Y ⟶ Sp K) [IsSeparated ρ] (v : U.toScheme ⟶ Y)
    (hv : v ≫ ρ = U.ι ≫ c.π)
include hx hv

theorem relation_of_open :
    ∃ R : Set c.square, IsClosed R ∧
      ∀ n m, c.grid.pair n m ∈ R ↔
        ∀ (hn : c.orb n ∈ U) (hm : c.orb m ∈ U), v ⟨c.orb n,hn⟩ = v ⟨c.orb m,hm⟩ := by
  let V := (c.left ⁻¹ᵁ U) ⊓ (c.right ⁻¹ᵁ U)
  have h₁ : range (V.ι ≫ c.left) ⊆ range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨w,rfl⟩
    exact w.property.1
  have h₂ : range (V.ι ≫ c.right) ⊆ range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨w,rfl⟩
    exact w.property.2
  let l := IsOpenImmersion.lift U.ι _ h₁
  let r := IsOpenImmersion.lift U.ι _ h₂
  have hl : l ≫ U.ι = V.ι ≫ c.left := IsOpenImmersion.lift_fac ..
  have hr : r ≫ U.ι = V.ι ≫ c.right := IsOpenImmersion.lift_fac ..
  have hvl : (l ≫ v) ≫ ρ = V.ι ≫ c.left ≫ c.π := by
    rw [Category.assoc,hv,← Category.assoc,hl,Category.assoc]
  have hb : (l ≫ v) ≫ ρ = (r ≫ v) ≫ ρ := by
    rw [hvl,Category.assoc,hv,← Category.assoc r,hr,Category.assoc]
    exact congrArg (V.ι ≫ ·) pullback.condition
  obtain ⟨D,hD,eq,he⟩ := closed_coincidence ρ (l ≫ v) (r ≫ v) hb
  refine ⟨(V.ι '' Dᶜ)ᶜ,(V.ι.isOpenMap _ hD.isOpen_compl).isClosed_compl,fun n m => ?_⟩
  have el (w : V.toScheme) (hw : V.ι w = c.grid.pair n m) :
      U.ι (l w) = c.orb n := by
    rw [← Scheme.Hom.comp_apply,hl,Scheme.Hom.comp_apply,hw,c.pair_left]
  have er (w : V.toScheme) (hw : V.ι w = c.grid.pair n m) :
      U.ι (r w) = c.orb m := by
    rw [← Scheme.Hom.comp_apply,hr,Scheme.Hom.comp_apply,hw,c.pair_right]
  constructor
  · intro h hn hm
    have hmem : c.grid.pair n m ∈ V := by
      change c.left _ ∈ U ∧ c.right _ ∈ U
      rw [c.pair_left,c.pair_right]
      exact ⟨hn,hm⟩
    let w : V.toScheme := ⟨_,hmem⟩
    have hd : w ∈ D := Classical.byContradiction fun h' => h ⟨w,h',rfl⟩
    have hlw : l w = ⟨c.orb n,hn⟩ := U.ι.isEmbedding.injective (el w rfl)
    have hrw : r w = ⟨c.orb m,hm⟩ := U.ι.isEmbedding.injective (er w rfl)
    rw [← hlw,← hrw]
    exact eq w hd
  · rintro h ⟨w,hw,ew⟩
    let a := s.val ≫ c.joint n m
    have ez : a z = V.ι w := by
      unfold a
      rw [ew,Scheme.Hom.comp_apply,hx]; rfl
    have hsub : range a ⊆ range V.ι := by
      rintro _ ⟨z',rfl⟩
      rw [Subsingleton.elim z' z,ez]
      exact mem_range_self _
    let u := IsOpenImmersion.lift V.ι a hsub
    have hu : u ≫ V.ι = a := IsOpenImmersion.lift_fac ..
    have huz : u z = w := V.ι.isEmbedding.injective (by rw [← Scheme.Hom.comp_apply,hu,ez])
    apply hw
    rw [← huz]
    apply he
    · rw [hvl,← Category.assoc,hu]
      unfold a
      rw [Category.assoc,← Category.assoc (c.joint n m),c.joint_left,iterate_over _ _ c.over,
        s.property]
    · rw [huz,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
      have hn : c.orb n ∈ U := (el w ew) ▸ (l w).property
      have hm : c.orb m ∈ U := (er w ew) ▸ (r w).property
      rw [show l w = ⟨c.orb n,hn⟩ from U.ι.isEmbedding.injective (el w ew),
        show r w = ⟨c.orb m,hm⟩ from U.ι.isEmbedding.injective (er w ew)]
      exact h hn hm

omit [IsSeparated ρ] in
theorem value_closed (n : ℕ) (hn : c.orb n ∈ U) : IsClosed {v ⟨c.orb n,hn⟩} := by
  obtain ⟨a,ha⟩ := c.orbit_sections s z hx n
  have hs : range a.val ⊆ range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨w,rfl⟩
    rw [Subsingleton.elim w z,ha]
    exact hn
  let b := IsOpenImmersion.lift U.ι a.val hs
  have hb : b ≫ U.ι = a.val := IsOpenImmersion.lift_fac ..
  have he : b z = ⟨c.orb n,hn⟩ := U.ι.isEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply,hb,ha]; rfl)
  have hi : IsClosedImmersion (b ≫ v) := isClosedImmersion_of_comp_eq_id ρ _
    (by rw [Category.assoc,hv,← Category.assoc,hb,a.property])
  have hr : range (b ≫ v) = {v ⟨c.orb n,hn⟩} := by
    apply Subset.antisymm
    · rintro _ ⟨w,rfl⟩
      rw [Subsingleton.elim w z,Scheme.Hom.comp_apply,he]
      exact rfl
    · exact singleton_subset_iff.mpr ⟨z,by rw [Scheme.Hom.comp_apply,he]⟩
  rw [← hr]
  exact (b ≫ v).isClosedMap.isClosed_range

/-- Any nonconstant morphism on an open to a separated target is
constant on a sparse set of backward curves, including layers wholly
outside the domain. The domain need not be invariant. -/
theorem sparse_vertical (hnc : ¬ Vertical v univ) :
    Sparse (fun i => Vertical v (c.chain.layer i).carrier) := by
  have := c.square_noetherian
  obtain ⟨R,hR,he⟩ := c.relation_of_open s z hx ρ v hv
  let E : Set c.X := (U : Set c.X)ᶜ
  have hne : E ≠ univ := by
    intro h
    exact hnc fun w => False.elim ((h.ge (mem_univ (U.ι w))) w.property)
  suffices h : Sparse (c.grid.contains R) by
    refine h.mono fun i hi n m hn hm => (he n m).mpr fun h₁ h₂ => ?_
    exact hi _ _ hn hm
  apply c.grid.sparse_relation hR U.isOpen.isClosed_compl hne
  · intro i j k hi hj hk hij hjk
    exact (he i k).mpr fun a b => ((he i j).mp hij a (not_not.mp hj)).trans
      ((he j k).mp hjk (not_not.mp hj) b)
  · intro i _
    exact (he i i).mpr fun _ _ => rfl
  · intro i hi
    have hi' : c.orb i ∈ U := not_not.mp hi
    let y := v ⟨c.orb i,hi'⟩
    let D := v ⁻¹' ({y} : Set Y)
    have hc : IsClosed D := (c.value_closed s z hx ρ v hv i hi').preimage v.continuous
    refine ⟨(U.ι '' Dᶜ)ᶜ,(U.ι.isOpenMap _ hc.isOpen_compl).isClosed_compl,?_,?_⟩
    · intro eq
      have hh (w : U.toScheme) : v w = y := by
        by_contra hn
        exact (eq.ge (mem_univ (U.ι w))) ⟨w,hn,rfl⟩
      exact hnc fun a b _ _ => (hh a).trans (hh b).symm
    · rintro j h ⟨w,hw,hw'⟩
      have hj : c.orb j ∈ U := hw' ▸ w.property
      have eq : w = ⟨c.orb j,hj⟩ := U.ι.isEmbedding.injective hw'
      exact hw (show v w = y from eq.symm ▸ ((he i j).mp h hi' hj).symm)

end Candidate
end DML
