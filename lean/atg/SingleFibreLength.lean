module
public import FibreLength
public import FlatProjection

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped ENat

theorem singleton_length {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : Y ⟶ Sp K) [IsProjective π] (f : X ⟶ Y) [IsFinite f] [Flat f] [IsDominant f]
    (x : X) (hx : IsClosed {f x}) (hs : (⇑f) ⁻¹' {f x} = {x}) :
    localLength f x = (coverDegree f : ℕ∞) := by
  classical
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let i := pointOfClosedPoint π (f x) hx
  have : IsClosedImmersion (i ≫ π) := by rw [pointOfClosedPoint_comp]; infer_instance
  have : IsClosedImmersion i := .of_comp _ π
  let k : Sp K := IsLocalRing.closedPoint K
  let j := pullback.fst f i
  let g := pullback.snd f i
  have he : i k = f x := pointOfClosedPoint_apply ..
  have := g.finite_of_isFinite_field
  let _ := Fintype.ofFinite (pullback f i : Scheme)
  have eq : (coverDegree f : ℕ∞) =
      ∑ z : (pullback f i : Scheme), localLength f (j z) := by
    rw [← rank_eq_degree f (i k), ← Scheme.Hom.finrank_pullback_snd f i k,g.finrank_field]
    exact Finset.sum_congr rfl fun z _ => (fibre_length f i z).symm
  obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback x k he.symm
  have hj (w : (pullback f i : Scheme)) : j w = x := by
    have hw : f (j w) = f x := by
      rw [← he, ← Subsingleton.elim (g w) k]
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans
        ((congrArg (fun h : pullback f i ⟶ Y => h w) (pullback.condition : j ≫ f = g ≫ i)).trans
          (Scheme.Hom.comp_apply _ _ _))
    have : j w ∈ (⇑f) ⁻¹' {f x} := hw
    rw [hs] at this
    exact this
  have hu (w : (pullback f i : Scheme)) : w = z :=
    j.isEmbedding.injective ((hj w).trans hz.symm)
  rw [eq]
  have : (∑ w : (pullback f i : Scheme), localLength f (j w)) = localLength f (j z) := by
    apply Finset.sum_eq_single z
    · intro w _ hw
      exact (hw (hu w)).elim
    · simp
  rw [this,hz]

end DML.Ramification
