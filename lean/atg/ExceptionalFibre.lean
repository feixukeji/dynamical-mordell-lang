module

public import PolarizedRank

/-! For a finite map the points with singleton return fibre form a totally
invariant set. In degree greater than one they are all ramified. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped ENat

variable {X : Scheme.{0}} (f : X ⟶ X) [IsFinite f] [IsDominant f]

theorem unique_before {z : X} (hz : z ∈ exceptionalPoints f) {x y : X}
    (hx : f x = z) (hy : f y = z) : x = y := by
  obtain ⟨_,a,ha,he,hu⟩ := hz
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h (t : X) (ht : f t = z) : t = (⇑f)^[b] z := by
    obtain ⟨u,rfl⟩ := (show Surjective (⇑f) from f.surjective).iterate b t
    exact congrArg _ (hu u (by rw [iterate_succ_apply']; exact ht))
  exact (h x hx).trans (h y hy).symm

theorem exceptional_back {z : X} (hz : f z ∈ exceptionalPoints f) :
    z ∈ exceptionalPoints f := by
  obtain ⟨hc,a,ha,he,hu⟩ := hz
  have h (y : X) (hy : f y = f z) : y = z :=
    unique_before f ⟨hc,a,ha,he,hu⟩ hy rfl
  refine ⟨IntegralFibers.reflects_closed f z hc,a,ha,h _ ?_,?_⟩
  · rwa [← iterate_succ_apply' (⇑f),iterate_succ_apply]
  intro y hy
  apply h
  apply hu
  rw [← iterate_succ_apply,iterate_succ_apply',hy]

variable {K : Type} [Field K] [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Flat f]
include π

theorem full_length (x : X) (hx : IsClosed {f x}) (hu : ∀ y, f y = f x → y = x) :
    localLength f x = coverDegree f := by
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
  obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback x k he.symm
  have eq (w : (pullback f i : Scheme)) : w = z := by
    apply j.isEmbedding.injective
    rw [hz]
    apply hu
    rw [← Scheme.Hom.comp_apply,pullback.condition,Scheme.Hom.comp_apply,
      Subsingleton.elim (pullback.snd f i w) k,he]
  rw [← rank_eq_degree f (i k),← Scheme.Hom.finrank_pullback_snd f i k,g.finrank_field,
    Fintype.sum_eq_single z (fun w hw => (hw (eq w)).elim),← fibre_length f i,hz]

theorem exceptional_ramified (hd : 1 < coverDegree f) {z : X}
    (hz : z ∈ exceptionalPoints f) : ¬ f.EtaleAt z := by
  have he := exceptional_stable f hz 1
  have hL := full_length f π z (image_closed f hz.1)
    (fun y hy => unique_before f he hy rfl)
  intro ht
  rw [length_etale ht] at hL
  exact hd.ne (by exact_mod_cast hL)

end DML.Ramification
