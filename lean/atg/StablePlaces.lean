module

public import MarkedModel

/-! A totally invariant boundary pulls back exactly along the
normalization maps. Its cardinalities stabilize and each place then
has a single inverse image, even among all points of the curve. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}
namespace NormalizedChain
variable {f : X ⟶ X} (c : NormalizedChain π f) {D : Set X}
    (he : (⇑f) ⁻¹' D = D)
include he

theorem step_places (i : ℕ) : (⇑(c.step i)) ⁻¹' (c.places D i) = c.places D (i+1) := by
  ext z
  change c.ν i (c.step i z) ∈ D ↔ c.ν (i+1) z ∈ D
  rw [← Scheme.Hom.comp_apply,c.comm,Scheme.Hom.comp_apply]
  exact Set.ext_iff.mp he _

theorem places_image (i : ℕ) :
    (⇑(c.step i)) '' c.places D (i+1) = c.places D i := by
  rw [← c.step_places he i]
  exact image_preimage_eq _ (c.step i).surjective

theorem down_places (i n : ℕ) :
    (⇑(c.down i n)) ⁻¹' (c.places D i) = c.places D (i+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (⇑(c.step (i+n))) ⁻¹' ((⇑(c.down i n)) ⁻¹' (c.places D i)) = _
    rw [ih,c.step_places he]; rfl

theorem places_stable (h : c.MarkedLow D) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ k : ℕ,
      (c.places D (i+k)).ncard = (c.places D i).ncard ∧
      BijOn (c.down i k) (c.places D (i+k)) (c.places D i) ∧
      ∀ z ∈ c.places D (i+k), (⇑(c.down i k)) ⁻¹' {c.down i k z} = {z} := by
  let b (i : ℕ) := (c.places D i).ncard
  have hb : Monotone b := monotone_nat_of_le_succ fun i => by
    unfold b
    rw [← c.places_image he i]
    exact ncard_image_le (h (i+1)).1
  have hbd : BddAbove (range b) := ⟨2,by rintro _ ⟨i,rfl⟩; exact (h i).2.1⟩
  obtain ⟨N,hN⟩ := Nat.sSup_mem (range_nonempty b) hbd
  have eq (j) (hj : N ≤ j) : b j = sSup (range b) :=
    le_antisymm (le_csSup hbd (mem_range_self j)) (hN ▸ hb hj)
  refine ⟨N,?_⟩
  intro i hi k
  obtain ⟨_,_⟩ := c.finite_down i k
  have him : (⇑(c.down i k)) '' c.places D (i+k) = c.places D i := by
    rw [← c.down_places he]
    exact image_preimage_eq _ (c.down i k).surjective
  have hk : b (i+k) = b i := (eq _ (by omega)).trans (eq i hi).symm
  have hinj : InjOn (c.down i k) (c.places D (i+k)) :=
    injOn_of_ncard_image_eq (him ▸ hk.symm) (h _).1
  refine ⟨hk,⟨mapsTo_iff_image_subset.mpr him.le,hinj,him.ge⟩,?_⟩
  intro z hz
  ext y
  rw [mem_preimage,mem_singleton_iff,mem_singleton_iff]
  refine ⟨fun e => hinj ?_ hz e,fun e => e ▸ rfl⟩
  rw [← c.down_places he,mem_preimage,e]
  exact him.le (mem_image_of_mem _ hz)

end NormalizedChain
end DML.Ramification
