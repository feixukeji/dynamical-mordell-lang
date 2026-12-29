module

public import InverseDepth

/-! At a periodic point the length of the pulled-back intersection
obeys an exact recurrence. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData
open scoped ENat

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ X)
    [IsFinite f] [Flat f] [IsDominant f]

theorem degree_iterate [IsLocallyNoetherian X] (k : ℕ) :
    letI := iterate_dominant f k
    coverDegree (morphismIterate f k) = coverDegree f ^ k := by
  suffices hh : ∀ z : X, letI := (finite_flat_iterate f k).1
                    letI := (finite_flat_iterate f k).2
                    (morphismIterate f k).finrank z = coverDegree f ^ k by
    let := iterate_dominant f k
    have := (finite_flat_iterate f k).1
    have := (finite_flat_iterate f k).2
    have : LocallyOfFinitePresentation (morphismIterate f k) :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    exact (rank_eq_degree _ (genericPoint X)).symm.trans (hh (genericPoint X))
  induction k with
  | zero =>
    intro z
    simp only [morphismIterate,pow_zero]
    rw [Scheme.Hom.finrank_eq_one_of_isIso]; rfl
  | succ k ih =>
    intro z
    have := (finite_flat_iterate f k).1
    have := (finite_flat_iterate f k).2
    have : LocallyOfFinitePresentation f :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    rw [morphismIterate,pow_succ']
    exact ((morphismIterate f k).finrank_comp f z (d := coverDegree f ^ k)
      (fun y _ => ih y)).trans (by rw [rank_eq_degree])

variable {K : Type} [Field K] [IsAlgClosed K] (π : X ⟶ Sp K) [IsProjective π]

include π in
theorem finite_local_length (z : X) (hz : IsClosed {z}) :
    localLength f z ≠ ⊤ :=
  ((length_degree π f z (image_closed f hz)).1.trans_lt (ENat.natCast_lt_top _)).ne

include π in
theorem strict_cycle_length {z : X} (hz : IsClosed {z}) {a : ℕ} (ha : (⇑f)^[a] z = z)
    (hy : ∃ y, (⇑f)^[a] y = z ∧ y ≠ z) :
    (localLength (morphismIterate f a) z).toNat < coverDegree f ^ a := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := iterate_dominant f a
  obtain ⟨_,_⟩ := finite_flat_iterate f a
  have he := (iterate_apply f a z).trans ha
  obtain ⟨y,hy,hne⟩ := hy
  have h := (length_degree π (morphismIterate f a) z (by rwa [he])).2 y
    (((iterate_apply f a y).trans hy).trans he.symm) hne
  rw [degree_iterate f a,← ENat.natCast_toNat (finite_local_length (morphismIterate f a) π z hz)] at h
  apply Nat.lt_of_succ_le
  exact_mod_cast h

def crossingLength (x z : X) (a k : ℕ) : ℕ∞ :=
  ((crossing f x a).comap (morphismIterate f k)).colength z

include π in
theorem finite_crossing_length {x : X} (hx : Order.height x = 1) {a : ℕ}
    (ha : (⇑f)^[a] x ≠ x) (z : X) (hz : IsClosed {z}) (k : ℕ) :
    crossingLength f x z a k ≠ ⊤ := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := iterate_dominant f k
  obtain ⟨_,_⟩ := finite_flat_iterate f k
  have ht := (crossing_finite π f hx ha (morphismIterate f k z)).ne
  have he := finite_local_length (morphismIterate f k) π z hz
  rw [crossingLength,colength_pull,← ENat.natCast_toNat ht,← ENat.natCast_toNat he,← Nat.cast_mul]
  exact ENat.natCast_ne_top _

omit [IsDominant f] [AlgebraicGeometry.IsIntegral X] in
theorem crossing_recurrence (x z : X) {a : ℕ} (ha : (⇑f)^[a] z = z) (k : ℕ) :
    crossingLength f x z a (k+a) =
      crossingLength f x z a k * localLength (morphismIterate f a) z := by
  have := (finite_flat_iterate f a).2
  rw [crossingLength,Nat.add_comm k a,← iterate_add_hom,comap_comp,colength_pull,
    iterate_apply,ha]
  rfl

end DML.Ramification
