module

public import ContractedJacobian

/-! Height-one local rings and orders of principal ideals. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory IsLocalRing IsDiscreteValuationRing
open OAI.NumberTheory.Vojta.Geometry

theorem dvr_of_embedding_dim (R : Type) [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (he : embeddingDim R = 1) : IsDiscreteValuationRing R := by
  have hn : ¬ IsField R := by
    intro h
    have e := ringKrullDim_eq_zero_of_isField h
    rw [IsRegularLocalRing.dim_eq,he,Nat.cast_one] at e
    exact one_ne_zero e
  exact ((IsDiscreteValuationRing.TFAE R hn).out 6 1).mp he

theorem dvr_prime {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] {K : Type} [Field K] {q : Y ⟶ Sp K}
    (w : SmoothN q 2) (y : Y) (hy : Order.height y = 1) :
    IsDiscreteValuationRing (Y.Os y) := by
  have := w.smooth
  have := q.isRegularLocalRing y
  apply dvr_of_embedding_dim
  have e := q.rdim_eq y
  rw [w.rdim,hy,Scheme.coheight_of_regular] at e
  have e' : 2 = 1 + embeddingDim (Y.Os y) := by exact_mod_cast e
  omega

variable {B : Type} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]

theorem val_pow_mem (x : B) (n : ℕ) :
    x ∈ maximalIdeal B ^ n ↔ (n : ℕ∞) ≤ addVal B x := by
  obtain ⟨p,hp⟩ := exists_irreducible B
  rw [hp.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    ← addVal_le_iff_dvd,hp.addVal_pow]

theorem span_of_val (J : B) {t : ℕ} (ht : addVal B J = t) :
    Ideal.span {J} = maximalIdeal B ^ t := by
  obtain ⟨p,hp⟩ := exists_irreducible B
  rw [hp.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton,
    ← addVal_eq_iff_associated,ht,hp.addVal_pow]

theorem order_comparison (J : B) (hn : J ≠ 0) (hu : ¬ IsUnit J)
    (m : ℕ) (G : B)
    (bound : ∀ t : ℕ, Ideal.span {J} = maximalIdeal B ^ t →
      G ∉ maximalIdeal B ^ (m * (t+1) + 1)) :
    ∃ t : ℕ, addVal B J = t ∧ 1 ≤ t ∧ addVal B G ≤ ↑(m * (t+1)) ∧
      m * (t+1) ≤ 2*m*t ∧ G ∣ J ^ (2*m) := by
  let t := (addVal B J).toNat
  have ht : addVal B J = t := (ENat.natCast_toNat (mt addVal_eq_top_iff.mp hn)).symm
  have hp : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun e =>
    hu (addVal_eq_zero_iff.mp (by rw [ht,e,Nat.cast_zero]))
  have hle : addVal B G ≤ ↑(m * (t+1)) := by
    by_contra! h
    apply bound t (span_of_val J ht)
    rw [val_pow_mem,Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr h
  have hm : m * (t+1) ≤ 2*m*t := by
    calc
      _ ≤ m * (2*t) := Nat.mul_le_mul_left m (by omega)
      _ = _ := by ring
  refine ⟨t,ht,hp,hle,hm,?_⟩
  rw [← addVal_le_iff_dvd,addVal_pow,ht,nsmul_eq_mul,← Nat.cast_mul]
  exact hle.trans (by exact_mod_cast hm)

end DML.Ramification
