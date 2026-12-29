module

public import BranchPowerUnit
public import PowerSubring

/-! If all elements of a two-parameter local image are approximable
by polynomials in an h-th power of a uniformizer, and the image
generates the fraction field, then h must be one. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing IsDiscreteValuationRing
open scoped ENat
variable {K A R S : Type} [Field K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
variable [Algebra K R] [CommRing A] [IsLocalRing A] (F : A →+* R)

omit [IsLocalRing A] in
theorem index_one {h : ℕ} (hh : 0 < h)
    (hgen : ∀ r : R, ∃ a b : A, F b ≠ 0 ∧ r * F b = F a)
    (happrox : ∀ n : ℕ, ∃ t : R, Irreducible t ∧
      ∀ a : A, Near (Algebra.adjoin K ({t^h} : Set R)) n (F a)) : h = 1 := by
  have hv (a : A) (ha : F a ≠ 0) : h ∣ (addVal R (F a)).toNat := by
    obtain ⟨t,ht,he⟩ := happrox ((addVal R (F a)).toNat+1)
    exact order_near_power (K := K) ht hh ha (he a)
  obtain ⟨u,hu⟩ := exists_irreducible R
  obtain ⟨a,b,hb,he⟩ := hgen u
  have ha := he ▸ mul_ne_zero hu.ne_zero hb
  have hup : addVal R u = 1 := by simpa using hu.addVal_pow 1
  have e : (addVal R (F a)).toNat = 1 + (addVal R (F b)).toNat := by
    rw [← he,addVal_mul,hup,ENat.toNat_add (by simp) (mt addVal_eq_top_iff.mp hb)]
    simp
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_left (hv b hb)).mp (e ▸ hv a ha))

theorem near_parameters (B : Subalgebra K R) (ι : K →+* A)
    (hF : ∀ k : K, F (ι k) = algebraMap K R k)
    (hr : ∀ a : A, ∃ k : K, a - ι k ∈ maximalIdeal A)
    {x y : A} (hm : maximalIdeal A = Ideal.span {x} ⊔ Ideal.span {y})
    {n : ℕ} (hn : ∀ a : A, Near B n (F a))
    (hx : F x ∈ maximalIdeal R) (hy : F y ∈ maximalIdeal R)
    (hx' : Near B (n+1) (F x)) (hy' : Near B (n+1) (F y))
    (a : A) : Near B (n+1) (F a) := by
  obtain ⟨k,hk⟩ := hr a
  rw [hm] at hk
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp hk
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hb
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hc
  rw [sub_eq_iff_eq_add.mp he.symm,map_add,map_add,map_mul,map_mul,hF]
  exact ((hx'.improve hx (hn b)).add (hy'.improve hy (hn c))).add (Near.scalar _ _ _)

theorem residue_of_unit {v : R} (hv : IsUnit v)
    (hr : ∀ a : R, ∃ k : K, a - algebraMap K R k ∈ maximalIdeal R) :
    ∃ k : K, k ≠ 0 ∧ v - algebraMap K R k ∈ maximalIdeal R := by
  obtain ⟨k,hk⟩ := hr v
  refine ⟨k,?_,hk⟩
  intro h
  rw [h,map_zero,sub_zero] at hk
  exact (mem_nonunits_iff.mp hk) hv

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem adjoin_multiple (t : R)
    {h k : ℕ} (hd : h ∣ k) :
    t^k ∈ Algebra.adjoin K ({t^h} : Set R) := by
  obtain ⟨m,rfl⟩ := hd
  rw [pow_mul]
  exact (Algebra.adjoin K ({t^h} : Set R)).pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) m

end DML.Ramification
