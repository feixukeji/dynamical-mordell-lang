module

public import ApproximateGenerator
public import UnitRootLift

/-! At any prescribed precision choose the source parameter so
that the target parameter is its e-th power up to a unit congruent
to one. The parameter may depend on the precision. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing IsDiscreteValuationRing
open scoped ENat
variable {K A R S : Type} [Field K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
variable [Algebra K R] [CharZero K] [IsAlgClosed K]

theorem prepared_parameter (hr : ∀ a : R, ∃ k : K, a - algebraMap K R k ∈ maximalIdeal R)
    {v : R} {e : ℕ} (he : 0 < e) (hv : addVal R v = e) (N : ℕ) :
    ∃ t w : R, Irreducible t ∧ IsUnit w ∧ v = t^e * w ∧ w-1 ∈ maximalIdeal R^N := by
  obtain ⟨q,hq⟩ := exists_irreducible R
  have h : Associated (q^e) v :=
    (addVal_eq_iff_associated _ _).mp ((hq.addVal_pow _).trans hv.symm)
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,ha,ha'⟩ := root_approx hr u.isUnit he N
  let b := ha.unit^e
  have hb : b.val = a^e := by simp [b]
  let w := b⁻¹ * u
  have hq' : Irreducible (q*a) := Associated.irreducible (show Associated q (q*a) from
    ⟨ha.unit,rfl⟩) hq
  refine ⟨q*a,w.val,hq',w.isUnit,?_,?_⟩
  · rw [← hu,mul_pow,mul_assoc,← hb,← Units.val_mul]
    simp [w]
  · have hh : w.val - 1 = (b⁻¹).val * (u.val - b.val) := by
      rw [mul_sub,Units.inv_mul]; rfl
    rw [hh,hb]
    exact Ideal.mul_mem_left _ _ ha'

variable {e d n : ℕ} {p : S} {t w : R} {G : S →+* R}

omit [IsAlgClosed K] in
theorem approximate_parameter
    (hr : ∀ a : R, ∃ k : K, a - algebraMap K R k ∈ maximalIdeal R)
    (hp : Irreducible p) (he : 0 < e) (hd : 0 < d) (ht : Irreducible t)
    (hw : IsUnit w) (hT : G p = t^e * w)
    (B : Subalgebra K R) (hB : t^(e/e.gcd d) ∈ B) (hw' : w-1 ∈ maximalIdeal R ^ n)
    (hG : ∀ a : S, Near B n (G a))
    {x : R} (hm : x ∈ maximalIdeal R)
    (h : ∃ (r : S) (v : R), IsUnit v ∧ Near B n v ∧ x^d = G r * v) :
    Near B (n+1) x := by
  by_cases hx : x = 0
  · rw [hx]; exact Near.exact_mem B.zero_mem
  obtain ⟨r,v,hv,hv',heq⟩ := h
  obtain ⟨a,k,u,b,ha,had,hu,_,hxu,he'⟩ := parameter_power hp G he ht hw hT hx hm hv heq
  have hwB : Near B n w := ⟨1,B.one_mem,hw'⟩
  have hu' : Near B n (u^d) := by
    rw [he']
    exact ((hwB.pow k).mul (hG b)).mul hv'
  obtain ⟨c,hc,hu0⟩ := residue_of_unit hu hr
  have huB : Near B n u := unit_root_near B hd hc hu0 hu'
  have htB : t^a ∈ B := by
    obtain ⟨k,rfl⟩ := had
    rw [pow_mul]; exact B.pow_mem hB _
  have ht0 : t^a ∈ maximalIdeal R := mem_nonunits_iff.mpr
    (fun h => ht.not_isUnit ((isUnit_pow_iff ha.ne').mp h))
  rw [hxu]
  exact Near.improve (Near.exact_mem htB) ht0 huB

end DML.Ramification
