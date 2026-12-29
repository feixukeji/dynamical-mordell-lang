module

public import BranchApproximation

/-! Remove the uniformizer powers from a monomial pullback relation.
The leftover equation is between units, including the error made in
the choice of the source parameter. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing IsDiscreteValuationRing
open scoped ENat
variable {K A R S : Type} [Field K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]

theorem factor_index {e d a k : ℕ} (he : 0 < e) (h : d*a = e*k) :
    e / e.gcd d ∣ a := by
  have hg := Nat.gcd_pos_of_pos_left d he
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  refine ⟨k, Nat.eq_of_mul_eq_mul_left hg ?_⟩
  rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right e d),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left e d),h]

theorem parameter_power {p : S} (hp : Irreducible p)
    (G : S →+* R) {e : ℕ} (he : 0 < e)
    {t : R} (ht : Irreducible t) {w : R} (hw : IsUnit w)
    (hT : G p = t^e * w)
    {d : ℕ} {x : R} (hx : x ≠ 0) (hm : x ∈ maximalIdeal R)
    {r : S} {v : R} (hv : IsUnit v) (h : x^d = G r * v) :
    ∃ (a k : ℕ) (u : R) (b : S), 0 < a ∧ e / e.gcd d ∣ a ∧
      IsUnit u ∧ IsUnit b ∧ x = t^a * u ∧ u^d = w^k * G b * v := by
  have hr : r ≠ 0 := fun hr => pow_ne_zero d hx (by rw [h,hr,map_zero,zero_mul])
  obtain ⟨a,ha⟩ := associated_pow_irreducible hx ht
  obtain ⟨u,hu⟩ := ha.symm
  obtain ⟨k,hk⟩ := associated_pow_irreducible hr hp
  obtain ⟨b,hb⟩ := hk.symm
  have ha' : 0 < a := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,pow_zero,one_mul] at hu
    exact (mem_nonunits_iff.mp hm) (hu ▸ u.isUnit)
  have eq : t^(d*a) * u.val^d = t^(e*k) * (w^k * G b.val * v) := by
    rw [Nat.mul_comm d a,pow_mul,← mul_pow,hu,h,← hb,map_mul,map_pow,hT,mul_pow,pow_mul]
    simp only [mul_assoc]
  have hval := congrArg (addVal R) eq
  have hw' : IsUnit (w^k * G b.val * v) := ((hw.pow k).mul (b.isUnit.map G)).mul hv
  rw [addVal_mul,addVal_mul,ht.addVal_pow,ht.addVal_pow,
    addVal_eq_zero_iff.mpr (u.isUnit.pow d),addVal_eq_zero_iff.mpr hw',add_zero,add_zero] at hval
  have hd : d*a = e*k := Nat.cast_injective (R := ℕ∞) hval
  rw [hd] at eq
  exact ⟨a,k,u.val,b.val,ha',factor_index he hd,u.isUnit,b.isUnit,hu.symm,
    mul_left_cancel₀ (pow_ne_zero _ ht.ne_zero) eq⟩

end DML.Ramification
