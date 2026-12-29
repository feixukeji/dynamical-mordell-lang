module

public import MonomialIndex
public import NearDivision
public import RatioPower

/-! Write x = r y^q on the normalized branch, with r vanishing.
Even when the second parameter is only a power modulo an error
in x times the (d-q)-th power of the point ideal, the two
transformed unit factors can still be lifted simultaneously. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing IsDiscreteValuationRing
open scoped ENat
variable {K A R S : Type} [Field K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
variable [Algebra K R] [CharZero K] [IsAlgClosed K]
    [CommRing A] [IsLocalRing A]

theorem tangent_index (ι : K →+* A) (σ : K →+* S)
    (F : A →+* R) [IsLocalHom F] (G : S →+* R) [IsLocalHom G]
    (hF : ∀ k : K, F (ι k) = algebraMap K R k)
    (hG : ∀ k : K, G (σ k) = algebraMap K R k)
    (hrA : ∀ a : A, ∃ k : K, a - ι k ∈ maximalIdeal A)
    (hrS : ∀ a : S, ∃ k : K, a - σ k ∈ maximalIdeal S)
    (hrR : ∀ a : R, ∃ k : K, a - algebraMap K R k ∈ maximalIdeal R)
    (hgen : ∀ r : R, ∃ a b : A, F b ≠ 0 ∧ r * F b = F a)
    {x y : A} (hm : maximalIdeal A = Ideal.span {x} ⊔ Ideal.span {y})
    {p : S} (hp : Irreducible p) {e d : ℕ} (he : 0 < e) (hd : 0 < d)
    (hT : addVal R (G p) = e) (hx : PowerRelation F G d x)
    {q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    {a b : A} (ha : IsUnit a) (hb : b ∈ maximalIdeal A^(d-q))
    {t : S} (ht : G t = F (a*y^d + x*b))
    {r : R} (hr : r ∈ maximalIdeal R) (hxy : F x = r * F y ^ q)
    (hy : F y ≠ 0) : e ∣ d := by
  have eq : F x = (r * F y ^ (q-1)) * F y := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hq,hxy]
  obtain ⟨b',hb',hnear⟩ := factor_near (K := K) F hm eq hb
  let V := F a + r*b'
  have hv : IsUnit V := by
    by_contra hn
    have hh := (maximalIdeal R).sub_mem (mem_nonunits_iff.mpr hn)
      (Ideal.mul_mem_right b' (maximalIdeal R) hr)
    rw [show V - r*b' = F a from add_sub_cancel_right _ _] at hh
    exact (mem_nonunits_iff.mp hh) (ha.map F)
  have heq : G t = F y^d * V := by
    rw [ht,map_add,map_mul,map_mul,map_pow,hxy,hb']
    unfold V
    rw [mul_add,show r * F y ^ q * (F y ^ (d-q) * b') =
      r * b' * (F y ^ q * F y ^ (d-q)) by ring,← pow_add,Nat.add_sub_of_le hqd]
    ring
  have hq' : G (t^q) = (F y^q)^d * V^q := by
    rw [map_pow,heq,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm d q]
  obtain ⟨s,u,hu,hx'⟩ := hx
  obtain ⟨c,hc⟩ := ratio_power G hxy (pow_ne_zero _ hy) (hu.map F) (hv.pow q) hx' hq'
  have hmx : F x ∈ maximalIdeal R := by
    rw [hxy]; exact Ideal.mul_mem_right _ _ hr
  have hmy : F y ∈ maximalIdeal R := by
    change y ∈ Ideal.comap F (maximalIdeal R)
    rw [maximalIdeal_comap,hm]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  apply index_of_lifting σ F G hG hrS hrR hgen hp he hd hT (fun B n => Near B n r)
    (fun B => Near.initial B r)
  intro B n low hnr lift
  have hnv : Near B n V :=
    (low a).add (hnr.mul (hnear B n low (hnr.mul ((low y).pow _))))
  have hnx := lift _ hmx ⟨s,F u,hu.map F,low u,hx'⟩
  have hny := lift _ hmy ⟨t,↑hv.unit⁻¹,(hv.unit⁻¹).isUnit,
    hnv.inv_unit hrR hv.mul_val_inv,by rw [heq,mul_assoc,hv.mul_val_inv,mul_one]⟩
  exact ⟨near_parameters F B ι hF hrA hm low hmx hmy hnx hny,
    lift _ hr ⟨c,_,(hu.map F).mul (hv.pow q),(low u).mul (hnv.pow q),hc⟩⟩

end DML.Ramification
