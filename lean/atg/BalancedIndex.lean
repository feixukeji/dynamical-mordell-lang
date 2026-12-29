module

public import TangentIndex

/-! If the source transverse d-th power and the pulled transverse
coordinate both have precisely the order of the boundary parameter,
then the branch index divides d even in the presence of a linear
boundary error. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing IsDiscreteValuationRing
open scoped ENat
variable {K A R S : Type} [Field K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]

variable [Algebra K R] [CharZero K] [IsAlgClosed K]
    [CommRing A] [IsLocalRing A]

theorem balanced_index (ι : K →+* A) (σ : K →+* S)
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
    {a b : A} (ha : IsUnit a) {t : S} (ht : G t = F (a*y^d + x*b))
    (hn : F x ≠ 0) (hy : Associated (F x) (F y^d)) (hb : Associated (G t) (F x)) :
    e ∣ d := by
  have hmx : F x ∈ maximalIdeal R := by
    change x ∈ Ideal.comap F (maximalIdeal R)
    rw [maximalIdeal_comap,hm]
    exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  have hmy : F y ∈ maximalIdeal R := by
    change y ∈ Ideal.comap F (maximalIdeal R)
    rw [maximalIdeal_comap,hm]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  obtain ⟨s,u,hu,hu'⟩ := hx
  obtain ⟨r,hr⟩ := hb
  have hgt : G t ≠ 0 := fun h => hn (by rw [← hr,h,zero_mul])
  obtain ⟨c,hc⟩ := ratio_power G (hr.symm.trans (mul_comm ..)) hgt (hu.map F)
    isUnit_one hu' (show G (t^d) = G t^d * 1 by rw [map_pow,mul_one])
  rw [mul_one] at hc
  obtain ⟨v,hv⟩ := hy
  have htv : F y^d = G t * (r.val*v.val) := by rw [← mul_assoc,hr,hv]
  have hcoeff : 1 - r.val * F b = F a * (r.val*v.val) := by
    apply mul_left_cancel₀ hgt
    rw [mul_sub,mul_one,← mul_assoc,hr,mul_left_comm,← htv]
    rw [ht,map_add,map_mul,map_mul,map_pow,add_sub_cancel_right]
  apply index_of_lifting σ F G hG hrS hrR hgen hp he hd hT (fun _ _ => True)
    (fun _ => trivial)
  intro B n low _ lift
  have htar : Near B n (G c) := by
    obtain ⟨k,hk⟩ := hrS c
    have hmem : G (c - σ k) ∈ maximalIdeal R := by
      change c - σ k ∈ Ideal.comap G (maximalIdeal R)
      rwa [maximalIdeal_comap]
    have hg := lift _ hmem ⟨(c-σ k)^d,1,isUnit_one,Near.exact_mem B.one_mem,
      by rw [map_pow,mul_one]⟩
    have he := (hg.weaken (Nat.le_succ n)).add (Near.scalar B n k)
    rwa [map_sub,hG,sub_add_cancel] at he
  obtain ⟨k,hk,hk'⟩ := residue_of_unit r.isUnit hrR
  have hnr : Near B n r.val := unit_root_near B hd hk hk' (by rw [hc]; exact htar.mul (low u))
  have hna := ha.map F
  have hnv : Near B n (r.val*v.val) := by
    have ht' := (Near.exact_mem (n := n) B.one_mem).sub (hnr.mul (low b))
    have h := ((low a).inv_unit hrR hna.mul_val_inv).mul ht'
    rwa [hcoeff,← mul_assoc,hna.val_inv_mul,one_mul] at h
  have hx' := lift _ hmx ⟨s,F u,hu.map F,low u,hu'⟩
  have hy' := lift _ hmy ⟨t,_,r.isUnit.mul v.isUnit,hnv,htv⟩
  exact ⟨near_parameters F B ι hF hrA hm low hmx hmy hx' hy',trivial⟩

end DML.Ramification
