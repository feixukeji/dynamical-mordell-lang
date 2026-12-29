module

public import BranchMonomial
public import BranchVanishing

/-! Compare a sum of local prime factors with the contact order
measured on the smooth normalization. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}
open IsLocalRing IsDiscreteValuationRing
open scoped ENat

variable {C : Scheme.{0}} (ν : C ⟶ X) (z : C)

def contactOrder (t : X.Raw) : ℕ := (vanishing (ν.rawMap t) z).toNat

theorem order_value [IsDomain (C.Os z)] [IsDiscreteValuationRing (C.Os z)]
    (t : X.Raw) (hn : ν.rawMap t z ≠ 0) :
    addVal (C.Os z) (ν.mapOs z (t (ν z))) = (contactOrder ν z t : ℕ∞) := by
  let R := C.Os z
  let a := ν.rawMap t z
  let k := (addVal R a).toNat
  have he : addVal R a = (k:ℕ∞) := (ENat.natCast_toNat (mt addVal_eq_top_iff.mp hn)).symm
  change addVal R a = ↑(Module.length R (R ⧸ Ideal.span {a})).toNat
  rw [span_of_val _ he,length_quotient_pow_maximalIdeal,ENat.toNat_natCast,he]

theorem order_min [IsDomain (C.Os z)] [IsDiscreteValuationRing (C.Os z)]
    {s a b : X.Raw} (hs : ν.rawMap s z ≠ 0)
    (ha : ν.rawMap a z ≠ 0) (hb : ν.rawMap b z ≠ 0)
    (h : s (ν z) ∈ Ideal.span {a (ν z)} ⊔ Ideal.span {b (ν z)}) :
    min (contactOrder ν z a) (contactOrder ν z b) ≤ contactOrder ν z s := by
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
  have huv := addVal_add (a := ν.mapOs z u) (b := ν.mapOs z v)
  have hu' := addVal_le_iff_dvd.mpr (map_dvd (ν.mapOs z) (Ideal.mem_span_singleton.mp hu))
  have hv' := addVal_le_iff_dvd.mpr (map_dvd (ν.mapOs z) (Ideal.mem_span_singleton.mp hv))
  have hh := (min_le_min hu' hv').trans huv
  rw [← map_add,he,order_value ν z a ha,order_value ν z b hb,order_value ν z s hs] at hh
  rcases min_le_iff.mp hh with hl|hl
  · exact min_le_of_left_le (by exact_mod_cast hl)
  · exact min_le_of_right_le (by exact_mod_cast hl)

theorem order_prod [IsDomain (C.Os z)] [IsDiscreteValuationRing (C.Os z)]
    {n : ℕ} {s : X.Raw} (r : Fin n → X.Raw)
    (hs : ν.rawMap s z ≠ 0) (hr : ∀ i, ν.rawMap (r i) z ≠ 0)
    (h : Associated (s (ν z)) (∏ i, r i (ν z))) :
    contactOrder ν z s = ∑ i, contactOrder ν z (r i) := by
  have e := (addVal_eq_iff_associated _ _).mpr (h.map (ν.mapOs z))
  rw [map_prod,order_value ν z s hs] at e
  have hprod (U : Finset (Fin n)) :
      addVal (C.Os z) (∏ i ∈ U, ν.mapOs z (r i (ν z))) =
        ∑ i ∈ U, (contactOrder ν z (r i) : ℕ∞) := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert i U hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,addVal_mul,ih,order_value ν z _ (hr i)]
  rw [hprod,← Nat.cast_sum] at e
  exact Nat.cast_injective (R := ℕ∞) e

variable {Y : Scheme.{0}} (v : Y ⟶ X) (f : X ⟶ X) (u : C ⟶ Y) [Flat u]
    (he : u ≫ v = ν ≫ f)

include he in
theorem contact_pull (t : X.Raw) :
    contactOrder ν z (f.rawMap t) =
      (localLength u z).toNat * contactOrder v (u z) t := by
  have h := congrArg (fun g => Scheme.Hom.rawMap g t) he
  rw [Scheme.Hom.comp_rawMap u v,Scheme.Hom.comp_rawMap ν f,
    RingHom.comp_apply,RingHom.comp_apply] at h
  rw [contactOrder,← h,pull_vanishing,ENat.toNat_mul,mul_comm,contactOrder]

end DML.Ramification
