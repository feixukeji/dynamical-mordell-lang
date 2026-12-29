module

public import StalkDifference
public import Mathlib.NumberTheory.Padics.RingHoms

/-! An intrinsic local backward criterion. Additive projections to ℤ_p
suffice for the target ring. There are no choices of analytic charts,
compactness hypotheses or regularity hypotheses on the source. -/
@[expose] public noncomputable section
namespace DML.Stalk
open Function IsLocalRing
open scoped fwdDiff

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable {p : ℕ} [Fact p.Prime]

def Deep (f : R →+* R) (x : R →+* S) : Prop :=
  ∀ d : ℕ, ∃ y : R →+* S, IsLocalHom y ∧ y.comp (f^d) = x

omit [IsLocalRing S] in
theorem project_bound (u : S →+ ℤ_[p]) (j : ℕ) {b : S} (hb : (p : S)^j ∣ b) :
    ‖(u b : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖^j := by
  obtain ⟨a,rfl⟩ := hb
  have he : u ((p:S)^j * a) = (p:ℤ_[p])^j * u a := by
    simpa only [nsmul_eq_mul,Nat.cast_pow] using u.map_nsmul (p^j) a
  rw [he,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one (u a))

theorem difference_bound (f : R →+* R) [IsLocalHom f] (x : R →+* S) (deep : Deep f x)
    {d : ℕ} (ram : maximalIdeal S ^ d ≤ Ideal.span {(p:S)})
    {m q : ℕ} (h : ∀ r, (f^(q+m)) r - (f^m) r ∈ maximalIdeal R ^ (1+d))
    (u : S →+ ℤ_[p]) (r : R) (j : ℕ) :
    ‖(Δ_[1]^[j] (fun i : ℕ => (u (x ((f^(q*i)) r)) : ℚ_[p]))) 0‖ ≤ ‖(p : ℚ_[p])‖^j := by
  let e := PadicInt.Coe.ringHom.toAddMonoidHom.comp (u.comp x.toAddMonoidHom)
  change ‖(Δ_[1]^[j] (fun i : ℕ => e ((f^(q*i)) r))) 0‖ ≤ _
  rw [forward_difference f e q r j 0,Nat.mul_zero,pow_zero]
  change ‖(u (x ((step f q)^[j] r)) : ℚ_[p])‖ ≤ _
  apply project_bound u
  obtain ⟨y,hy,eq⟩ := deep (m*j)
  have hm := maps_power y (d*j) (delayed_order f h r j)
  rw [pow_mul] at hm
  have hm' := Ideal.pow_right_mono ram j hm
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm'
  rw [← eq]
  exact hm'

/-- The local DML conclusion at a point admitting arbitrarily long
backward segments. The equations may be an arbitrary set of local germs. -/
theorem deep_dml [IsNoetherianRing R] [Finite (ResidueField R)]
    (hp : 2 < p) {d : ℕ} (ram : maximalIdeal S ^ d ≤ Ideal.span {(p:S)})
    (sep : ∀ a : S, (∀ u : S →+ ℤ_[p], u a = 0) → a = 0)
    (f : R →+* R) [IsLocalHom f] (x : R →+* S) (deep : Deep f x)
    (T : Set R) : PeriodicTail (fun n : ℕ => ∀ r ∈ T, x ((f^n) r) = 0) := by
  obtain ⟨m,q,hq,h⟩ := delayed_pair f d
  apply PeriodicTail.of_classes hq
  intro i
  let seq (t : T × (S →+ ℤ_[p])) (n : ℕ) : ℚ_[p] :=
    t.2 (x ((f^(q*n)) ((f^i.val) t.1.val)))
  have hh := Newton.padic_zeros hp seq fun t j =>
    difference_bound f x deep ram h t.2 ((f^i.val) t.1.val) j
  have he (n : ℕ) : (∀ r ∈ T, x ((f^(q*n+i.val)) r) = 0) ↔ ∀ t, seq t n = 0 := by
    simp only [seq,PadicInt.coe_eq_zero,pow_add]
    constructor
    · intro hx t
      change t.2 (x ((f^(q*n) * f^i.val) t.1.val)) = 0
      rw [hx _ t.1.property,map_zero]
    · intro hx r hr
      exact sep _ fun u => hx (⟨r,hr⟩,u)
  simp only [he]
  exact hh

end DML.Stalk
