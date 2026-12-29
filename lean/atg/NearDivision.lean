module

public import ApproximateGenerator

/-! Inverses of units have the same finite-precision approximation.
Factoring out a common branch parameter also preserves approximation
for quotients of elements of a power of the point ideal. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing IsDiscreteValuationRing
open scoped ENat
variable {K A R S : Type} [Field K] [CommRing R] [IsLocalRing R] [Algebra K R]

namespace Near
variable {B : Subalgebra K R} {n : ℕ} {x y : R}

theorem sub (hx : Near B n x) (hy : Near B n y) : Near B n (x-y) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := hy
  exact ⟨a-b,B.sub_mem ha hb,by rw [sub_sub_sub_comm]; exact Ideal.sub_mem _ he hf⟩

theorem inv_unit (hr : ∀ a : R, ∃ k : K, a - algebraMap K R k ∈ maximalIdeal R)
    (hx : Near B n x) (he : x*y = 1) : Near B n y := by
  obtain ⟨k,hk⟩ := hr y
  let c := algebraMap K R k
  have hc : 1 - c*x ∈ maximalIdeal R := by
    have hh : y*x = 1 := (mul_comm _ _).trans he
    rw [← hh,← sub_mul]
    exact Ideal.mul_mem_right _ _ hk
  have hrep : y = c + (1-c*x)*y := by rw [sub_mul,mul_assoc,he]; ring
  induction n with
  | zero => exact initial _ _
  | succ n ih =>
    rw [hrep]
    apply (scalar B _ k).add
    exact improve ((exact_mem B.one_mem).sub ((scalar B _ k).mul hx)) hc
      (ih (hx.weaken (Nat.le_succ _)))

end Near

variable [CommRing A] [IsLocalRing A]

theorem factor_near (F : A →+* R) {x y : A}
    (hm : maximalIdeal A = Ideal.span {x} ⊔ Ideal.span {y})
    {r : R} (he : F x = r * F y) {a : A} {k : ℕ} (ha : a ∈ maximalIdeal A ^ k) :
    ∃ b : R, F a = F y ^ k * b ∧ ∀ (B : Subalgebra K R) (n : ℕ),
      (∀ t : A, Near B n (F t)) → Near B n r → Near B n b := by
  induction k generalizing a with
  | zero => exact ⟨F a,by simp,fun _ _ h _ => h a⟩
  | succ k ih =>
    rw [pow_succ',hm,Ideal.sup_mul] at ha
    obtain ⟨b,hb,c,hc,hbc⟩ := Submodule.mem_sup.mp ha
    obtain ⟨b',hb',h₁⟩ := Ideal.mem_span_singleton_mul.mp hb
    obtain ⟨c',hc',h₂⟩ := Ideal.mem_span_singleton_mul.mp hc
    rw [← hm] at hb' hc'
    obtain ⟨u,hu,hu'⟩ := ih hb'
    obtain ⟨v,hv,hv'⟩ := ih hc'
    refine ⟨r*u+v,?_,fun B n hf hr => (hr.mul (hu' B n hf hr)).add (hv' B n hf hr)⟩
    rw [← hbc,← h₁,← h₂,map_add,map_mul,map_mul,hu,hv,he,pow_succ]
    ring

end DML.Ramification
