module

public import PencilBranch
public import FixedExceptions
public import FullCycles
public import DefectChange

/-! For each wandering critical curve the obstruction persists for
every positive return to a maximal point on that curve. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}
open IsLocalRing Function Filter

variable {f : space K ⟶ space K} {d : ℕ} (hf : f ≫ base K = base K)
    (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
open DML.Extension

omit [IsAlgClosed K] [CharZero K] in
theorem GrowingChain.iterate (c : GrowingChain f) (n : ℕ) (hn : 0 < n) :
    GrowingChain (morphismIterate f n) := by
  obtain ⟨y,hy,hi,hs,hl,hg⟩ := c
  have ht : Tendsto (fun i : ℕ => n*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hn) tendsto_id
  refine ⟨fun i => y (n*i),fun _ => hy _,fun _ _ e => Nat.eq_of_mul_eq_mul_left hn (hi e),
    ?_,fun _ => hl _,hg.comp ht⟩
  have h (i k : ℕ) : (⇑f)^[k] (y (i+k)) = y i := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc,iterate_succ_apply,hs,ih]
  intro i
  change morphismIterate f n (y (n * (i+1))) = y (n*i)
  rw [iterate_apply,Nat.mul_succ,h]

include hf hd hp

theorem GrowingChain.return_defect (c : GrowingChain f) {x : space K}
    (hx : x ∈ primes f) (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x))
    {z : space K} (hz : z ∈ closure {x}) (hc : IsClosed {z})
    (n : ℕ) (hn : 0 < n) (hs : (⇑(morphismIterate f n)) ⁻¹' {z} = {z}) :
    ¬ localIdeal (morphismIterate f n) z 1 ≤ maximalIdeal ((space K).Os z)^(d^n) := by
  intro hfull
  have := integral K
  obtain ⟨_,_,_⟩ := wandering_map_data (base K) (surface K) f hf (ample K) hd hp hi
  have := (finite_flat_iterate f n).1
  have := iterate_dominant f n
  have ho := iterate_over f _ hf n
  have hpol := polarized_iterate f hp n
  have hcrit : x ∈ primes (morphismIterate f n) :=
    ⟨hx.1,critical_iterate (rank_two (base K) (surface K)) hf hx.2 hn⟩
  have inj : Function.Injective (fun k : ℕ => (⇑(morphismIterate f n))^[k] x) := by
    have e (k : ℕ) : (⇑(morphismIterate f n))^[k] x = (⇑f)^[n*k] x := by
      rw [← iterate_apply,iterate_mul_hom,iterate_apply]
    exact fun i j he => Nat.eq_of_mul_eq_mul_left hn (hi ((e i).symm.trans (he.trans (e j))))
  exact (c.iterate n hn).avoids_vertex ho (one_lt_pow₀ hd hn.ne') hpol hc
    (pencil_of_full _ ho hpol hc hs hfull) hcrit inj hz

theorem GrowingChain.order_defect (c : GrowingChain f) {x : space K}
    (hx : x ∈ primes f) (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x)) :
    OrderDefect f d := by
  have := integral K
  obtain ⟨_,_,_⟩ := wandering_map_data (base K) (surface K) f hf (ample K) hd hp hi
  obtain ⟨z,hz,hm⟩ := c.meets_maximal hf hd hp hx hi
  obtain ⟨n,hn,fix⟩ := common_return f
    (exceptional_finite (base K) (surface K) f hf (ample K) hd hp)
  have he : z ∈ exceptionalPoints (morphismIterate f n) := by
    rw [exceptional_power f n hn]; exact maximal_subset f d hm
  by_contra h
  have hall : ∀ w ∈ maximalCycles f d, localIdeal f w 1 ≤ maximalIdeal ((space K).Os w)^d :=
    fun w hw => of_not_not fun hh => h ⟨w,hw,hh⟩
  exact c.return_defect hf hd hp hx hi hz hm.1 n hn (fix z he)
    (maximalCycles_localIdeal_iterate f hf hd hp hall n z hm)

end DML.ProjectivePlane
