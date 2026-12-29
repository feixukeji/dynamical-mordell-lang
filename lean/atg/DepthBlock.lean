module

public import PrimeReturns

/-! Outside finitely many starting points, on a block of r successive
pullbacks one pays the full degree at most once per nonperiodic prime. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped ENat

variable {X : Scheme.{0}} (f : X ⟶ X)

/-- Every large local length in the segment is accounted for by the list. -/
def Charged (s : Finset X) (c : ℕ) (z : X) (n : ℕ) : Prop :=
  ∀ i < n, ¬ localLength f ((⇑f)^[i] z) ≤ c →
    ∃ y ∈ s, (⇑f)^[i] z ∈ closure {y}

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π]
    (h : SmoothN π 2) [IsFinite f] [Flat f] [IsDominant f]
    {x : X} (hx : Order.height x = 1)

include h hx

theorem charged_bound {c : ℕ} (hc : 1 ≤ c) (r : ℕ) (s : Finset X)
    (hs : ∀ y ∈ s, Order.height y = 1 ∧ NonReturning f y) :
    ∀ᶠ z in cofinite, IsClosed {z} → Charged f s c z r → ∀ k,
      depth f x z (k+r) ≤ (coverDegree f + 1)^s.card * c^r * depth f x ((⇑f)^[r] z) k := by
  classical
  induction r generalizing s with
  | zero =>
    refine Eventually.of_forall fun z _ _ k => ?_
    rw [pow_zero,mul_one,Nat.add_zero,iterate_zero_apply]
    exact le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (by omega))
  | succ r ih =>
    have hdel := (Finset.eventually_all s).mpr (fun y hy =>
      (cofinite_map f).eventually (ih (s.erase y)
        (fun t ht => hs t (Finset.mem_of_mem_erase ht))))
    filter_upwards [short_avoid f (π := π) s hs r,(cofinite_map f).eventually (ih s hs),
      hdel] with z ha h₁ h₂
    intro hz hch k
    have hz' := image_closed f hz
    have htail : Charged f s c (f z) r :=
      fun i hi => hch (i+1) (Nat.succ_lt_succ hi)
    rw [iterate_succ_apply,Nat.add_succ]
    by_cases hm : localLength f z ≤ c
    · refine (depth_step f h hx hz _ hm).trans ((Nat.mul_le_mul_left _ (h₁ hz' htail k)).trans ?_)
      rw [pow_succ c]
      exact le_of_eq (by ring)
    obtain ⟨y,hy,he⟩ := hch 0 (Nat.succ_pos _) hm
    have ht : Charged f (s.erase y) c (f z) r := by
      intro i hi hn
      obtain ⟨t,ht,hu⟩ := htail i hi hn
      exact ⟨t,Finset.mem_erase.mpr ⟨fun e => ha y hy he i hi (e ▸ hu),ht⟩,hu⟩
    refine (depth_coarse f h hx hz _).trans ((Nat.mul_le_mul_left _ (h₂ y hy hz' ht k)).trans ?_)
    rw [← Finset.card_erase_add_one hy,pow_succ c,pow_succ]
    calc
      _ ≤ (coverDegree f + 1) * ((coverDegree f + 1) ^ (s.erase y).card * c ^ r *
          depth f x ((⇑f)^[r] (f z)) k) * c :=
        (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ hc)
      _ = _ := by ring

theorem block_bound {c : ℕ} (hc : 1 ≤ c) (s : Finset X)
    (hs : ∀ y ∈ s, Order.height y = 1 ∧ NonReturning f y)
    (hh : ∀ᶠ z in cofinite, IsClosed {z} → ¬ localLength f z ≤ c →
      ∃ y ∈ s, z ∈ closure {y}) (r : ℕ) :
    ∀ᶠ z in cofinite, IsClosed {z} → ∀ k, depth f x z (k+r) ≤
      (coverDegree f + 1)^s.card * c^r * depth f x ((⇑f)^[r] z) k := by
  have hv := (finite_Iio r).eventually_all.mpr
    (fun i _ => ((cofinite_map f).iterate i).eventually hh)
  filter_upwards [charged_bound f h hx hc r s hs,hv] with z hz ht
  intro hc'
  apply hz hc'
  intro i hi
  apply ht i hi
  clear hi
  induction i with
  | zero => exact hc'
  | succ i ih => rw [iterate_succ_apply']; exact image_closed f ih

end DML.Ramification
