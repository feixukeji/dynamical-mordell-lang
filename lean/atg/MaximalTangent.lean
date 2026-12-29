module

public import AttractionGrowth
public import FixedGerm
public import TangentNilpotence

/-! A fixed point which reaches the maximal rate on a return map already
has maximal rate for the original map. Its differential squares to zero. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} {f : X ⟶ X} {z : X} {d : ℕ}

theorem MaximalAttraction.exceeds (h : MaximalAttraction f z d)
    {b : ℝ} (hb : 1 ≤ b) (hlt : b < d) :
    ∃ k : ℕ, 0 < k ∧ b^k < (attract f z k : ℝ) := by
  obtain ⟨k,hk,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (eventually_gt_nhds hlt))).exists
  refine ⟨k,hk,lt_of_not_ge fun he => ht.not_ge ?_⟩
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) he (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
    (Real.pow_rpow_inv_natCast (zero_le_one.trans hb) hk.ne')

theorem attract_iterate (f : X ⟶ X) (z : X) (a k : ℕ) :
    attract (morphismIterate f a) z k = attract f z (a*k) := by
  exact congrArg (fun g : X ⟶ X => sSup {n : ℕ |
    (maximalIdeal (X.Os (g z))).map (g.mapOs z) ≤ maximalIdeal (X.Os z)^n})
      (iterate_mul_hom f a k)

variable {K : Type} [Field K] [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] [Flat f]
    (hz : IsClosed {z}) (hf : f z = z) (hd : 1 < d) (hr : coverDegree f ≤ d^2)

include π dim hz hf hd hr

theorem maximal_of_return {a : ℕ} (ha : 0 < a)
    (h : MaximalAttraction (morphismIterate f a) z (d^a)) : MaximalAttraction f z d := by
  by_contra hn
  obtain ⟨b,hb,hbd,hh⟩ := exists_bound_of_not_tendsto _ d hd
    (one_le_attract π dim f hz hf hr) (attract_mul_le π dim f hz hf hr)
    (attract_le π dim f hz hf hd hr) hn
  have hlt : b^a < ((d^a : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_lt_pow_left₀ hbd (zero_le_one.trans hb) ha.ne'
  obtain ⟨k,hk,he⟩ := h.exceeds (one_le_pow₀ hb) hlt
  rw [attract_iterate,← pow_mul] at he
  exact he.not_ge (hh _ (Nat.mul_pos ha hk))

theorem maximal_tangent (hover : f ≫ π = π) (h : MaximalAttraction f z d) :
    localIdeal f z 2 ≤ maximalIdeal (X.Os z)^2 := by
  obtain ⟨k,_,hk⟩ := h.exceeds le_rfl (by exact_mod_cast hd : (1:ℝ) < d)
  rw [one_pow] at hk
  have hi : 2 ≤ attract f z k := (show 1 < attract f z k by exact_mod_cast hk)
  have hm : localIdeal f z k ≤ maximalIdeal (X.Os z)^2 :=
    (localIdeal_le_attract π dim f hz hf hr k).trans (Ideal.pow_le_pow_right hi)
  have := π.isRegularLocalRing z
  have e := π.rdim_eq z
  rw [(rank_two π dim).rdim,height_zero_of_closed hz,zero_add,Scheme.coheight_of_regular] at e
  exact (iterate_germ_mem_iff f z hf 2 2).mp
    (iterate_mem_square_two (germ f z hf) (germ_sub_mem π f z hz hf hover)
      (Nat.cast_injective (R := ℕ∞) e.symm) ((iterate_germ_mem_iff f z hf k 2).mpr hm))

theorem fixed_maximal (h : z ∈ maximalCycles f d) (hover : f ≫ π = π) :
    MaximalAttraction f z d ∧ localIdeal f z 2 ≤ maximalIdeal (X.Os z)^2 := by
  obtain ⟨_,a,ha,_,_,ht⟩ := h
  have h' := maximal_of_return π dim f hz hf hd hr ha ht
  exact ⟨h',maximal_tangent π dim f hz hf hd hr hover h'⟩

end DML.Ramification
