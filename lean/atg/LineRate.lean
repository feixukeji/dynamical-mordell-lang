module

public import PlaneGeometry
public import AttractionGrowth
public import PolarizedRank

/-! Losing one step in the lower bound for orders does not affect
the limiting attraction rate. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification
attribute [local instance] integral

theorem full_of_shifted_order {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p}) (hfix : f p = p)
    (h : ∀ k : ℕ, localIdeal f p (k+1) ≤ maximalIdeal ((space K).Os p)^(d^k)) :
    MaximalAttraction f p d := by
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have hr := polarized_rank (base K) (surface K) f hf (ample K) hd hp
  obtain ⟨b,hb,hbd,ht,hu⟩ := attraction_rate (base K) (surface K) f hc hfix hd hr
  have he : b = d := by
    by_contra hne
    have hb' : 0 < b := zero_lt_one.trans_le hb
    have hgt : 1 < (d:ℝ)/b := (one_lt_div hb').mpr (hbd.lt_of_ne hne)
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt b hgt
    rw [div_pow,lt_div_iff₀ (pow_pos hb' k),← pow_succ'] at hk
    have hl := le_attract (base K) (surface K) f hc hfix hr (h k)
    exact hk.not_ge ((show (d:ℝ)^k ≤ (attract f p (k+1) : ℝ) by exact_mod_cast hl).trans
      (hu (k+1) (Nat.succ_pos k)))
  rwa [he] at ht

end DML.ProjectivePlane
