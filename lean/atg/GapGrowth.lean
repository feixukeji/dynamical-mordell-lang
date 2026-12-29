module

public import PlaceGrowth

@[expose] public noncomputable section
namespace DML.Ramification
open Filter
open scoped Topology

theorem gap_growth (d : ℕ) (hd : 1 < d) (E D B : ℕ → ℕ)
    (hD : ∀ i, 0 < D i) (hdg : ∀ i, E i * D i = d * D (i+1))
    (hl : ∃ᶠ i in atTop, d < E i)
    (hb : ∀ᶠ i in atTop, B i ≤ D i ∧ E i * B i ≤ d * B (i+1) ∧
      (d < E i → E i * B i ≤ (d-1) * B (i+1))) :
    ∀ᶠ i in atTop, B i = 0 := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let r : ℕ → ℝ := fun i => (B (N+i) : ℝ) / D (N+i)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (0 : ℝ) < (d-1 : ℕ) := by exact_mod_cast (show 0 < d-1 by omega)
  have hD' (i : ℕ) : (0 : ℝ) < D i := by exact_mod_cast hD i
  have hg (i : ℕ) : (E i : ℝ) * D i = (d : ℝ) * D (i+1) := by
    exact_mod_cast hdg i
  have aux (i c : ℕ) (hh : E i * B i ≤ c * B (i+1)) :
      (d : ℝ) * ((B i : ℝ) / D i) ≤ (c : ℝ) * ((B (i+1) : ℝ) / D (i+1)) := by
    have hh' : (E i : ℝ) * B i ≤ (c : ℝ) * B (i+1) := by exact_mod_cast hh
    have he : 0 < (E i : ℝ) := by
      have h := hg i
      have := hD' i
      have := hD' (i+1)
      have : 0 < (d : ℝ) * D (i+1) := mul_pos hdR (hD' _)
      nlinarith
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (hD' _) (hD' _)]
    apply (mul_le_mul_iff_left₀ he).mp
    calc
      _ = (d : ℝ) * ((E i : ℝ) * B i) * D (i+1) := by ring
      _ ≤ (d : ℝ) * ((c : ℝ) * B (i+1)) * D (i+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hdR.le) (hD' _).le
      _ = _ := by
        calc
          _ = (c : ℝ) * B (i+1) * ((d : ℝ) * D (i+1)) := by ring
          _ = _ := by rw [← hg i]; ring
  have hmono : Monotone r := monotone_nat_of_le_succ fun i => by
    have hh := aux (N+i) d (hN (N+i) (by omega)).2.1
    change (B (N+i) : ℝ) / D (N+i) ≤ (B (N+(i+1)) : ℝ) / D (N+(i+1))
    apply (mul_le_mul_iff_right₀ hdR).mp
    exact hh
  have hbdd : BddAbove (Set.range r) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i,rfl⟩
    apply (div_le_one (hD' _)).mpr
    exact_mod_cast (hN (N+i) (by omega)).1
  let L := ⨆ i, r i
  have hr (i : ℕ) : r i ≤ L := le_ciSup hbdd i
  have hL : L ≤ 0 := by
    by_contra! hpos
    have hlt : ((d-1 : ℕ) : ℝ) / d * L < L := by
      have he : ((d-1 : ℕ) : ℝ) < d := by exact_mod_cast (show d-1 < d by omega)
      have := (div_lt_one hdR).mpr he
      nlinarith
    obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup hlt
    obtain ⟨j,hj,hgap⟩ := frequently_atTop.mp hl (N+i)
    let k := j-N
    have hk : N+k = j := by dsimp [k]; omega
    have hik : i ≤ k := by dsimp [k]; omega
    have hh := aux j (d-1) ((hN j (by omega)).2.2 hgap)
    have hh' : (d : ℝ) * r k ≤ ((d-1 : ℕ) : ℝ) * r (k+1) := by
      simpa only [r, ← Nat.add_assoc, hk] using hh
    have h1 := hmono hik
    have h2 := hr (k+1)
    have he := (div_lt_iff₀ hdR).mp (show ((d-1 : ℕ) : ℝ) * L / d < r i by
      simpa only [div_mul_eq_mul_div] using hi)
    nlinarith
  apply eventually_atTop.mpr
  refine ⟨N, fun i hi => ?_⟩
  have h := (hr (i-N)).trans hL
  change (B (N+(i-N)) : ℝ) / D (N+(i-N)) ≤ 0 at h
  rw [show N+(i-N)=i by omega] at h
  have : (B i : ℝ) ≤ 0 := (div_nonpos_iff.mp h).elim
    (fun hh => by linarith [hD' i]) (fun hh => hh.1)
  exact_mod_cast (le_antisymm this (by positivity))

end DML.Ramification
