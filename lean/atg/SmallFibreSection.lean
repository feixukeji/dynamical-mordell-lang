module

public import ShortSection
public import MaximalFibre

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification
open scoped ENat

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem small_fibre_section {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f] [Flat f]
    {p : space K} (hc : IsClosed {p}) (hfix : f p = p)
    {d : ℕ} (hlt : localLength f p < (d:ℕ∞)^2) (M : ℕ) :
    ∃ (k b : ℕ) (s : (space K).Raw), M*b < d^k ∧
      (hyperplane K ^ b).Reg s ∧ s ≠ 0 ∧ s p ∈ localIdeal f p k := by
  classical
  have := integral K
  have := IsProjective.isProper (base K)
  have hfin := finite_local_length f (base K) p hc
  let a := (localLength f p).toNat
  have ha : 0 < a := ENat.toNat_pos (localLength_pos f p).ne' hfin
  have hae : (a : ℕ∞) = localLength f p := ENat.natCast_toNat hfin
  have had : a < d^2 := by
    have hh : (a : ℕ∞) < (d:ℕ∞)^2 := hae ▸ hlt
    exact_mod_cast hh
  have hlen (k : ℕ) : localLength (DML.morphismIterate f k) p = (a : ℕ∞)^k := by
    induction k with
    | zero =>
      change localLength (𝟙 (space K)) p = _
      simpa using (length_etale (Scheme.Hom.etaleAt (𝟙 (space K)) p))
    | succ k ih =>
      rw [fixed_fibre_length f hfix, ih, ← hae, pow_succ]
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have had' : (a:ℝ) < (d:ℝ)^2 := by exact_mod_cast had
  have hr : 1 < (d:ℝ)^2 / a := (lt_div_iff₀ ha').mpr (by simpa using had')
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*(M:ℝ)) hr
  have hn' : 2*M*a^n < d^(2*n) := by
    rw [div_pow, ← pow_mul, lt_div_iff₀ (pow_pos ha' _)] at hn
    exact_mod_cast hn
  let b := 2*a^n
  have hb : 2 * (a : ℕ∞)^(2*n) < (b:ℕ∞)*b := by
    have hn0 : 0 < a^n := pow_pos ha _
    have he : 2 * a^(2*n) < b*b := by
      dsimp [b]
      rw [mul_comm 2 n, pow_mul]
      nlinarith
    exact_mod_cast he
  have hh : 2 * Module.length ((space K).Os p)
      ((space K).Os p ⧸ localIdeal f p (2*n)) < (b:ℕ∞)*b := by
    change 2 * localLength (DML.morphismIterate f (2*n)) p < _
    rw [hlen]
    exact hb
  obtain ⟨s,hs,hs0,hsi⟩ := short_section p hc (localIdeal f p (2*n)) b hh
  refine ⟨2*n,b,s,?_,hs,hs0,hsi⟩
  dsimp [b]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hn'

end DML.ProjectivePlane
