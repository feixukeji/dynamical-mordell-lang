module

public import FiniteExceptional
public import SurfaceColength
public import PeriodicLength

/-! The order of an iterated local fibre ideal and its supermultiplicativity. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped ENat

variable {X : Scheme.{0}}

def localIdeal (f : X ⟶ X) (z : X) (k : ℕ) : Ideal (X.Os z) :=
  (maximalIdeal (X.Os (morphismIterate f k z))).map ((morphismIterate f k).mapOs z)

def attract (f : X ⟶ X) (z : X) (k : ℕ) : ℕ :=
  sSup {n : ℕ | localIdeal f z k ≤ maximalIdeal (X.Os z)^n}

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] [Flat f]
    {z : X} (hz : IsClosed {z}) (hf : f z = z) {d : ℕ} (hd : 1 < d)
    (hr : coverDegree f ≤ d^2)

include π dim hz hf hr in
omit [CharZero K] in
theorem localIdeal_bound (k n : ℕ)
    (hn : localIdeal f z k ≤ maximalIdeal (X.Os z)^n) : n ≤ 2*d^k+1 := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := iterate_dominant f k
  have := (finite_flat_iterate f k).1
  have := (finite_flat_iterate f k).2
  have h := rank_two π dim
  by_contra! hn'
  have hi : localIdeal f z k ≤ maximalIdeal (X.Os z)^((d^k+1)+(d^k+1)) :=
    hn.trans (Ideal.pow_le_pow_right (by omega))
  have hb := surface_length h z hz (d^k+1) hi
  have hc : IsClosed {morphismIterate f k z} := by
    rw [iterate_apply,iterate_fixed hf]; exact hz
  have hl := (length_degree π (morphismIterate f k) z hc).1
  rw [degree_iterate f k] at hl
  have hl' : Module.length (X.Os z) (X.Os z ⧸ localIdeal f z k) ≤
      ((d^k : ℕ) : ℕ∞)^2 := by
    change localLength (morphismIterate f k) z ≤ _
    exact hl.trans (by
      exact_mod_cast (show coverDegree f ^ k ≤ (d^k)^2 by
        rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
        exact Nat.pow_le_pow_left hr k))
  have hh := hb.trans hl'
  have hh' : (d^k+1)*(d^k+1) ≤ (d^k)^2 := by exact_mod_cast hh
  have hbad (m : ℕ) : ¬ (m+1)*(m+1) ≤ m^2 := by nlinarith
  exact hbad (d^k) hh'

include π dim hz hf hr in
omit [CharZero K] in
theorem attract_bdd (k : ℕ) :
    BddAbove {n : ℕ | localIdeal f z k ≤ maximalIdeal (X.Os z)^n} :=
  ⟨2*d^k+1, fun n hn => localIdeal_bound π dim f hz hf hr k n hn⟩

include π dim hz hf hr in
omit [CharZero K] in
theorem localIdeal_le_attract (k : ℕ) :
    localIdeal f z k ≤ maximalIdeal (X.Os z)^(attract f z k) := by
  change sSup _ ∈ {n : ℕ | localIdeal f z k ≤ maximalIdeal (X.Os z)^n}
  apply Nat.sSup_mem
  · exact ⟨0, by simp⟩
  · exact attract_bdd π dim f hz hf hr k

include π dim hz hf hr in
omit [CharZero K] in
theorem le_attract {k n : ℕ} (hn : localIdeal f z k ≤ maximalIdeal (X.Os z)^n) :
    n ≤ attract f z k :=
  le_csSup (attract_bdd π dim f hz hf hr k) hn

include π dim hz hf hd hr in
omit [CharZero K] in
theorem attract_le (k : ℕ) : attract f z k ≤ 3*d^k := by
  have h := localIdeal_bound π dim f hz hf hr k _ (localIdeal_le_attract π dim f hz hf hr k)
  have hp : 0 < d^k := pow_pos (by omega) _
  omega

omit [AlgebraicGeometry.IsIntegral X] [IsFinite f] [IsDominant f] [Flat f] in
private theorem one_le_attract_of_bdd (k : ℕ) (hb : BddAbove
    {n : ℕ | localIdeal f z k ≤ maximalIdeal (X.Os z)^n}) :
    1 ≤ attract f z k := by
  apply le_csSup hb
  change localIdeal f z k ≤ maximalIdeal (X.Os z)^1
  rw [pow_one]
  exact le_maximalIdeal (map_maximalIdeal_lt_top ((morphismIterate f k).mapOs z)).ne

include π dim hz hf hr in
omit [CharZero K] in
theorem one_le_attract (k : ℕ) : 1 ≤ attract f z k :=
  one_le_attract_of_bdd f k (attract_bdd π dim f hz hf hr k)

private def pullM (g : X ⟶ X) (z : X) : Ideal (X.Os z) :=
  (maximalIdeal (X.Os (g z))).map (g.mapOs z)

omit [AlgebraicGeometry.IsIntegral X] in
set_option backward.isDefEq.respectTransparency false in
private theorem pullM_comp_le (g h : X ⟶ X) (z : X) (a b : ℕ)
    (hg : pullM g z ≤ maximalIdeal (X.Os z)^a)
    (hh : pullM h (g z) ≤ maximalIdeal (X.Os (g z))^b) :
    pullM (g ≫ h) z ≤ maximalIdeal (X.Os z)^(a*b) := by
  unfold pullM at *
  rw [Scheme.Hom.comp_mapOs, ← Ideal.map_map]
  calc
    _ ≤ (maximalIdeal (X.Os (g z))^b).map (g.mapOs z) := Ideal.map_mono hh
    _ = ((maximalIdeal (X.Os (g z))).map (g.mapOs z))^b := Ideal.map_pow _ _ _
    _ ≤ (maximalIdeal (X.Os z)^a)^b := pow_le_pow_left' hg _
    _ = _ := by rw [← pow_mul]

include π dim hz hf hr in
omit [CharZero K] in
theorem attract_mul_le (k l : ℕ) :
    attract f z k * attract f z l ≤ attract f z (k+l) := by
  apply le_attract π dim f hz hf hr
  have he : morphismIterate f k z = z := (iterate_apply f k z).trans (iterate_fixed hf k)
  have hl : pullM (morphismIterate f l) (morphismIterate f k z) ≤
      maximalIdeal (X.Os (morphismIterate f k z)) ^ attract f z l := by
    rw [he]
    exact localIdeal_le_attract π dim f hz hf hr l
  have hk : pullM (morphismIterate f k) z ≤ maximalIdeal (X.Os z) ^ attract f z k :=
    localIdeal_le_attract π dim f hz hf hr k
  change pullM (morphismIterate f (k+l)) z ≤ _
  rw [← iterate_add_hom f k l]
  exact pullM_comp_le _ _ _ _ _ hk hl

end DML.Ramification
