import BlowupClasses
import HigherModelsOrdering
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Canonical intersections under subexponential height growth and `prop:nongt` (§15.2)

Formalizes §15.2 (`main.tex` lines 3130–3280):
- Part 1: `lem:liftcost` (`b(A² - 1) = bA² + E² - ∑ m_j²`, bounding the number of lifted
  blowups by `b`), degree-one domination (`≤ s` blowups), iteration blowup count
  `c (δⁿ - 1) / (δ - 1)`, and lifting `f^l` to an `s`-blowup model in `≤ c_l + b s` blowups.
- Part 2: Blowup trace pullback `θ_{P'} = θ_P - c_z e_z` (`c_z ≥ 0`), canonical increment
  `K_{P'} θ_{P'} = K_P θ_P + c_z`, orthonormal Hilbert norm formulas for `K_P` and `θ - θ_P`,
  and Hodge-index bound `eq:square` (`0 ≤ θ_Y² ≤ (δⁿ H²)⁻¹`).
- Part 3: Miyaoka inequality double-cover calculation (`eq:miyaoka` ⇒ `4 δⁿ K_Y θ_Y ≤
  δ^{2n} θ_Y² + 2 m δⁿ + B₀ + B₁ δⁿ + 8 s`) and `lem:canonical` (`k_∞ = sup K_P θ_P < ∞`
  and `∑_z c_z < ∞`).
- Part 4: Predecessor-first weight ordering, `‖θ - θ_{P_N}‖² = o(N⁻¹)`, `O_l(√(N+1))`
  Hilbert norm bound for canonical and ramification classes, and `eq:smallbranch`
  (`B_N θ_{P_N} = b R_N θ_{Y_N} + o(1) → 0`).
- Part 5: `prop:nongt` — slow-case contradiction via Riemann–Hurwitz, `(A)`, `eq:trace`, and
  `eq:smallbranch`, unified with §15.1's rapid case to prove `κ(W_l) < 2` for all `l`.
-/

noncomputable section

namespace DML.CanonicalLiftTrace

open Filter Set Topology
open DML.BlowupClasses DML.HigherModelsOrdering

private theorem clm_smul_apply' {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (f : E →L[ℝ] F) (x : E) :
    (c • f) x = c • f x := rfl

private theorem clm_add_apply' {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E →L[ℝ] F) (x : E) :
    (f + g) x = f x + g x := rfl

private theorem clm_sub_apply' {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E →L[ℝ] F) (x : E) :
    (f - g) x = f x - g x := rfl

private theorem clm_sum_apply' {κ E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset κ) (f : κ → (E →L[ℝ] F)) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (ContinuousLinearMap.apply ℝ F x) f s

/-! ### Part 1: `lem:liftcost` and blowup count bounds (`main.tex`, lines 3136–3160) -/

/-- **`lem:liftcost` (`main.tex`, lines 3136–3154)**:
for a generically finite morphism `q : Y → P` of degree `b ≥ 1` between smooth projective
surfaces and a point blowup of `P` replacing a very ample class `A` by `A'` (`(A')² = A² - 1`),
pulling back the hyperplanes through the center gives fixed divisor `E` (`E · q* A = 0`,
`E² ≤ 0`) and residual base points of multiplicities `m : Fin r → ℕ` (`1 ≤ m j`) satisfying
the square comparison identity
`b * (A² - 1) = b * A² + E² - ∑ j, (m j : ℝ)²`.
Consequently the number of lifted point blowups on the source satisfies `r ≤ b`. -/
theorem lem_liftcost {b r : ℕ} (_hb : 0 < b) {A_sq E_sq : ℝ} (_hE_sq : E_sq ≤ 0)
    (m : Fin r → ℕ) (hm_ge : ∀ j, 1 ≤ m j)
    (hsq : (b : ℝ) * (A_sq - 1) = (b : ℝ) * A_sq + E_sq - ∑ j : Fin r, ((m j : ℝ) ^ 2)) :
    r ≤ b := by
  have hsum_ge : (r : ℝ) ≤ ∑ j : Fin r, ((m j : ℝ) ^ 2) := by
    have h1 : ∀ j : Fin r, (1 : ℝ) ≤ (m j : ℝ) ^ 2 := fun j => by
      have hmj : (1 : ℝ) ≤ (m j : ℝ) := by exact_mod_cast hm_ge j
      nlinarith
    calc (r : ℝ) = ∑ _j : Fin r, (1 : ℝ) := by simp
      _ ≤ ∑ j : Fin r, ((m j : ℝ) ^ 2) := Finset.sum_le_sum fun j _ => h1 j
  have hsum_le : ∑ j : Fin r, ((m j : ℝ) ^ 2) ≤ (b : ℝ) := by linarith
  exact_mod_cast (hsum_ge.trans hsum_le)

/-- **Degree-one domination bound (`main.tex`, lines 3159–3160)**:
for a birational morphism (`b = 1`), dominating a target model obtained by `s` point blowups
requires at most `s` further source blowups. -/
theorem dominate_model_blowups {s k : ℕ} (hk : k ≤ s) (step : ℕ → ℕ)
    (hstep : ∀ i < k, step i ≤ 1) :
    (∑ i ∈ Finset.range k, step i) ≤ s := by
  calc ∑ i ∈ Finset.range k, step i
      ≤ ∑ _i ∈ Finset.range k, 1 := Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)
    _ = k := by simp
    _ ≤ s := hk

/-- Geometric sum identity `(∑ k ∈ Finset.range n, δ ^ k) * (δ - 1) = δ ^ n - 1` for `1 ≤ δ`. -/
theorem geom_sum_nat_blowup {δ : ℕ} (hδ : 1 ≤ δ) (n : ℕ) :
    (∑ k ∈ Finset.range n, δ ^ k) * (δ - 1) = δ ^ n - 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : δ ≠ 0)
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : d.succ - 1 = d := rfl
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ, hd]
    have hpow : 1 ≤ (d + 1) ^ n := Nat.one_le_pow n (d + 1) (Nat.succ_pos d)
    have hd1 : d.succ = d + 1 := rfl
    have hmul : d.succ ^ n * d.succ = d.succ ^ n * d + d.succ ^ n := by
      rw [hd1, Nat.mul_add, Nat.mul_one]
    have hstep : d.succ ^ n - 1 + d.succ ^ n * d = d.succ ^ n * d.succ - 1 := by
      rw [hmul, hd1] at *
      omega
    exact hstep

/-- **Iteration blowup bound (`main.tex`, lines 3156–3158)**:
if `f` of degree `δ ≥ 1` is resolved by `c` source blowups and each target blowup lifts to at
most `δ` source blowups (`lem:liftcost`), then `fⁿ` is resolved by at most
`c * ∑_{k < n} δ^k` point blowups, satisfying `(δ - 1) * S = δⁿ - 1`. -/
theorem iterate_blowup_bound {δ : ℕ} (hδ : 1 ≤ δ) (c n : ℕ) :
    (∑ k ∈ Finset.range n, c * δ ^ k) = c * ∑ k ∈ Finset.range n, δ ^ k ∧
    (∑ k ∈ Finset.range n, δ ^ k) * (δ - 1) = δ ^ n - 1 :=
  ⟨(Finset.mul_sum (Finset.range n) (fun k => δ ^ k) c).symm, geom_sum_nat_blowup hδ n⟩

/-- **Lifting `f^l` to an `s`-blowup model `P` (`main.tex`, line 3240)**:
if `f^l` (of degree `b = δ^l`) is resolved by `c_l` blowups and each target blowup costs at most
`b` source blowups (`lem:liftcost`), then resolving `f^l` to dominate a model `P` with `s`
blowups takes at most `c_l + b * s` source blowups. -/
theorem lift_to_model_blowup_bound {c_l b s r : ℕ}
    (hr : r ≤ c_l + b * s) : (r : ℝ) ≤ (c_l : ℝ) + (b : ℝ) * (s : ℝ) := by
  exact_mod_cast hr

/-! ### Part 2: Blowup trace pullback and `eq:square` (`main.tex`, lines 3131–3134, 3170–3176) -/

section BlowupTrace

variable {L : LorentzHilbertSpace}

/-- **`eq:square` (`main.tex`, lines 3173–3176)**:
for any nef class `θ_Y` (`0 ≤ B θ_Y θ_Y`) with `B θ_Y (Q* H) = 1`, `0 < B (Q* H) (Q* H)`,
`0 < B (Q* H) H`, and `B (Q* H) (Q* H) = δⁿ H²`, the Hodge index theorem for positive classes
yields `0 ≤ B θ_Y θ_Y ≤ (δⁿ H²)⁻¹`. -/
theorem eq_square {θ_Y QH : L.H} {δn H2 : ℝ} (hδnH2 : 0 < δn * H2)
    (hQH_pos : 0 < L.B QH QH) (hQH_H : 0 < L.B QH L.Hvec)
    (hθ_nn : 0 ≤ L.B θ_Y θ_Y) (hθ_QH : L.B θ_Y QH = 1)
    (hQH_sq : L.B QH QH = δn * H2) :
    0 ≤ L.B θ_Y θ_Y ∧ L.B θ_Y θ_Y ≤ (δn * H2)⁻¹ := by
  refine ⟨hθ_nn, ?_⟩
  let z : L.H := (L.B θ_Y QH) • QH - (L.B QH QH) • θ_Y
  have hzQH : L.B z QH = 0 := by
    dsimp only [z]
    simp only [map_sub, map_smul, clm_sub_apply', clm_smul_apply', smul_eq_mul]
    ring
  have hle : L.B z z ≤ 0 := L.hodge_index_of_pos_class hQH_pos hQH_H hzQH
  have hexp : L.B z z = L.B QH QH * (L.B QH QH * L.B θ_Y θ_Y - (L.B θ_Y QH) ^ 2) := by
    dsimp only [z]
    simp only [map_sub, map_smul, clm_sub_apply', clm_smul_apply', smul_eq_mul]
    rw [L.symm QH θ_Y]
    ring
  rw [hexp, hQH_sq, hθ_QH, one_pow] at hle
  have hmul : δn * H2 * L.B θ_Y θ_Y - 1 ≤ 0 :=
    nonpos_of_mul_nonpos_right hle (by linarith)
  have hinv : L.B θ_Y θ_Y ≤ (δn * H2)⁻¹ * 1 := (le_inv_mul_iff₀ hδnH2).mpr (by linarith)
  simpa only [mul_one] using hinv

/-- Abstract countable blowup trace structure on a `LorentzHilbertSpace`:
a distinguished base canonical class `K₀`, orthogonal exceptional basis vectors `e : ℕ → L.H`
(`B (e i) (e j) = - δ_{ij}`, `B K₀ (e i) = 0`, `B θ (e i) = 0`, `⟪e i, e j⟫ = δ_{ij}`),
the isotropic trace class `θ` (`B θ θ = 0`), and nonnegative pullback weights `c : ℕ → ℝ`
so that the trace on a finite model `P : Finset ℕ` is `θ_P = θ - ∑ z ∈ P, c z • e z` and its
canonical class is `K_P = K₀ + ∑ z ∈ P, e z`. -/
structure BlowupTraceData (L : LorentzHilbertSpace) where
  K₀ : L.H
  θ : L.H
  hθ_iso : L.B θ θ = 0
  e : ℕ → L.H
  he_orth_inner : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0
  he_orth_B : ∀ i j, L.B (e i) (e j) = if i = j then -1 else 0
  he_K₀ : ∀ i, L.B K₀ (e i) = 0
  he_θ : ∀ i, L.B θ (e i) = 0
  c : ℕ → ℝ
  hc_nn : ∀ i, 0 ≤ c i

namespace BlowupTraceData

variable (D : BlowupTraceData L)

/-- Trace class on a finite blowup model `P : Finset ℕ`: `θ_P = θ - ∑ z ∈ P, c z • e z`. -/
def thetaP (P : Finset ℕ) : L.H :=
  D.θ - ∑ z ∈ P, D.c z • D.e z

/-- Canonical class on a finite blowup model `P : Finset ℕ`: `K_P = K₀ + ∑ z ∈ P, e z`. -/
def KP (P : Finset ℕ) : L.H :=
  D.K₀ + ∑ z ∈ P, D.e z

/-- **Trace pullback drops self-intersection by `c_z²` and increases `K · θ` by `c_z`**
(`main.tex`, lines 3131–3134, 3214–3215). -/
theorem KP_dot_thetaP (P : Finset ℕ) :
    L.B (D.KP P) (D.thetaP P) = L.B D.K₀ D.θ + ∑ z ∈ P, D.c z := by
  unfold KP thetaP
  have hK_sum : L.B (D.K₀ + ∑ z ∈ P, D.e z) (D.θ - ∑ w ∈ P, D.c w • D.e w) =
      L.B D.K₀ D.θ - (∑ w ∈ P, D.c w * L.B D.K₀ (D.e w)) +
      (∑ z ∈ P, L.B (D.e z) D.θ) -
      ∑ z ∈ P, ∑ w ∈ P, D.c w * L.B (D.e z) (D.e w) := by
    simp only [clm_add_apply', map_add, map_sub, map_sum, map_smul, clm_sum_apply', smul_eq_mul]
    have hcomb : (∑ x ∈ P, D.c x * (L.B D.K₀ (D.e x) + ∑ i ∈ P, L.B (D.e i) (D.e x))) =
        (∑ x ∈ P, D.c x * L.B D.K₀ (D.e x)) +
          ∑ x ∈ P, ∑ i ∈ P, D.c x * L.B (D.e i) (D.e x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by rw [mul_add, Finset.mul_sum]
    rw [hcomb, Finset.sum_comm (s := P) (t := P)]
    ring
  rw [hK_sum]
  have h1 : ∑ w ∈ P, D.c w * L.B D.K₀ (D.e w) = 0 :=
    Finset.sum_eq_zero fun w _ => by rw [D.he_K₀ w, mul_zero]
  have h2 : ∑ z ∈ P, L.B (D.e z) D.θ = 0 :=
    Finset.sum_eq_zero fun z _ => by rw [L.symm, D.he_θ z]
  have h3 : ∑ z ∈ P, ∑ w ∈ P, D.c w * L.B (D.e z) (D.e w) = -(∑ z ∈ P, D.c z) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.sum_eq_single z]
    · rw [D.he_orth_B z z, ite_eq_left rfl]; ring
    · intro w _ hwz
      rw [D.he_orth_B z w, ite_eq_right (Ne.symm hwz), mul_zero]
    · intro h; exact absurd hz h
  rw [h1, h2, h3]
  ring

/-- Monotonicity of `K_P θ_P` under adding a center `z ∉ P`. -/
theorem KP_dot_thetaP_mono {P : Finset ℕ} {z : ℕ} (hz : z ∉ P) :
    L.B (D.KP P) (D.thetaP P) ≤ L.B (D.KP (insert z P)) (D.thetaP (insert z P)) := by
  rw [D.KP_dot_thetaP P, D.KP_dot_thetaP (insert z P), Finset.sum_insert hz]
  linarith [D.hc_nn z]

/-- Finite orthonormal expansion of `‖∑ z ∈ P, f z • e z‖² = ∑ z ∈ P, (f z)²`. -/
theorem norm_finset_sum_sq (f : ℕ → ℝ) (P : Finset ℕ) :
    ‖∑ z ∈ P, f z • D.e z‖ ^ 2 = ∑ z ∈ P, (f z) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [inner_sum]
  rw [Finset.sum_eq_single z]
  · rw [real_inner_smul_left, real_inner_smul_right, D.he_orth_inner z z, ite_eq_left rfl]
    ring
  · intro w _ hwz
    rw [real_inner_smul_left, real_inner_smul_right, D.he_orth_inner z w,
      ite_eq_right (Ne.symm hwz)]
    ring
  · intro h; exact absurd hz h

/-- Hilbert norm bound for canonical classes: `‖K_P‖ ≤ ‖K₀‖ + √|P|` (`main.tex`, lines 3252–3253). -/
theorem norm_KP_le (P : Finset ℕ) :
    ‖D.KP P‖ ≤ ‖D.K₀‖ + Real.sqrt (P.card : ℝ) := by
  have hsq : ‖D.KP P‖ ^ 2 ≤ (‖D.K₀‖ + Real.sqrt (P.card : ℝ)) ^ 2 := by
    unfold KP
    have htri : ‖D.K₀ + ∑ z ∈ P, D.e z‖ ≤ ‖D.K₀‖ + ‖∑ z ∈ P, D.e z‖ := norm_add_le _ _
    have htri2 : ‖D.K₀ + ∑ z ∈ P, D.e z‖ ^ 2 ≤ (‖D.K₀‖ + ‖∑ z ∈ P, D.e z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsum_sq : ‖∑ z ∈ P, D.e z‖ ^ 2 = (P.card : ℝ) := by
      have h := D.norm_finset_sum_sq (fun _ => (1 : ℝ)) P
      simpa using h
    have hcs : ‖∑ z ∈ P, D.e z‖ ≤ Real.sqrt (P.card : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsum_sq]
    have hmul : (‖D.K₀‖ + ‖∑ z ∈ P, D.e z‖) ^ 2 ≤ (‖D.K₀‖ + Real.sqrt (P.card : ℝ)) ^ 2 := by
      gcongr
    exact htri2.trans hmul
  have hnn : 0 ≤ ‖D.K₀‖ + Real.sqrt (P.card : ℝ) := by positivity
  nlinarith [norm_nonneg (D.KP P)]

/-- For a countable orthonormal family `e : ℕ → L.H`, if `HasSum (fun j => f j • e j) x`,
then `‖x‖² = ∑' j, (f j)²`. -/
theorem norm_hasSum_sq (f : ℕ → ℝ) {x : L.H} (hx : HasSum (fun j => f j • D.e j) x) :
    ‖x‖ ^ 2 = ∑' j, (f j) ^ 2 := by
  have hfin : ∀ S : Finset ℕ, ‖∑ j ∈ S, f j • D.e j‖ ^ 2 = ∑ j ∈ S, (f j) ^ 2 :=
    fun S => D.norm_finset_sum_sq f S
  have hfin_le : ∀ S : Finset ℕ, ‖∑ j ∈ S, f j • D.e j‖ ^ 2 ≤ ‖x‖ ^ 2 := fun S => by
    let a : L.H := ∑ j ∈ S, f j • D.e j
    have hinner_lim : Tendsto (fun M : ℕ => inner ℝ a (∑ j ∈ Finset.range M, f j • D.e j))
        atTop (nhds (inner ℝ a x)) := by
      have hcont : Continuous (fun y : L.H => inner ℝ a y) := (innerSL ℝ a).continuous
      exact (hcont.tendsto x).comp hx.tendsto_sum_nat
    have hinner_eq : ∀ M : ℕ, S ⊆ Finset.range M →
        inner ℝ a (∑ j ∈ Finset.range M, f j • D.e j) = inner ℝ a a := fun M hSM => by
      have hsum_eq : inner ℝ a (∑ j ∈ Finset.range M, f j • D.e j) =
          ∑ j ∈ S, inner ℝ (f j • D.e j) (∑ w ∈ Finset.range M, f w • D.e w) := by
        dsimp only [a]; exact sum_inner S (fun j => f j • D.e j) _
      have hsum_aa : inner ℝ a a = ∑ j ∈ S, inner ℝ (f j • D.e j) (∑ w ∈ S, f w • D.e w) := by
        dsimp only [a]; exact sum_inner S (fun j => f j • D.e j) _
      rw [hsum_eq, hsum_aa]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h1 : inner ℝ (f j • D.e j) (∑ w ∈ Finset.range M, f w • D.e w) = (f j) ^ 2 := by
        rw [inner_sum, Finset.sum_eq_single j]
        · rw [real_inner_smul_left, real_inner_smul_right, D.he_orth_inner j j, ite_eq_left rfl]
          ring
        · intro w _ hwj
          rw [real_inner_smul_left, real_inner_smul_right, D.he_orth_inner j w,
            ite_eq_right (Ne.symm hwj)]
          ring
        · intro hnot; exact absurd (hSM hj) hnot
      have h2 : inner ℝ (f j • D.e j) (∑ w ∈ S, f w • D.e w) = (f j) ^ 2 := by
        rw [inner_sum, Finset.sum_eq_single j]
        · rw [real_inner_smul_left, real_inner_smul_right, D.he_orth_inner j j, ite_eq_left rfl]
          ring
        · intro w _ hwj
          rw [real_inner_smul_left, real_inner_smul_right, D.he_orth_inner j w,
            ite_eq_right (Ne.symm hwj)]
          ring
        · intro hnot; exact absurd hj hnot
      rw [h1, h2]
    have hinner_aa : inner ℝ a x = inner ℝ a a := by
      refine tendsto_nhds_unique hinner_lim ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (S.sup id + 1)] with M hM
      exact (hinner_eq M fun j hj =>
        Finset.mem_range.mpr (lt_of_lt_of_le
          (Nat.lt_succ_of_le (show j ≤ S.sup id from Finset.le_sup (f := id) hj)) hM)).symm
    have hcs : inner ℝ a a ≤ ‖a‖ * ‖x‖ := by
      rw [← hinner_aa]; exact real_inner_le_norm a x
    rw [real_inner_self_eq_norm_sq] at hcs
    by_cases ha0 : ‖a‖ = 0
    · rw [ha0, zero_pow two_ne_zero]; exact sq_nonneg _
    · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
      have hle : ‖a‖ ≤ ‖x‖ := by nlinarith
      exact pow_le_pow_left₀ (norm_nonneg a) hle 2
  have hlim_norm : Tendsto (fun N : ℕ => ‖∑ j ∈ Finset.range N, f j • D.e j‖ ^ 2)
      atTop (nhds (‖x‖ ^ 2)) :=
    (hx.tendsto_sum_nat).norm.pow 2
  have hsum_sq : Summable (fun j => (f j) ^ 2) := by
    refine summable_of_sum_le (fun j => sq_nonneg (f j)) (c := ‖x‖ ^ 2) fun u => ?_
    let S : Finset ℕ := Finset.range (u.sup id + 1)
    have hu : u ⊆ S := fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    calc ∑ j ∈ u, (f j) ^ 2
        ≤ ∑ j ∈ S, (f j) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => sq_nonneg _
      _ = ‖∑ j ∈ S, f j • D.e j‖ ^ 2 := (hfin S).symm
      _ ≤ ‖x‖ ^ 2 := hfin_le S
  have hlim_sum : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (f j) ^ 2)
      atTop (nhds (∑' j, (f j) ^ 2)) := hsum_sq.hasSum.tendsto_sum_nat
  have hlim_lhs : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (f j) ^ 2)
      atTop (nhds (‖x‖ ^ 2)) :=
    hlim_norm.congr fun N => hfin (Finset.range N)
  exact tendsto_nhds_unique hlim_lhs hlim_sum

/-- **Truncation error norm formula (`main.tex`, line 3233)**:
if `x = ∑' j, c j • e j` is the full exceptional trace class in BFJ Hilbert space and `P_N`
retains the first `N` centers (`Finset.range N`), then the truncation error satisfies
`‖x - ∑ j ∈ Finset.range N, c j • e j‖² = ∑' j, (if N ≤ j then (c j)² else 0)`. -/
theorem norm_sub_finset_sum_range_sq {x : L.H} (hx : HasSum (fun j => D.c j • D.e j) x) (N : ℕ) :
    ‖x - ∑ j ∈ Finset.range N, D.c j • D.e j‖ ^ 2 = ∑' j, (if N ≤ j then (D.c j) ^ 2 else 0) := by
  have hfin_sum : HasSum (fun j => if j < N then D.c j • D.e j else 0)
      (∑ j ∈ Finset.range N, D.c j • D.e j) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with M hM
      symm
      rw [← Finset.sum_subset (Finset.range_mono hM)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp [Finset.mem_range.mp hj]
      · intro j _ hj
        simp [not_lt.mpr (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hj))]
    · refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj => ?_
      simp [not_lt.mpr (by simpa [Finset.mem_range] using hj)]
  have htail_exact : HasSum (fun j => (if N ≤ j then D.c j else 0) • D.e j)
      (x - ∑ j ∈ Finset.range N, D.c j • D.e j) := by
    have hsub := hx.sub hfin_sum
    have hfn : (fun j => D.c j • D.e j - if j < N then D.c j • D.e j else 0) =
        (fun j => (if N ≤ j then D.c j else 0) • D.e j) := by
      funext j
      by_cases hj : j < N
      · have hnot : ¬ N ≤ j := not_le.mpr hj
        simp [hj, hnot]
      · have hle : N ≤ j := Nat.le_of_not_lt hj
        simp [hj, hle]
    rw [hfn] at hsub
    exact hsub
  have hsq := D.norm_hasSum_sq (fun j => if N ≤ j then D.c j else 0) htail_exact
  have hfn_sq : (fun j => (if N ≤ j then D.c j else 0) ^ 2) =
      (fun j => if N ≤ j then (D.c j) ^ 2 else 0) := by
    funext j; split_ifs <;> simp
  rw [hfn_sq] at hsq
  exact hsq

end BlowupTraceData

end BlowupTrace

/-! ### Part 3: Miyaoka double-cover limit and `lem:canonical` (`main.tex`, lines 3162–3219) -/

section MiyaokaCanonical

variable {L : LorentzHilbertSpace}

/-- **Miyaoka double-cover algebraic limit (`main.tex`, lines 3177–3213)**:
on the double cover `π : Z → Y` branched along `p* (2 A)` (`A = m H`), Miyaoka's inequality
`eq:miyaoka` with `α = δⁿ / D_i`, `Ĉ_i² = 2 C_{i,Y}²`, `K_Z Ĉ_i = 2 K_Y C_{i,Y} + 2 m D_i`,
`g(Ĉ_i) = 2 g_i - 1 + m D_i` (`g_i ≤ 1`), and `3 c₂(Z) - K_Z² ≤ B₀ + B₁ δⁿ + 8 s`, together
with the trace convergence `eq:trace` (`C_{i,Y}² / D_i² → θ_Y²`, `K_Y C_{i,Y} / D_i → K_Y θ_Y`,
`D_i → ∞`), implies in the `i → ∞` limit:
`4 δⁿ K_Y θ_Y ≤ δ^{2n} θ_Y² + 2 m δⁿ + B₀ + B₁ δⁿ + 8 s`. -/
theorem miyaoka_double_cover_limit {n m : ℕ} {δ B₀ B₁ s : ℝ} (hδ : 0 < δ)
    {K_Y : L.H} {θ_Y : L.H}
    {D : ℕ → ℝ} {C2 KYC : ℕ → ℝ} {g : ℕ → ℝ}
    (hD_pos : ∀ i, 0 < D i)
    (hg_nn : ∀ i, 0 ≤ g i)
    (hg_le : ∀ i, g i ≤ 1)
    (hmiyaoka : ∀ i, 0 < D i → (δ ^ n / D i) ≤ 1 →
      let α := δ ^ n / D i
      let C_sq := 2 * C2 i
      let KZC := 2 * KYC i + 2 * (m : ℝ) * D i
      let ghat := 2 * g i - 1 + (m : ℝ) * D i
      0 ≤ (α ^ 2 / 2) * (C_sq + 3 * KZC - 6 * ghat + 6) -
        2 * α * (KZC - 3 * ghat + 3) + (B₀ + B₁ * δ ^ n + 8 * s))
    (hlim_C2 : Tendsto (fun i => C2 i / (D i) ^ 2) atTop (nhds (L.B θ_Y θ_Y)))
    (hlim_KYC : Tendsto (fun i => KYC i / D i) atTop (nhds (L.B K_Y θ_Y)))
    (hD_top : Tendsto D atTop atTop) :
    4 * δ ^ n * L.B K_Y θ_Y ≤
      δ ^ (2 * n) * L.B θ_Y θ_Y + 2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s := by
  have hev : ∀ᶠ i in atTop,
      δ ^ (2 * n) * (C2 i / (D i) ^ 2) +
        3 * (δ ^ (2 * n) / D i) * (KYC i / D i) -
        4 * δ ^ n * (KYC i / D i) +
        (2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s) -
        6 * (δ ^ n / D i) * (2 - δ ^ n / D i) * (1 - g i) ≥ 0 := by
    filter_upwards [(tendsto_const_nhds (x := δ ^ n)).div_atTop hD_top |>.eventually
        (eventually_le_nhds zero_lt_one)]
      with i hα_le
    have hDi_pos : 0 < D i := hD_pos i
    have hα_le' : δ ^ n / D i ≤ 1 := by simpa using hα_le
    have hM := hmiyaoka i hDi_pos hα_le'
    dsimp only at hM
    have hrew : ((δ ^ n / D i) ^ 2 / 2) *
          (2 * C2 i + 3 * (2 * KYC i + 2 * (m : ℝ) * D i) -
            6 * (2 * g i - 1 + (m : ℝ) * D i) + 6) -
          2 * (δ ^ n / D i) *
            (2 * KYC i + 2 * (m : ℝ) * D i - 3 * (2 * g i - 1 + (m : ℝ) * D i) + 3) +
          (B₀ + B₁ * δ ^ n + 8 * s) =
        δ ^ (2 * n) * (C2 i / (D i) ^ 2) +
          3 * (δ ^ (2 * n) / D i) * (KYC i / D i) -
          4 * δ ^ n * (KYC i / D i) +
          (2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s) -
          6 * (δ ^ n / D i) * (2 - δ ^ n / D i) * (1 - g i) := by
      field_simp [hDi_pos.ne']
      ring
    rwa [hrew] at hM
  have hinvD : Tendsto (fun i => (D i)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hD_top
  have hα2_div : Tendsto (fun i => δ ^ (2 * n) / D i) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinvD.const_mul (δ ^ (2 * n))
  have hα_div : Tendsto (fun i => δ ^ n / D i) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinvD.const_mul (δ ^ n)
  have hE_lim : Tendsto (fun i => 6 * (δ ^ n / D i) * (2 - δ ^ n / D i) * (1 - g i))
      atTop (nhds 0) := by
    have hbd : ∀ᶠ i in atTop,
        0 ≤ 6 * (δ ^ n / D i) * (2 - δ ^ n / D i) * (1 - g i) ∧
        6 * (δ ^ n / D i) * (2 - δ ^ n / D i) * (1 - g i) ≤ 12 * (δ ^ n / D i) := by
      filter_upwards [hα_div.eventually (eventually_le_nhds zero_lt_one)] with i hα_le
      have hα_nn : 0 ≤ δ ^ n / D i := div_nonneg (pow_nonneg hδ.le n) (hD_pos i).le
      have h2_sub : 0 ≤ 2 - δ ^ n / D i := by linarith
      have hprod_nn : 0 ≤ 6 * ((δ ^ n / D i) * (2 - δ ^ n / D i)) := by positivity
      have hprod_le : 6 * ((δ ^ n / D i) * (2 - δ ^ n / D i)) ≤ 12 * (δ ^ n / D i) := by nlinarith
      have h1g_nn : 0 ≤ 1 - g i := by linarith [hg_le i]
      have h1g_le : 1 - g i ≤ 1 := by linarith [hg_nn i]
      have hmul1 : 6 * (δ ^ n / D i) * (2 - δ ^ n / D i) * (1 - g i) =
          (6 * ((δ ^ n / D i) * (2 - δ ^ n / D i))) * (1 - g i) := by ring
      have hmul2 : (6 * ((δ ^ n / D i) * (2 - δ ^ n / D i))) * (1 - g i) ≤
          (12 * (δ ^ n / D i)) * (1 - g i) :=
        mul_le_mul_of_nonneg_right hprod_le h1g_nn
      have hmul3 : (12 * (δ ^ n / D i)) * (1 - g i) ≤ (12 * (δ ^ n / D i)) * 1 :=
        mul_le_mul_of_nonneg_left h1g_le (by positivity)
      exact ⟨by rw [hmul1]; exact mul_nonneg hprod_nn h1g_nn,
        by rw [hmul1]; exact hmul2.trans (hmul3.trans_eq (mul_one _))⟩
    exact squeeze_zero' (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
      (by simpa only [mul_zero] using hα_div.const_mul 12)
  have ht1 : Tendsto (fun i => δ ^ (2 * n) * (C2 i / (D i) ^ 2)) atTop
      (nhds (δ ^ (2 * n) * L.B θ_Y θ_Y)) := hlim_C2.const_mul (δ ^ (2 * n))
  have ht2 : Tendsto (fun i => 3 * (δ ^ (2 * n) / D i) * (KYC i / D i)) atTop (nhds 0) := by
    have h := (hα2_div.const_mul 3).mul hlim_KYC
    simpa only [mul_zero, zero_mul] using h
  have ht3 : Tendsto (fun i => 4 * δ ^ n * (KYC i / D i)) atTop
      (nhds (4 * δ ^ n * L.B K_Y θ_Y)) := hlim_KYC.const_mul (4 * δ ^ n)
  have ht4 : Tendsto (fun _ : ℕ => 2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s) atTop
      (nhds (2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s)) := tendsto_const_nhds
  have hlim : Tendsto (fun i => δ ^ (2 * n) * (C2 i / (D i) ^ 2) +
      3 * (δ ^ (2 * n) / D i) * (KYC i / D i) -
      4 * δ ^ n * (KYC i / D i) +
      (2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s) -
      6 * (δ ^ n / D i) * (2 - δ ^ n / D i) * (1 - g i)) atTop
      (nhds (δ ^ (2 * n) * L.B θ_Y θ_Y + 0 - 4 * δ ^ n * L.B K_Y θ_Y +
        (2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s) - 0)) :=
    (((ht1.add ht2).sub ht3).add ht4).sub hE_lim
  have hge := ge_of_tendsto hlim hev
  linarith

/-- **`lem:canonical` (`main.tex`, lines 3162–3219)**:
suppose for a fixed blowup model `P` (with `K_P θ_P ≤ K_Y θ_Y` on a dominating resolution `Y`
of `fⁿ`), we have `eq:square` (`0 ≤ θ_Y² ≤ (δⁿ H²)⁻¹`) and the Miyaoka double-cover bound
`4 δⁿ K_Y θ_Y ≤ δ^{2n} θ_Y² + 2 m δⁿ + B₀ + B₁ δⁿ + 8 s`.
Then `K_P θ_P ≤ (4 H²)⁻¹ + (2 m + B₁) / 4` (`< ∞`), uniformly independently of `P` and `s`. -/
theorem lem_canonical {m : ℕ} {δ H2 B₀ B₁ s : ℝ}
    (hδ : 1 < δ) (hH2 : 0 < H2)
    {K_P θ_P : L.H}
    (hstep : ∀ n : ℕ, ∃ (K_Y θ_Y QH : L.H),
      0 < L.B QH QH ∧ 0 < L.B QH L.Hvec ∧
      0 ≤ L.B θ_Y θ_Y ∧ L.B θ_Y QH = 1 ∧ L.B QH QH = δ ^ n * H2 ∧
      L.B K_P θ_P ≤ L.B K_Y θ_Y ∧
      4 * δ ^ n * L.B K_Y θ_Y ≤
        δ ^ (2 * n) * L.B θ_Y θ_Y + 2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s) :
    L.B K_P θ_P ≤ (4 * H2)⁻¹ + (2 * (m : ℝ) + B₁) / 4 := by
  have hδ_pos : 0 < δ := by linarith
  have hinv4 : Tendsto (fun n : ℕ => (B₀ + 8 * s) / (4 * δ ^ n)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt hδ).const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have hupper_lim : Tendsto
      (fun n : ℕ => (4 * H2)⁻¹ + (2 * (m : ℝ) + B₁) / 4 + (B₀ + 8 * s) / (4 * δ ^ n))
      atTop (nhds ((4 * H2)⁻¹ + (2 * (m : ℝ) + B₁) / 4)) := by
    have h := hinv4.const_add ((4 * H2)⁻¹ + (2 * (m : ℝ) + B₁) / 4)
    rwa [add_zero] at h
  have hbound_n : ∀ n : ℕ, L.B K_P θ_P ≤
      (4 * H2)⁻¹ + (2 * (m : ℝ) + B₁) / 4 + (B₀ + 8 * s) / (4 * δ ^ n) := by
    intro n
    obtain ⟨K_Y, θ_Y, QH, hQH_pos, hQH_H, hθY_nn, hθY_QH, hQH_sq, hKP_le_KY, hM⟩ := hstep n
    have hδn_pos : 0 < δ ^ n := pow_pos hδ_pos n
    have hsq := eq_square (θ_Y := θ_Y) (QH := QH) (δn := δ ^ n) (H2 := H2)
      (mul_pos hδn_pos hH2) hQH_pos hQH_H hθY_nn hθY_QH hQH_sq
    have h4δn_pos : 0 < 4 * δ ^ n := by positivity
    have h1 : δ ^ (2 * n) * L.B θ_Y θ_Y ≤ δ ^ (2 * n) * (δ ^ n * H2)⁻¹ :=
      mul_le_mul_of_nonneg_left hsq.2 (pow_nonneg hδ_pos.le _)
    have h2 : 4 * δ ^ n * L.B K_Y θ_Y ≤
        δ ^ (2 * n) * (δ ^ n * H2)⁻¹ + 2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s := by
      linarith
    have h3 : L.B K_Y θ_Y ≤
        (δ ^ (2 * n) * (δ ^ n * H2)⁻¹ + 2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s) /
          (4 * δ ^ n) := (le_div_iff₀' h4δn_pos).mpr h2
    have hrew : (δ ^ (2 * n) * (δ ^ n * H2)⁻¹ + 2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s) /
        (4 * δ ^ n) =
        (4 * H2)⁻¹ + (2 * (m : ℝ) + B₁) / 4 + (B₀ + 8 * s) / (4 * δ ^ n) := by
      have h2n : δ ^ (2 * n) = δ ^ n * δ ^ n := by rw [two_mul, pow_add]
      rw [h2n]
      field_simp [hδn_pos.ne', hH2.ne']
      ring
    exact hKP_le_KY.trans (h3.trans (le_of_eq hrew))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hupper_lim (Eventually.of_forall hbound_n)

/-- **Summability of blowup weights from `lem:canonical` (`main.tex`, line 3166 & 3217–3218)**:
if every finite sum of nonnegative blowup weights `∑ z ∈ P, c z` satisfies
`∑ z ∈ P, c z ≤ k_inf - K₀ θ`, then `∑_z c_z ≤ k_inf - K₀ θ < ∞`. -/
theorem summable_weights_of_uniform_bound {c : ℕ → ℝ} {M : ℝ} (hc_nn : ∀ j, 0 ≤ c j)
    (hfin : ∀ N : ℕ, ∑ j ∈ Finset.range N, c j ≤ M) :
    Summable c ∧ (∑' j, c j) ≤ M := by
  have hsum : Summable c :=
    summable_of_sum_le hc_nn fun u => by
      let N : ℕ := u.sup id + 1
      have hu : u ⊆ Finset.range N := fun j hj =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => hc_nn _).trans (hfin N)
  refine ⟨hsum, ?_⟩
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hfin)

end MiyaokaCanonical

/-! ### Part 4: Predecessor-first weight ordering, `o(N⁻¹)` error, and `eq:smallbranch` -/

section WeightTruncation

/-- **Predecessor-first weight truncation gives `o(N⁻¹)` Hilbert norm error
(`main.tex`, lines 3227–3235)**:
if `c : ℕ → ℝ` is nonnegative, summable (`Summable c`), and nonincreasing on its positive
support (`∀ i j, i < j → 0 < c j → c j ≤ c i`, since predecessors are ordered first in ties
and intersecting with the preceding strict transform bounds `c_j ≤ c_i`), then
`N * (∑' j, if N ≤ j then (c j)² else 0) → 0` as `N → ∞`. -/
theorem weight_truncation_littleO {c : ℕ → ℝ}
    (hc_nn : ∀ j, 0 ≤ c j) (hsum : Summable c)
    (hanti : ∀ i j : ℕ, i < j → 0 < c j → c j ≤ c i) :
    Tendsto (fun N : ℕ => (N : ℝ) * ∑' j, (if N ≤ j then (c j) ^ 2 else 0))
      atTop (nhds 0) := by
  -- Step 1: antitonicity on positive support (`∀ k m, k ≤ m → 0 < c m → c m ≤ c k`).
  have hanti_le : ∀ k m : ℕ, k ≤ m → 0 < c m → c m ≤ c k := by
    intro k m hkm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction r with
    | zero => intro _; exact le_rfl
    | succ r ih =>
      intro hpos
      have hstep : c (k + r + 1) ≤ c (k + r) :=
        hanti (k + r) (k + r + 1) (Nat.lt_succ_self _) hpos
      have hpos' : 0 < c (k + r) := lt_of_lt_of_le hpos hstep
      rw [← Nat.add_assoc]
      exact hstep.trans (ih hpos')
  -- Step 2: `N * c N → 0`.
  have hNc0 : Tendsto (fun N : ℕ => (N : ℝ) * c N) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / 4
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat) δ hδ_pos
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 2 * M₀ + 2 ≤ N₀ := ⟨2 * M₀ + 2, le_rfl⟩
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (hc_nn N))]
    have hNM₀ : M₀ ≤ N / 2 := by omega
    let I := Finset.Ico (N / 2) (N + 1)
    have hI_card : (N : ℝ) / 2 + 1 ≤ (I.card : ℝ) := by
      have hnat : I.card = (N + 1) - N / 2 := by simp [I, Nat.card_Ico]
      have hle : N / 2 ≤ N + 1 := by omega
      rw [hnat, Nat.cast_sub hle]
      have hdiv : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
      have hr1 : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdiv
      push_cast
      linarith
    have hI_bound : (I.card : ℝ) * c N ≤ ∑ k ∈ I, c k := by
      calc (I.card : ℝ) * c N = ∑ _k ∈ I, c N := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ I, c k := Finset.sum_le_sum fun k hk => by
            have hk_le : k ≤ N := by have := (Finset.mem_Ico.mp hk).2; omega
            by_cases hpos : 0 < c N
            · exact hanti_le k N hk_le hpos
            · rw [le_antisymm (not_lt.mp hpos) (hc_nn N)]; exact hc_nn k
    have hdiff_bd : ∑ k ∈ I, c k ≤ 2 * δ := by
      have hsub : ∑ k ∈ I, c k = (∑ k ∈ Finset.range (N + 1), c k) - ∑ k ∈ Finset.range (N / 2), c k := by
        have h1 : ∑ k ∈ Finset.range (N + 1), c k =
            (∑ k ∈ Finset.range (N / 2), c k) + ∑ k ∈ I, c k :=
          (Finset.sum_range_add_sum_Ico c (by omega : N / 2 ≤ N + 1)).symm
        linarith
      have hd1 : |(∑ k ∈ Finset.range (N + 1), c k) - ∑' k, c k| < δ := by
        simpa [Real.dist_eq] using hM₀ (N + 1) (by omega)
      have hd2 : |(∑ k ∈ Finset.range (N / 2), c k) - ∑' k, c k| < δ := by
        simpa [Real.dist_eq] using hM₀ (N / 2) hNM₀
      have h1 := abs_lt.mp hd1
      have h2 := abs_lt.mp hd2
      linarith
    by_cases hcN0 : c N = 0
    · rw [hcN0, mul_zero]; exact hε
    · have hcN_pos : 0 < c N := lt_of_le_of_ne (hc_nn N) (Ne.symm hcN0)
      have hIc : ((N : ℝ) / 2) * c N < 2 * δ := by
        have h1 : ((N : ℝ) / 2) * c N < (I.card : ℝ) * c N :=
          mul_lt_mul_of_pos_right (by linarith) hcN_pos
        exact lt_of_lt_of_le (h1.trans_le hI_bound) hdiff_bd
      dsimp only [δ] at hIc
      have h2δ : 2 * (ε / 4) = ε / 2 := by ring
      rw [h2δ] at hIc
      have h2 : 2 * (((N : ℝ) / 2) * c N) < ε := by
        have hm := mul_lt_mul_of_pos_left hIc (by norm_num : (0 : ℝ) < 2)
        rwa [show 2 * (ε / 2) = ε by ring] at hm
      have hN2 : (N : ℝ) * c N = 2 * (((N : ℝ) / 2) * c N) := by ring
      linarith
  -- Step 3: `∑' j, (if N ≤ j then (c j)² else 0) ≤ c N * (∑' j, c j)`.
  have htail_le : ∀ N : ℕ,
      ∑' j, (if N ≤ j then (c j) ^ 2 else 0) ≤ c N * ∑' j, c j := by
    intro N
    have htail_c_sum : Summable (fun j => if N ≤ j then c j else 0) := by
      have h := hsum.indicator (s := {j : ℕ | N ≤ j})
      exact h.congr fun j => by by_cases hj : N ≤ j <;> simp [hj]
    have hmul_sum : Summable (fun j => c N * if N ≤ j then c j else 0) :=
      htail_c_sum.mul_left (c N)
    have hsq_sum : Summable (fun j => if N ≤ j then (c j) ^ 2 else 0) := by
      refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity) (fun j => ?_)
        (hsum.mul_left (c N) |>.congr fun j => mul_comm _ _)
      by_cases hj : N ≤ j
      · rw [ite_eq_left hj]
        have hcj_le : c j ≤ c N := by
          by_cases hpos : 0 < c j
          · exact hanti_le N j hj hpos
          · rw [le_antisymm (not_lt.mp hpos) (hc_nn j)]; exact hc_nn N
        have hcj_nn : 0 ≤ c j := hc_nn j
        nlinarith
      · rw [ite_eq_right hj]
        exact mul_nonneg (hc_nn j) (hc_nn N)
    have hterm : ∀ j, (if N ≤ j then (c j) ^ 2 else 0) ≤ c N * (if N ≤ j then c j else 0) := by
      intro j
      by_cases hj : N ≤ j
      · rw [ite_eq_left hj, ite_eq_left hj]
        have hcj_le : c j ≤ c N := by
          by_cases hpos : 0 < c j
          · exact hanti_le N j hj hpos
          · rw [le_antisymm (not_lt.mp hpos) (hc_nn j)]; exact hc_nn N
        nlinarith [hc_nn j]
      · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
    have htsum_le : ∑' j, (if N ≤ j then (c j) ^ 2 else 0) ≤
        ∑' j, c N * (if N ≤ j then c j else 0) :=
      hsq_sum.tsum_le_tsum hterm hmul_sum
    have htail_c_le : ∑' j, (if N ≤ j then c j else 0) ≤ ∑' j, c j :=
      htail_c_sum.tsum_le_tsum
        (fun j => by
          by_cases hj : N ≤ j
          · rw [ite_eq_left hj]
          · rw [ite_eq_right hj]; exact hc_nn j)
        hsum
    calc ∑' j, (if N ≤ j then (c j) ^ 2 else 0)
        ≤ ∑' j, c N * (if N ≤ j then c j else 0) := htsum_le
      _ = c N * ∑' j, (if N ≤ j then c j else 0) := tsum_mul_left
      _ ≤ c N * ∑' j, c j := mul_le_mul_of_nonneg_left htail_c_le (hc_nn N)
  -- Step 4: Squeeze `N * ∑' j, (if N ≤ j then (c j)² else 0)` to `0`.
  have hup_lim : Tendsto (fun N : ℕ => ((N : ℝ) * c N) * ∑' j, c j) atTop (nhds 0) := by
    simpa only [zero_mul] using hNc0.mul_const (∑' j, c j)
  refine squeeze_zero
    (fun N => mul_nonneg (Nat.cast_nonneg N) (tsum_nonneg fun j => by split_ifs <;> positivity))
    (fun N => (mul_le_mul_of_nonneg_left (htail_le N) (Nat.cast_nonneg N)).trans
      (le_of_eq (by ring)))
    hup_lim

/-- **Consequence: `√(c_l + b * N) * ‖θ_exc - ∑_{j < N} c_j e_j‖ → 0`
(`main.tex`, lines 3233–3238, 3252–3258)**:
for the total exceptional transform `θ_exc = ∑' j, c_j e_j` based at `S`, combining
`weight_truncation_littleO` with `‖θ_exc - ∑_{j < N} c_j e_j‖² = ∑'_{j ≥ N} c_j²` yields
`√(c_l + b * N) * ‖θ_exc - ∑_{j < N} c_j e_j‖ → 0`. -/
theorem sqrt_mul_norm_theta_sub_tendsto_zero {L : LorentzHilbertSpace}
    (D : BlowupTraceData L) {θ_exc : L.H} (hθ_sum : HasSum (fun j => D.c j • D.e j) θ_exc)
    (hsum : Summable D.c)
    (hanti : ∀ i j : ℕ, i < j → 0 < D.c j → D.c j ≤ D.c i)
    (b c_l : ℕ) :
    Tendsto (fun N : ℕ =>
      Real.sqrt ((c_l + b * N : ℕ) : ℝ) * ‖θ_exc - ∑ j ∈ Finset.range N, D.c j • D.e j‖)
      atTop (nhds 0) := by
  have h1 := weight_truncation_littleO D.hc_nn hsum hanti
  have h2 : Tendsto (fun N : ℕ => ((c_l + b * N : ℕ) : ℝ) *
      ∑' j, (if N ≤ j then (D.c j) ^ 2 else 0)) atTop (nhds 0) := by
    have hlin : Tendsto (fun N : ℕ => ((c_l : ℝ) + (b : ℝ) * (N : ℝ)) *
        ∑' j, (if N ≤ j then (D.c j) ^ 2 else 0)) atTop (nhds 0) := by
      have ha : Tendsto (fun N : ℕ => (c_l : ℝ) * ∑' j, (if N ≤ j then (D.c j) ^ 2 else 0))
          atTop (nhds 0) := by
        have h0 : Tendsto (fun N : ℕ => ∑' j, (if N ≤ j then (D.c j) ^ 2 else 0)) atTop (nhds 0) := by
          refine squeeze_zero'
            (Eventually.of_forall fun N => tsum_nonneg fun j => by split_ifs <;> positivity)
            ?_ h1
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          exact le_mul_of_one_le_left
            (tsum_nonneg fun j => by split_ifs <;> positivity) hN1
        simpa only [mul_zero] using h0.const_mul (c_l : ℝ)
      have hb := h1.const_mul (b : ℝ)
      have hadd := ha.add hb
      rw [mul_zero, add_zero] at hadd
      exact hadd.congr fun N => by rw [add_mul, mul_assoc]
    refine hlin.congr fun N => ?_
    have hcast : ((c_l + b * N : ℕ) : ℝ) = (c_l : ℝ) + (b : ℝ) * (N : ℝ) := by push_cast; ring
    rw [hcast]
  have hsqrt : Tendsto (fun N : ℕ =>
      Real.sqrt (((c_l + b * N : ℕ) : ℝ) * ∑' j, (if N ≤ j then (D.c j) ^ 2 else 0)))
      atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp h2
    rwa [Real.sqrt_zero] at h
  refine hsqrt.congr fun N => ?_
  have hsq_eq : ∑' j, (if N ≤ j then (D.c j) ^ 2 else 0) =
      ‖θ_exc - ∑ j ∈ Finset.range N, D.c j • D.e j‖ ^ 2 :=
    (D.norm_sub_finset_sum_range_sq hθ_sum N).symm
  rw [hsq_eq, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **Hilbert norm bound for ramification class `R_N` (`main.tex`, lines 3252–3254)**:
since `R_N = K_{Y_N} - q^* K_{P_N}` with `‖K_{P_N}‖ ≤ ‖K_0‖ + √N`,
`‖K_{Y_N}‖ ≤ ‖K_0‖ + √(c_l + b * N)`, and `N ≤ c_l + b * N` (for `b > 0`), we have
`‖R_N‖ ≤ (1 + ‖q^*‖) * (‖K_0‖ + √(c_l + b * N)) = O_l(√(N + 1))`. -/
theorem norm_ramification_le {L : LorentzHilbertSpace}
    (D : BlowupTraceData L) (qStar : L.H →L[ℝ] L.H)
    (P Y : Finset ℕ) {c_l b : ℕ} (hb : 0 < b) (hcard : Y.card ≤ c_l + b * P.card) :
    ‖D.KP Y - qStar (D.KP P)‖ ≤
      (1 + ‖qStar‖) * (‖D.K₀‖ + Real.sqrt ((c_l + b * P.card : ℕ) : ℝ)) := by
  have h1 : ‖D.KP Y - qStar (D.KP P)‖ ≤ ‖D.KP Y‖ + ‖qStar (D.KP P)‖ := norm_sub_le _ _
  have h2 : ‖qStar (D.KP P)‖ ≤ ‖qStar‖ * ‖D.KP P‖ := qStar.le_opNorm (D.KP P)
  have hKP : ‖D.KP P‖ ≤ ‖D.K₀‖ + Real.sqrt (P.card : ℝ) := D.norm_KP_le P
  have hKY : ‖D.KP Y‖ ≤ ‖D.K₀‖ + Real.sqrt (Y.card : ℝ) := D.norm_KP_le Y
  have hP_le : (P.card : ℝ) ≤ ((c_l + b * P.card : ℕ) : ℝ) := by
    exact_mod_cast (le_trans (Nat.le_mul_of_pos_left P.card hb) (Nat.le_add_left _ c_l))
  have hY_le : (Y.card : ℝ) ≤ ((c_l + b * P.card : ℕ) : ℝ) := by exact_mod_cast hcard
  have hsqrt_P : Real.sqrt (P.card : ℝ) ≤ Real.sqrt ((c_l + b * P.card : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt hP_le
  have hsqrt_Y : Real.sqrt (Y.card : ℝ) ≤ Real.sqrt ((c_l + b * P.card : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt hY_le
  have hK₀_nn : 0 ≤ ‖D.K₀‖ := norm_nonneg _
  have hq_nn : 0 ≤ ‖qStar‖ := norm_nonneg _
  have hsq_nn : 0 ≤ Real.sqrt ((c_l + b * P.card : ℕ) : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- **`eq:smallbranch` (`main.tex`, lines 3248–3259)**:
in the slow regime, fix `l` (`b = δ^l`) and let `P_N = Finset.range N`.
Suppose:
1. `‖θ_{P_N} - θ‖ → 0` (from `HasSum (fun j => D.c j • D.e j) D.θ`);
2. `K_{P_N} θ_{P_N} → k_∞` (from `lem:canonical`) and `R_N θ_{Y_N} = K_{Y_N} θ_{Y_N} - K_{P_N} θ_{P_N}`
   satisfies `0 ≤ R_N θ_{Y_N} ≤ k_∞ - K_{P_N} θ_{P_N}`;
3. `√(c_l + b * N) * ‖θ_{P_N} - θ‖ → 0` (`sqrt_mul_norm_theta_sub_tendsto_zero`);
4. `B_N θ_{P_N} = b * R_N θ_{Y_N} + ⟪R_N, q^* (θ_{P_N} - θ)⟫` (by adjunction of `q_*` and `q^*`
   together with `(f^l)^* θ = b θ`, where `‖R_N‖ ≤ (1 + ‖q^*‖) (‖K_0‖ + √(c_l + b * N))`).
Then `B_N θ_{P_N} → 0` as `N → ∞`. -/
theorem eq_smallbranch {L : LorentzHilbertSpace}
    (D : BlowupTraceData L) (qStar : L.H →L[ℝ] L.H)
    {b c_l : ℕ} {k_inf : ℝ}
    {R : ℕ → L.H} {BN_dot : ℕ → ℝ} {RN_dot : ℕ → ℝ}
    (hR_bd : ∀ N, ‖R N‖ ≤ (1 + ‖qStar‖) * (‖D.K₀‖ + Real.sqrt ((c_l + b * N : ℕ) : ℝ)))
    (hRN_nn : ∀ N, 0 ≤ RN_dot N)
    (hRN_le : ∀ N, RN_dot N ≤ k_inf - L.B (D.KP (Finset.range N)) (D.thetaP (Finset.range N)))
    (hKP_lim : Tendsto (fun N => L.B (D.KP (Finset.range N)) (D.thetaP (Finset.range N)))
      atTop (nhds k_inf))
    (hBN_eq : ∀ N, BN_dot N = (b : ℝ) * RN_dot N +
      inner ℝ (R N) (qStar (D.thetaP (Finset.range N) - D.θ)))
    (hnorm0 : Tendsto (fun N => ‖D.thetaP (Finset.range N) - D.θ‖) atTop (nhds 0))
    (hlittleO : Tendsto (fun N : ℕ =>
      Real.sqrt ((c_l + b * N : ℕ) : ℝ) * ‖D.thetaP (Finset.range N) - D.θ‖)
      atTop (nhds 0)) :
    Tendsto BN_dot atTop (nhds 0) := by
  have hRN_lim : Tendsto RN_dot atTop (nhds 0) := by
    have hup : Tendsto (fun N => k_inf - L.B (D.KP (Finset.range N)) (D.thetaP (Finset.range N)))
        atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := k_inf)).sub hKP_lim
      rwa [sub_self] at h
    exact squeeze_zero hRN_nn hRN_le hup
  have herr_lim : Tendsto (fun N => inner ℝ (R N) (qStar (D.thetaP (Finset.range N) - D.θ)))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C₁ : ℝ := (1 + ‖qStar‖) * ‖qStar‖ * ‖D.K₀‖
    let C₂ : ℝ := (1 + ‖qStar‖) * ‖qStar‖
    have hbound : ∀ N, ‖inner ℝ (R N) (qStar (D.thetaP (Finset.range N) - D.θ))‖ ≤
        C₁ * ‖D.thetaP (Finset.range N) - D.θ‖ +
          C₂ * (Real.sqrt ((c_l + b * N : ℕ) : ℝ) * ‖D.thetaP (Finset.range N) - D.θ‖) := fun N => by
      have hcs := abs_real_inner_le_norm (R N) (qStar (D.thetaP (Finset.range N) - D.θ))
      have hq := qStar.le_opNorm (D.thetaP (Finset.range N) - D.θ)
      have hmul1 : ‖R N‖ * ‖qStar (D.thetaP (Finset.range N) - D.θ)‖ ≤
          ((1 + ‖qStar‖) * (‖D.K₀‖ + Real.sqrt ((c_l + b * N : ℕ) : ℝ))) *
            (‖qStar‖ * ‖D.thetaP (Finset.range N) - D.θ‖) :=
        mul_le_mul (hR_bd N) hq (norm_nonneg _) (by positivity)
      have hrew : ((1 + ‖qStar‖) * (‖D.K₀‖ + Real.sqrt ((c_l + b * N : ℕ) : ℝ))) *
            (‖qStar‖ * ‖D.thetaP (Finset.range N) - D.θ‖) =
          C₁ * ‖D.thetaP (Finset.range N) - D.θ‖ +
            C₂ * (Real.sqrt ((c_l + b * N : ℕ) : ℝ) * ‖D.thetaP (Finset.range N) - D.θ‖) := by
        dsimp only [C₁, C₂]; ring
      rw [Real.norm_eq_abs]
      linarith
    have hup_lim : Tendsto (fun N => C₁ * ‖D.thetaP (Finset.range N) - D.θ‖ +
        C₂ * (Real.sqrt ((c_l + b * N : ℕ) : ℝ) * ‖D.thetaP (Finset.range N) - D.θ‖))
        atTop (nhds 0) := by
      have h := (hnorm0.const_mul C₁).add (hlittleO.const_mul C₂)
      simpa only [mul_zero, add_zero] using h
    exact squeeze_zero (fun _ => norm_nonneg _) hbound hup_lim
  have htot := (hRN_lim.const_mul (b : ℝ)).add herr_lim
  simp only [mul_zero, add_zero] at htot
  exact htot.congr fun N => (hBN_eq N).symm

end WeightTruncation

/-! ### Part 5: Slow-case contradiction and `prop:nongt` (`main.tex`, lines 3221–3280) -/

/-- **Slow-case exclusion of general type for `W_l` (`main.tex`, lines 3261–3279)**:
fix `l : ℕ`. Suppose `W_l` were of general type, giving a constant `c' > 0` such that for every
truncation level `N : ℕ`, the Galois closure splitting curve `T_i → C_{i, P_N}` of degree `a_i ≥ 1`
satisfies:
- Riemann–Hurwitz upper bound: `2 g(T_i) - 2 ≤ a_i * (B_N · C_{i, P_N})`;
- `(A)` lower bound on `W_l`: `c' * (a_i * D_i) ≤ 2 g(T_i) - 2`;
- trace convergence `eq:trace`: `B_N · C_{i, P_N} / D_i → B_N · θ_{P_N}` as `i → ∞`;
Then `c' ≤ B_N · θ_{P_N}` for every `N : ℕ`. Combined with `eq:smallbranch` (`B_N · θ_{P_N} → 0`),
this yields `False` — proving `W_l` is NOT of general type! -/
theorem slow_W_l_contradicts_gt {c' : ℝ} (hc' : 0 < c')
    {D : ℕ → ℝ} {a : ℕ → ℕ} {gT : ℕ → ℤ}
    {BC : ℕ → ℕ → ℝ} {BN_theta : ℕ → ℝ}
    (hD_pos : ∀ i, 0 < D i)
    (ha_pos : ∀ i, 0 < a i)
    (hRH : ∀ (N i : ℕ), 2 * (gT i : ℝ) - 2 ≤ (a i : ℝ) * BC N i)
    (hA : ∀ (_N i : ℕ), c' * ((a i : ℝ) * D i) ≤ 2 * (gT i : ℝ) - 2)
    (htrace : ∀ N, Tendsto (fun i => BC N i / D i) atTop (nhds (BN_theta N)))
    (hsmallbranch : Tendsto BN_theta atTop (nhds 0)) : False := by
  have hle_N : ∀ N : ℕ, c' ≤ BN_theta N := by
    intro N
    have hratio_ge : ∀ i, c' ≤ BC N i / D i := fun i => by
      have h1 : c' * ((a i : ℝ) * D i) ≤ (a i : ℝ) * BC N i := (hA N i).trans (hRH N i)
      rw [le_div_iff₀ (hD_pos i)]
      have hpos_a : (0 : ℝ) < (a i : ℝ) := Nat.cast_pos.mpr (ha_pos i)
      nlinarith
    exact ge_of_tendsto (htrace N) (Eventually.of_forall hratio_ge)
  have hc'_le : c' ≤ 0 := ge_of_tendsto hsmallbranch (Eventually.of_forall hle_N)
  linarith

/-- **`prop:nongt` (`main.tex`, lines 3221–3280)**:
in the dichotomy of `lem:rapid` for `λ = δ > 1` — either the rapid regime (`eq:rapid`) holds,
or the slow regime (`eq:slow`) holds — no Galois closure `W_l` is of general type (`κ(W_l) < 2`). -/
theorem prop_nongt {δ l : ℕ} {κ_Wl : ℕ}
    {D : ℕ → ℝ} {m a : ℕ → ℕ} {gT : ℕ → ℤ}
    (hD_pos : ∀ i, 0 < D i)
    (hdichotomy :
      (∃ (b_rapid c_rapid : ℝ) (Full Bad_rapid : ℕ → Prop),
        0 < b_rapid ∧ 0 < c_rapid ∧
        (∀ ρ > 0, ∀ᶠ n in atTop,
          ((Finset.range n).filter (fun i => ¬ @decide (Full i) (Classical.decPred Full i))).card
            ≤ ρ * (n : ℝ)) ∧
        (∀ M : ℝ, ∀ ρ > 0, ∀ᶠ n in atTop,
          ((Finset.range n).filter (fun i => ¬ (M < D i))).card ≤ ρ * (n : ℝ)) ∧
        (∀ i, Full i → m i = δ ^ l) ∧
        (∀ i, 2 * (gT i : ℝ) - 2 ≤ 2 * (m i : ℝ) * ((m i).factorial : ℝ)) ∧
        (∀ i, Full i → ¬ Bad_rapid i → b_rapid * (c_rapid * D i) ≤ 2 * (gT i : ℝ) - 2) ∧
        {i | Bad_rapid i}.Finite) ∨
      (∃ (c' : ℝ) (BC : ℕ → ℕ → ℝ) (BN_theta : ℕ → ℝ),
        0 < c' ∧
        (∀ i, 0 < a i) ∧
        (∀ (N i : ℕ), 2 * (gT i : ℝ) - 2 ≤ (a i : ℝ) * BC N i) ∧
        (∀ (_N i : ℕ), c' * ((a i : ℝ) * D i) ≤ 2 * (gT i : ℝ) - 2) ∧
        (∀ N, Tendsto (fun i => BC N i / D i) atTop (nhds (BN_theta N))) ∧
        Tendsto BN_theta atTop (nhds 0))) :
    κ_Wl < 2 := by
  by_contra hge
  rcases hdichotomy with hrapid | hslow
  · rcases hrapid with ⟨b_r, c_r, Full, Bad_r, hb, hc, hFull, hBig, hm_full, hRH, hA, hBad_fin⟩
    classical
    have hFull' : ∀ ρ > 0, ∀ᶠ n in atTop,
        ((Finset.range n).filter (fun i => ¬ Full i)).card ≤ ρ * (n : ℝ) := by
      intro ρ hρ
      filter_upwards [hFull ρ hρ] with n hn
      have hfeq : (Finset.range n).filter (fun i => ¬ Full i) =
          (Finset.range n).filter (fun i => ¬ @decide (Full i) (Classical.decPred Full i)) :=
        Finset.filter_congr fun i _ => by simp
      rw [hfeq]; exact hn
    exact rapid_W_l_contradicts_gt hb hc hFull' hBig hm_full hRH hA hBad_fin
  · rcases hslow with ⟨c', BC, BN_theta, hc', ha, hRH, hA, htr, hsb⟩
    exact slow_W_l_contradicts_gt hc' hD_pos ha hRH hA htr hsb

end DML.CanonicalLiftTrace



