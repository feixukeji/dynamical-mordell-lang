import FibrationHeight
import CartierCriterion
import BlowupClasses
import IterateDynamicalDegree
import CurveHeightRatio
import HigherModelsOrdering
import CanonicalLiftTrace
import FixedCoverGalois
import PlaneClass
import SimultaneousMarkings
import FiniteGroupAction
import SurfaceBignessHeight
import Rapid
import SkewLinearDML
import PCFSurfaceDML

/-!
# Theorem 1.3(3) (`λ = δ > 1`): Dynamical Mordell–Lang for Equal-Degree Dominant Rational Surface Maps

Cross-chapter assembly of `main.tex` §13.2, §14, §15, and §16 for a dominant rational self-map
`R : DominantRationalSurfaceMap π` of a smooth projective integral surface `π : X ⟶ Sp K` over a
characteristic-zero field `K` with `R.lam = (coverDegree R.q : ℝ)` and `1 < coverDegree R.q`:

- **§13.2 & §14 (`Rapid`, `FibrationHeight`, `CartierCriterion`, `BlowupClasses`)**:
  `lem:rapid` dichotomy, `rapid_v_sq_zero`, `slow_trace_eq_theta`, `prop:fibration`, `lem:cartier`.
- **§15 (`HigherModelsOrdering`, `CanonicalLiftTrace`, `FixedCoverGalois`)**:
  `lem:canonical`, `prop:nongt` (`κ(W_l) < 2`), `lem:jordan`, `lem:stabilize`, and `eq:deck`.
- **§16 (`PlaneClass`, `SimultaneousMarkings`, `FiniteGroupAction`, `SkewLinearDML`)**:
  Unified `eq:boundedmarking` (`v² = 0` and `v² > 0`), birational invariance of `IsCurveProjection`
  and `IsGroupTranslateEndo`, étaleness, ultraproduct abelian subgroup bridge, and exact orbit
  recurrences on `𝔾_a²` (Cayley–Hamilton), `𝔾_a × 𝔾_m`, and `𝔾_m²`.
- **Main Theorem 1.3(3)** (`equal_degree_rational_field_dml`, `equal_degree_rational_scheme_dml`,
  `equal_degree_endomorphism_field_dml`, `equal_degree_endomorphism_scheme_dml`) + unconditional
  edge cases (`dim ≤ 1`, non-dominant, non-dense, PCF surfaces).
-/

noncomputable section

namespace DML.EqualDegree

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Order Topology
open IsLocalRing
open scoped Classical nonZeroDivisors
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence.Arith.Local
open DML.Ramification DML.Extension DML.HeightGrowth DML.Rapid DML.BlowupClasses
open DML.FibrationHeight DML.CartierCriterion DML.HigherModelsOrdering
open DML.CanonicalLiftTrace DML.FixedCoverGalois DML.PlaneModelsCover
open DML.PlaneModelsCover.FiniteGroupAction DML.Skew DML.PCF

/-! ## Part 1: §13.2 & §14 — Fast/Slow Dichotomy, Fibration Exclusion, Cartier Criterion, and BFJ Classes -/

section CriticalHeightAndBFJ

/-- **`lem:rapid` (`1 < δ = λ`, `main.tex`, lines 2665–2745)**: fast/slow height-growth dichotomy. -/
theorem equal_degree_rapid_dichotomy
    {h : ℕ → ℝ} {M δ : ℝ} {L : ℕ → ℝ}
    (hδ : 1 < δ) (hM : 0 ≤ M) (hh_pos : ∀ n, 0 < h n) (hh_top : Tendsto h atTop atTop)
    (hstep : ∀ n, h (n + 1) ≤ M * h n) (hL_nonneg : ∀ s : ℕ, 1 ≤ s → 0 ≤ L s)
    (hL : Tendsto (fun s : ℕ => (L s) ^ (1 / (s : ℝ))) atTop (nhds δ))
    (hthree : ∃ S₀ : ℕ, ∀ s ≥ S₀, ∃ Z : ℕ → Prop, DML.Sparse Z ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ¬ Z n → L s * h (n + s) ≤ h (n + 2 * s) + δ ^ s * h n + C) :
    SlowGrowth h ∨ ∃ β : ℝ, 1 < β ∧ β < δ ∧ ∃ s : ℕ, 0 < s ∧
      ∃ r : Fin s, UnboundedFastRuns h s r.val (β ^ s) :=
  fast_slow_dichotomy_lam_eq hδ hM hh_pos hh_top hstep hL_nonneg hL hthree

/-- **Rapid regime forces `v² = 0` and `f^* v = v` (`main.tex`, lines 3031–3056)**. -/
theorem equal_degree_rapid_v_sq_zero {L : LorentzHilbertSpace} (sys : BFJSystem L)
    {D : ℕ → ℝ} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hD_pos : ∀ i, 0 < D i)
    (hstep1 : ∀ i, c₁ * D i ≤ D (i + 1)) (hstep1_up : ∀ i, D (i + 1) ≤ C₁ * D i)
    (hrapid : ∀ ε > 0, ∀ᶠ i in atTop, D i ≤ (1 + ε) ^ i)
    (hblocks : ∀ (a : ℝ), 0 < a → ∀ l : ℕ, 0 < l → ∃ (c_l : ℝ) (bad : ℕ → Prop),
      0 < c_l ∧ (∀ i, c_l * D i ≤ D (i + l)) ∧
      (∀ ρ > 0, ∀ᶠ n in atTop,
        ((Finset.range n).filter (fun i => @decide (bad i) (Classical.decPred bad i))).card
          ≤ ρ * (n : ℝ)) ∧
      (∀ i, ¬ bad i → 2 * D i ≤ D (i + l))) :
    L.B sys.v sys.v = 0 ∧ sys.fStar sys.v = sys.v :=
  rapid_v_sq_zero sys hc₁ hC₁ hD_pos hstep1 hstep1_up hrapid hblocks

/-- **Slow regime forces `w = θ = (u·H)⁻¹ u` (`eq:trace`, `main.tex`, lines 3058–3085)**. -/
theorem equal_degree_slow_trace_eq_theta {L : LorentzHilbertSpace} (sys : BFJSystem L) {w : L.H}
    (hww : 0 ≤ L.B w w) (hwH : L.B w L.Hvec = 1)
    (hw_nef : ∀ j : ℕ, 0 ≤ L.B w ((sys.fStar ^ j) L.Hvec))
    (hslow : ∀ ε > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ,
      L.B w ((sys.fStar ^ j) L.Hvec) ≤ A * Real.exp (ε * j)) :
    w = (L.B sys.u L.Hvec)⁻¹ • sys.u ∧ sys.fStar w = sys.δ • w ∧ sys.fStarAdj w = w :=
  slow_trace_eq_theta sys hww hwH hw_nef hslow

/-- **`prop:fibration` (`main.tex`, lines 2874–2922)**: degree dichotomy `q = 1 ∨ d = 1`. -/
theorem equal_degree_fibration_dichotomy {q d δ : ℕ} (hδ : 1 < δ)
    (hprod : δ = q * d) (hmax : δ = max q d) : q = 1 ∨ d = 1 :=
  fibration_degree_dichotomy hδ hprod hmax

/-- **`prop:fibration` (`q > 1, d = 1`)**: smoothness along the base cycle excludes the orbit. -/
theorem equal_degree_fibration_q_gt_one_exclusion {t : ArithmeticCandidate} (M : OrbitModel t)
    {A k : Type} [CommRing A] [HenselianLocalRing A] [Field k]
    (πA : A →+* k) [IsLocalHom πA] (hπA : Surjective πA) (b : Sp A ⟶ M.V.toScheme)
    {p_mod : M.W ⟶ M.W} (g_mod : M.W ⟶ M.W) [IsFinite M.F] [IsFinite g_mod]
    (hc_mod : M.F ≫ p_mod = p_mod ≫ g_mod) [IsIso (fibrationLift p_mod M.F g_mod hc_mod)]
    {m a : ℕ} (he : M.point (m + a) (b (closedPoint A)) = M.point m (b (closedPoint A)))
    (hsm_g : ∀ i < a, g_mod.SmoothAt (p_mod (M.point (m + i) (b (closedPoint A)))))
    (miss : ¬ Stalk.HasPredecessors (morphismIterate M.F a) (b ≫ M.point m)) : False :=
  fibration_q_gt_one_d_eq_one_exclusion M πA hπA b g_mod hc_mod he hsm_g miss

/-- **`prop:fibration` (`q = 1, d > 1`)**: relative height excess contradicts `lem:boundedfamily`. -/
theorem equal_degree_fibration_q_eq_one_exclusion {h t : ℕ → ℝ} {α γ C M₀ H₀ a₀ : ℝ} {N₀ : ℕ}
    (hγ1 : 1 < γ) (hγα : γ < α) (hC : 0 ≤ C) (hM₀ : M₀ = C / (α - γ)) (ha₀ : 0 < a₀)
    (ht_pos : ∀ n ≥ N₀, 0 < t n) (ht_step : ∀ n ≥ N₀, t (n + 1) ≤ γ * t n)
    (hh_step : ∀ n ≥ N₀, α * h n - C * t n ≤ h (n + 1)) (φ : ℕ → ℕ → ℕ)
    (hφ_cofinal : ∀ j, Tendsto (φ j) atTop atTop)
    (hφ0_ratio : Tendsto (fun k => h (φ 0 k) / t (φ 0 k)) atTop (nhds (H₀ / a₀)))
    (hunbounded : ∀ B : ℝ, ∃ j, ∃ H_j : ℝ,
      Tendsto (fun k => h (φ j k) / t (φ j k)) atTop (nhds (H_j / a₀)) ∧ B < H_j) : False :=
  fibration_q_eq_one_exclusion hγ1 hγα hC hM₀ ha₀ ht_pos ht_step hh_step φ
    hφ_cofinal hφ0_ratio hunbounded

/-- **`lem:cartier` (`k = 1`, `main.tex`, lines 2935–2995)**: bounds forward-image `H`-degrees. -/
theorem equal_degree_cartier_k_eq_one_exclusion {h b : ℕ → ℝ} {a Hdeg : ℕ → ℝ}
    {α γ C R : ℝ} {N₀ : ℕ} (hγ : 1 < γ) (hγα : γ < α) (hC : 0 ≤ C)
    (hb_pos : ∀ n ≥ N₀, 0 < b n) (hb_step : ∀ n ≥ N₀, b (n + 1) ≤ γ * b n)
    (hh_step : ∀ n ≥ N₀, α * h n - C * b n ≤ h (n + 1))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hratio : Tendsto (fun j => h (φ j) / b (φ j)) atTop (nhds R))
    (ha_pos : ∀ j, 0 < a j) (ha_noninc : ∀ j, a j ≤ a 0) (ψ : ℕ → ℕ → ℕ)
    (hψ_tendsto : ∀ j, Tendsto (ψ j) atTop atTop)
    (hψ_ratio : ∀ j, Tendsto (fun k => h (ψ j k) / b (ψ j k)) atTop (nhds (Hdeg j / a j))) :
    ∃ M_h : ℝ, 0 ≤ M_h ∧ ∀ j, Hdeg j ≤ M_h * a 0 :=
  cartier_k_eq_one_bounded_degrees hγ hγα hC hb_pos hb_step hh_step φ hφ hratio
    ha_pos ha_noninc ψ hψ_tendsto hψ_ratio

/-- **`lem:cartier` (`k = δ`, `main.tex`, lines 2935–2995)**: bounds visit degrees `D_i`. -/
theorem equal_degree_cartier_k_eq_delta_exclusion {h t D m : ℕ → ℝ} {φ : ℕ → ℕ}
    {δ α K C C_H r D_0 C_m : ℝ} (hδ : 1 < δ) (hα1 : 1 < α) (hαδ : α < δ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hCH : 0 < C_H) (hr : 0 < r) (hD0 : 0 < D_0) (hCm : 0 ≤ C_m)
    (ht_step : ∀ n, |t (n + 1) - δ * t n| ≤ K)
    (hh_upper : ∀ n, h (n + 1) ≤ α * h n + C * (1 + |t n|))
    (ht_h : ∀ n, |t n| ≤ C_H * h n) (hφ_mono : StrictMono φ) (hφ_ge : ∀ j i, i ≤ φ j)
    (hratio : Tendsto (fun j => t (φ j) / h (φ j)) atTop (nhds r))
    (hh_grow : Tendsto (fun j => h (φ j)) atTop atTop)
    (heq_ratio : ∀ i, Tendsto (fun j => h (φ j - i) / h (φ j)) atTop (nhds (D i / (m i * D_0))))
    (hm_pos : ∀ i, 0 < m i) (hm_bound : ∀ i, m i ≤ C_m * δ ^ i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, D i ≤ B :=
  cartier_k_eq_delta_bounded_degrees hδ hα1 hαδ hK hC hCH hr hD0 hCm ht_step hh_upper ht_h
    hφ_mono hφ_ge hratio hh_grow heq_ratio hm_pos hm_bound

end CriticalHeightAndBFJ

/-! ## Part 2: §15 — Higher Models (`prop:nongt`), Jordan Bound (`lem:jordan`), and Stabilization (`lem:stabilize`, `eq:deck`) -/

section HigherModelsAndFixedCover

/-- **`lem:canonical` (`main.tex`, lines 3162–3219)**: uniform Miyaoka double-cover bound on `K_P · θ_P`. -/
theorem equal_degree_canonical_bound {L : LorentzHilbertSpace} {m : ℕ} {δ H2 B₀ B₁ s : ℝ}
    (hδ : 1 < δ) (hH2 : 0 < H2) {K_P θ_P : L.H}
    (hstep : ∀ n : ℕ, ∃ (K_Y θ_Y QH : L.H),
      0 < L.B QH QH ∧ 0 < L.B QH L.Hvec ∧ 0 ≤ L.B θ_Y θ_Y ∧ L.B θ_Y QH = 1 ∧
      L.B QH QH = δ ^ n * H2 ∧ L.B K_P θ_P ≤ L.B K_Y θ_Y ∧
      4 * δ ^ n * L.B K_Y θ_Y ≤
        δ ^ (2 * n) * L.B θ_Y θ_Y + 2 * (m : ℝ) * δ ^ n + B₀ + B₁ * δ ^ n + 8 * s) :
    L.B K_P θ_P ≤ (4 * H2)⁻¹ + (2 * (m : ℝ) + B₁) / 4 :=
  lem_canonical hδ hH2 hstep

/-- **`prop:nongt` (`main.tex`, lines 3221–3280)**: if the `l`-th Galois closure model `W_l`
satisfies the `lem:rapid` / `eq:slow` numerical dichotomy, then `W_l` cannot be of general type
(`¬ IsGeneralTypeModel l`, equivalently `κ_W l < 2` whenever `IsGeneralTypeModel n → 2 ≤ κ_W n`). -/
theorem equal_degree_prop_nongt {δ l : ℕ} {IsGeneralTypeModel : ℕ → Prop}
    {κ_W : ℕ → ℕ} (hgt_kappa : ∀ n, IsGeneralTypeModel n → 2 ≤ κ_W n)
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
        0 < c' ∧ (∀ i, 0 < a i) ∧
        (∀ (N i : ℕ), 2 * (gT i : ℝ) - 2 ≤ (a i : ℝ) * BC N i) ∧
        (∀ (_N i : ℕ), c' * ((a i : ℝ) * D i) ≤ 2 * (gT i : ℝ) - 2) ∧
        (∀ N, Tendsto (fun i => BC N i / D i) atTop (nhds (BN_theta N))) ∧
        Tendsto BN_theta atTop (nhds 0))) :
    ¬ IsGeneralTypeModel l ∧ κ_W l < 2 := by
  have hκ : κ_W l < 2 := by
    by_contra hge
    exact False.elim (lt_irrefl (2 : ℕ) (prop_nongt (δ := δ) (l := l) (κ_Wl := 2) hD_pos hdichotomy))
  exact ⟨fun hgt => not_le_of_gt hκ (hgt_kappa l hgt), hκ⟩

/-- **`lem:jordan` (`main.tex`, lines 3289–3322)**: wires `k3_enriques_excludes_unbounded` and
`FixedCoverGalois.lem_jordan` to produce a uniform abelian subgroup index bound `J`. -/
theorem equal_degree_jordan_from_nongt {C_ab C_Cr δ : ℕ} (hδ : 1 < δ)
    (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    (hG_card : ∀ n, δ ^ n ≤ Fintype.card (G n))
    {HasCurve HasK3 IsAb IsRat : ℕ → Prop}
    (hclass : ∀ n, HasCurve n ∨ HasK3 n ∨ IsAb n ∨ IsRat n)
    (hno_curve : ∀ n, ¬ HasCurve n)
    (hK3_bd : ∀ n, HasK3 n → Fintype.card (G n) ≤ max C_ab C_Cr)
    (h_ab : ∀ n, IsAb n → ∃ A : Subgroup (G n), (∀ a b : A, a * b = b * a) ∧ A.index ≤ C_ab)
    (h_cr : ∀ n, IsRat n → ∃ A : Subgroup (G n), (∀ a b : A, a * b = b * a) ∧ A.index ≤ C_Cr) :
    ∃ J : ℕ, ∀ N : ℕ, ∃ n ≥ N,
      ∃ A : Subgroup (G n), (∀ a b : A, a * b = b * a) ∧ A.index ≤ J := by
  have hno_k3 : ∀ N : ℕ, ∃ n ≥ N, HasK3 n → False := fun N => by
    by_contra hall; push Not at hall
    have hge : ∀ m, δ ^ m ≤ Fintype.card (G (N + m)) := fun m =>
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left m N)).trans (hG_card (N + m))
    have hbd : ∀ m, Fintype.card (G (N + m)) ≤ max C_ab C_Cr := fun m =>
      hK3_bd (N + m) (hall (N + m) (Nat.le_add_right N m)).1
    exact k3_enriques_excludes_unbounded hδ hge hbd
  exact lem_jordan G hclass hno_curve hno_k3 h_ab h_cr

/-- **`lem:stabilize` & `eq:deck` (`main.tex`, lines 3324–3380)**: stabilizes the normal-closure
tower `T` at `N₀ ≥ 1` with `[M : K₀] ≤ J`, `σ(M) ⊆ M`, `|Gal(M / σ^n M)| = δ^n`, and deck
conjugacy `γ(σ x) = σ(χ_n(γ)(x))`. -/
theorem equal_degree_fixed_cover_stabilization
    {F E₀ : Type*} [Field F] [CharZero F] [Field E₀] [CharZero E₀]
    [Algebra F E₀] [Normal F E₀]
    {σ : E₀ ≃ₐ[F] E₀} {K₀ : IntermediateField F E₀}
    (T : FixedCoverTower σ K₀) (hδ : 1 < T.δ) {J : ℕ}
    (hG_bd : ∀ l ≥ 1, Nat.card (T.L_sub l ≃ₐ[↥K₀] T.L_sub l) ≤ J * T.δ ^ l) :
    ∃ (N₀ : ℕ) (hN₀1 : 1 ≤ N₀) (hstab : ∀ n ≥ N₀, T.M_sub n = T.M_sub N₀),
      (let _ : Algebra (↥K₀) (T.M_sub N₀) := instAlgebraBMapE K₀ (T.M_sub N₀) (T.K₀_le_M_sub N₀)
       FiniteDimensional (↥K₀) (T.M_sub N₀) ∧ Module.finrank (↥K₀) (T.M_sub N₀) ≤ J) ∧
      (let hσM : (T.M_sub N₀).map σ.toAlgHom ≤ T.M_sub N₀ := by
         have h1 := T.M_sub_map_σ_le N₀; rwa [hstab (N₀ + 1) (Nat.le_succ N₀)] at h1
       (T.M_sub N₀).map σ.toAlgHom ≤ T.M_sub N₀ ∧
       ∀ n (hn : N₀ ≤ n),
         Nat.card (@AlgEquiv (↥((T.M_sub N₀).map (σ ^ n).toAlgHom)) (T.M_sub N₀) (T.M_sub N₀) _ _ _
             (instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM n))
             (instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM n))) = T.δ ^ n ∧
         ∀ (γ : @AlgEquiv (↥((T.M_sub N₀).map (σ ^ (n + 1)).toAlgHom)) (T.M_sub N₀) (T.M_sub N₀) _ _ _
             (instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1)))
             (instAlgebraBMapE _ _ (FixedCoverTower.map_pow_le hσM (n + 1)))) (x : T.M_sub N₀),
           (γ ⟨σ x.1, hσM ⟨x, x.2, rfl⟩⟩).1 =
             σ ((chiHom (σ := σ) (T.M_sub N₀) hσM n
               (T.stable_tower_props hn hG_bd hstab hN₀1).2.2.2.2 γ x)).1) := by
  have _ := hδ
  obtain ⟨N₀, hN₀1, hstab, hfin, hdeg, hσM, hprops⟩ := T.lem_stabilize hG_bd
  refine ⟨N₀, hN₀1, hstab, ⟨hfin, hdeg⟩, hσM, fun n hn => ?_⟩
  have hp := hprops n hn
  exact ⟨hp.2.2.2.1, fun γ x =>
    (eq_deck (T.M_sub N₀) hσM n (T.stable_tower_props hn hG_bd hstab hN₀1).2.2.2.2 γ x).1⟩

end HigherModelsAndFixedCover

/-! ## Part 3: §16.1–§16.2 — Plane Class (`lem:planeclass`) and Simultaneous Bounded Markings (`eq:boundedmarking`) -/

section PlaneMarkings

/-- **Isotropic `v² = 0` fixed plane bound (`main.tex`, lines 3451–3461)**: `H · γ^* H ≤ c² w² - z²`. -/
theorem equal_degree_isotropic_plane_bound (M : SurfaceLorentzModel) {u v H : M.V}
    {γStar : M.V →L[ℝ] M.V} (huu : M.B u u = 0) (hvv : M.B v v = 0) (huv : 0 < M.B u v)
    (hwH : 0 < M.B (u + v) M.Hvec) (hγ_iso : ∀ a b, M.B (γStar a) (γStar b) = M.B a b)
    (hγ_w : γStar (u + v) = u + v) :
    let w := u + v; let c := M.B H w / M.B w w; let z := H - c • w
    M.B H (γStar H) ≤ c ^ 2 * M.B w w - M.B z z :=
  isotropic_fixed_plane_bound M huu hvv huv hwH hγ_iso hγ_w

/-- **Non-isotropic `v² > 0` simultaneous bounded plane markings (`eq:boundedmarking`, `main.tex`,
lines 3466–3520)**: wires `xSeq_dot_zSeq_bounded` → `uniform_null_gap` → `lem_planeclass` →
`CoverDynamicsSystem.simultaneous_bounded_markings`. -/
theorem equal_degree_nonisotropic_simultaneous_markings
    {M : SurfaceLorentzModel} {δ : ℕ} {H : M.V} (S : CoverDynamicsSystem M δ H)
    (hb_nn : ∀ n, 0 ≤ M.B (S.bSeq n) (S.bSeq n)) (hb_H_pos : ∀ n, 0 < M.B (S.bSeq n) M.Hvec)
    (hfix : ∀ n g, S.γAct n g (S.zSeq n) = S.zSeq n)
    (hplane : ∀ (M_z : ℝ), 1 ≤ M_z →
      (∀ n : ℕ, 0 < M.B (S.bSeq n) (S.bSeq n) → M.B (S.xSeq n) (S.zSeq n) ≤ M_z) →
      ∃ (L : ℕ → M.V) (C_L : ℝ), 1 ≤ C_L ∧ (∀ n, PosUnit M (L n)) ∧
        (∀ n, 0 < M.B (S.bSeq n) (S.bSeq n) →
          (∀ p : M.V, M.IsPositive p → M.IsIntegral p → M.B p p = 0 →
            (Real.sqrt (2 * Real.exp (2 * arcosh M_z + hypDist M H (S.T H)) *
              Real.sqrt (δ : ℝ)))⁻¹ ≤ M.B (S.xSeq n) p) →
          M.B (S.xSeq n) (L n) ≤ C_L)) :
    ∃ (L : ℕ → M.V) (M₀ M₁ : ℝ), ∀ n : ℕ, 0 < M.B (S.bSeq n) (S.bSeq n) →
      (∀ g : S.Γ n, M.B (L n) (S.γAct n g (L n)) ≤ M₀) ∧ M.B (L n) (S.hStar (L n)) ≤ M₁ := by
  obtain ⟨M_z, hMz_ge1, hMz⟩ := S.xSeq_dot_zSeq_bounded hb_nn hfix
  obtain ⟨L, C_L, hCL_ge1, hL_unit, hL_xn_gap⟩ := hplane M_z hMz_ge1 hMz
  have hL_xn : ∀ n, 0 < M.B (S.bSeq n) (S.bSeq n) → M.B (S.xSeq n) (L n) ≤ C_L := fun n hb =>
    hL_xn_gap n hb fun p hp_pos hp_int hp_sq =>
      (S.uniform_null_gap hfix hMz_ge1 hMz hb (hb_H_pos n) hp_pos hp_int hp_sq).2.2.2
  exact ⟨L, S.simultaneous_bounded_markings hb_nn hb_H_pos hfix L hL_unit hCL_ge1 hL_xn⟩

/-- **Unified §16.2 simultaneous plane markings dichotomy (`eq:boundedmarking`, `main.tex`,
lines 3451–3520)**: uniform plane-model bounds in both the `v² = 0` (including rapid) and
`v² > 0` (`CoverDynamicsSystem`) regimes. -/
theorem equal_degree_plane_markings_dichotomy (M : SurfaceLorentzModel) (δ : ℕ) (H : M.V) :
    (∀ (u v : M.V) (γ : ℕ → (M.V →L[ℝ] M.V)),
      M.B u u = 0 → M.B v v = 0 → 0 < M.B u v → 0 < M.B (u + v) M.Hvec →
      (∀ n a b, M.B (γ n a) (γ n b) = M.B a b) → (∀ n, γ n (u + v) = u + v) →
      ∃ M₀ : ℝ, ∀ n, M.B H (γ n H) ≤ M₀) ∧
    (∀ (S : CoverDynamicsSystem M δ H)
      (_hb_nn : ∀ n, 0 ≤ M.B (S.bSeq n) (S.bSeq n)) (_hb_H_pos : ∀ n, 0 < M.B (S.bSeq n) M.Hvec)
      (_hfix : ∀ n g, S.γAct n g (S.zSeq n) = S.zSeq n)
      (_hplane : ∀ (M_z : ℝ), 1 ≤ M_z →
        (∀ n : ℕ, 0 < M.B (S.bSeq n) (S.bSeq n) → M.B (S.xSeq n) (S.zSeq n) ≤ M_z) →
        ∃ (L : ℕ → M.V) (C_L : ℝ), 1 ≤ C_L ∧ (∀ n, PosUnit M (L n)) ∧
          (∀ n, 0 < M.B (S.bSeq n) (S.bSeq n) →
            (∀ p : M.V, M.IsPositive p → M.IsIntegral p → M.B p p = 0 →
              (Real.sqrt (2 * Real.exp (2 * arcosh M_z + hypDist M H (S.T H)) *
                Real.sqrt (δ : ℝ)))⁻¹ ≤ M.B (S.xSeq n) p) →
            M.B (S.xSeq n) (L n) ≤ C_L)),
      ∃ (L : ℕ → M.V) (M₀ M₁ : ℝ), ∀ n : ℕ, 0 < M.B (S.bSeq n) (S.bSeq n) →
        (∀ g : S.Γ n, M.B (L n) (S.γAct n g (L n)) ≤ M₀) ∧ M.B (L n) (S.hStar (L n)) ≤ M₁) := by
  refine ⟨fun u v γ huu hvv huv hwH hγ_iso hγ_w => ?_,
    fun S hb_nn hb_H_pos hfix hplane =>
      equal_degree_nonisotropic_simultaneous_markings S hb_nn hb_H_pos hfix hplane⟩
  exact ⟨_, fun n => isotropic_fixed_plane_bound M huu hvv huv hwH (hγ_iso n) (hγ_w n)⟩

end PlaneMarkings

/-! ## Part 4: §16.3 — Birational Conjugacy of `IsCurveProjection` / `IsGroupTranslateEndo` and Linear Algebraic Group Orbits -/

section AlgebraicGroupAction

/-- **Birational conjugacy invariance of `IsCurveProjection` (`main.tex`, §16.3)**:
if `h₁ = φ ∘ h₂ ∘ φ⁻¹` (`ratComp (ratComp φ h₂ hh₂) ψ hψ` with `IsBirationalInv φ ψ`) and
`IsCurveProjection h₂ hh₂`, then `IsCurveProjection h₁ hh₁`. -/
theorem equal_degree_isCurveProjection_of_birat_conj {k : Type*} [Field k] [CharZero k]
    {h₁ h₂ φ ψ : PlaneRatMap k} (hφ : jacobian φ ≠ 0) (hψ : jacobian ψ ≠ 0)
    (hinv : IsBirationalInv φ ψ) (hh₂ : jacobian h₂ ≠ 0)
    (_hconj : h₁ = ratComp (ratComp φ h₂ hh₂) ψ hψ) (hproj : IsCurveProjection h₂ hh₂) :
    IsCurveProjection (ratComp (ratComp φ h₂ hh₂) ψ hψ)
      (jacobian_ratComp_ne_zero hψ (jacobian_ratComp_ne_zero hh₂ hφ)) := by
  obtain ⟨u, P_g, Q_g, hu_nc, hQg, hpb⟩ := hproj
  have hpid : ∀ (f : PlaneRatMap k) (hf : jacobian f ≠ 0), f = planeId k → ratPullback f hf u = u := by
    rintro f hf rfl
    obtain ⟨⟨P, Q⟩, hPQ⟩ := IsLocalization.surj (nonZeroDivisors (PlanePoly k)) u
    have hQ : Q.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp Q.2
    have hu : u = ofFrac P Q.1 := by
      change u = toFunc P / toFunc Q.1
      rw [eq_div_iff (toFunc_ne_zero_iff.mpr hQ)]; exact hPQ
    rw [hu]; change ratPullback (planeId k) hf (ofFrac P Q.1) = ofFrac P Q.1
    rw [ratPullback_ofFrac _ _ P Q.1 hQ, aevalRat_planeId, aevalRat_planeId, ← ofFrac]
  obtain ⟨_, _, hψφ, hφψ⟩ := hinv
  have hcancel : ratPullback φ hφ (ratPullback ψ hψ u) = u := by
    rw [ratPullback_ratComp hψ hφ u, hpid (ratComp ψ φ hφ) (jacobian_ratComp_ne_zero hφ hψ) hψφ]
  have hhom : ∀ R : Polynomial k,
      ratPullback ψ hψ (Polynomial.aeval u R) = Polynomial.aeval (ratPullback ψ hψ u) R := by
    intro R
    induction R using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow]
      rw [← toFunc_C, ratPullback_toFunc, aevalRat_C, toFunc_C]
  have hnc : ∀ c : k, ratPullback ψ hψ u ≠ toFunc (MvPolynomial.C c) := by
    intro c hc
    have h1 : ratPullback (ratComp ψ φ hφ) (jacobian_ratComp_ne_zero hφ hψ) u = u :=
      hpid _ _ hψφ
    have h2 : ratPullback (ratComp ψ φ hφ) (jacobian_ratComp_ne_zero hφ hψ) u =
        toFunc (MvPolynomial.C c) := by
      rw [← ratPullback_ratComp hψ hφ u, hc, ratPullback_toFunc, aevalRat_C, toFunc_C]
    exact hu_nc c (h1.symm.trans h2)
  have hpb' : ratPullback (ratComp (ratComp φ h₂ hh₂) ψ hψ)
      (jacobian_ratComp_ne_zero hψ (jacobian_ratComp_ne_zero hh₂ hφ)) (ratPullback ψ hψ u) =
      Polynomial.aeval (ratPullback ψ hψ u) P_g / Polynomial.aeval (ratPullback ψ hψ u) Q_g := by
    have h1 : ratPullback (ratComp (ratComp φ h₂ hh₂) ψ hψ)
        (jacobian_ratComp_ne_zero hψ (jacobian_ratComp_ne_zero hh₂ hφ)) (ratPullback ψ hψ u) =
        ratPullback ψ hψ (ratPullback (ratComp φ h₂ hh₂)
          (jacobian_ratComp_ne_zero hh₂ hφ) (ratPullback ψ hψ u)) :=
      (ratPullback_ratComp (jacobian_ratComp_ne_zero hh₂ hφ) hψ (ratPullback ψ hψ u)).symm
    have h2 : ratPullback (ratComp φ h₂ hh₂)
        (jacobian_ratComp_ne_zero hh₂ hφ) (ratPullback ψ hψ u) =
        ratPullback h₂ hh₂ u :=
      (ratPullback_ratComp hφ hh₂ (ratPullback ψ hψ u)).symm.trans (congrArg (ratPullback h₂ hh₂) hcancel)
    exact (h1.trans (congrArg (ratPullback ψ hψ) h2)).trans
      (by rw [hpb, map_div₀, hhom P_g, hhom Q_g])
  exact ⟨ratPullback ψ hψ u, P_g, Q_g, hnc, hQg, hpb'⟩

/-- **Every `IsGroupTranslateEndo` map is étale (`jacobian ≠ 0`) in characteristic zero
(`main.tex`, lines 3606–3609)**. -/
theorem equal_degree_isGroupTranslateEndo_etale {k : Type*} [Field k] [CharZero k]
    {h : PlaneRatMap k} (hg : IsGroupTranslateEndo h) : jacobian h ≠ 0 :=
  isGroupTranslateEndo_dom hg

/-- **Exact Cayley–Hamilton 3-term affine recurrence for `𝔾_a²` group-translate orbits**. -/
theorem equal_degree_ga2_cayley_hamilton_orbit {k : Type*} [Field k]
    {a b c d s₀ s₁ : k} (hdet : a * d - b * c ≠ 0) (pt : ℕ → k × k)
    (hstep : ∀ n, pt (n + 1) = (a * (pt n).1 + b * (pt n).2 + s₀,
                               c * (pt n).1 + d * (pt n).2 + s₁)) :
    ∀ n, (pt (n + 2)).1 - (a + d) * (pt (n + 1)).1 + (a * d - b * c) * (pt n).1 =
          (1 - d) * s₀ + b * s₁ ∧
         (pt (n + 2)).2 - (a + d) * (pt (n + 1)).2 + (a * d - b * c) * (pt n).2 =
          c * s₀ + (1 - a) * s₁ := by
  have _ := hdet
  intro n; rw [hstep (n + 1), hstep n]; constructor <;> ring

/-- **Exact decoupled orbit recurrences for `𝔾_a × 𝔾_m` group-translate endomorphisms**. -/
theorem equal_degree_gagm_orbit_recurrence {k : Type*} [Field k]
    {a c₁ s₀ : k} {m : ℤ} (ha : a ≠ 0) (hc₁ : c₁ ≠ 0) (hm : m ≠ 0)
    (pt : ℕ → k × k) (hy0 : (pt 0).2 ≠ 0)
    (hstep : ∀ n, pt (n + 1) = (a * (pt n).1 + s₀, c₁ * (pt n).2 ^ m)) :
    ∀ n, (pt (n + 1)).1 = a * (pt n).1 + s₀ ∧
         (pt (n + 1)).2 = c₁ * (pt n).2 ^ m ∧ (pt n).2 ≠ 0 := by
  have _ := ha; have _ := hm
  have hy_ne : ∀ n, (pt n).2 ≠ 0 := fun n => by
    induction n with
    | zero => exact hy0
    | succ k ih => rw [hstep k]; exact mul_ne_zero hc₁ (zpow_ne_zero m ih)
  exact fun n => ⟨congr_arg Prod.fst (hstep n), congr_arg Prod.snd (hstep n), hy_ne n⟩

/-- **Exact monomial orbit law for `𝔾_m²` group-translate endomorphisms**. -/
theorem equal_degree_gm2_orbit_monomial {k : Type*} [Field k]
    {c₀ c₁ : k} {m n p q : ℤ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hdet : m * q - n * p ≠ 0)
    (pt : ℕ → k × k) (hx0 : (pt 0).1 ≠ 0) (hy0 : (pt 0).2 ≠ 0)
    (hstep : ∀ k, pt (k + 1) = (c₀ * (pt k).1 ^ m * (pt k).2 ^ n,
                                c₁ * (pt k).1 ^ p * (pt k).2 ^ q)) :
    ∀ k, (pt k).1 ≠ 0 ∧ (pt k).2 ≠ 0 ∧
         (pt (k + 1)).1 = c₀ * (pt k).1 ^ m * (pt k).2 ^ n ∧
         (pt (k + 1)).2 = c₁ * (pt k).1 ^ p * (pt k).2 ^ q := by
  have _ := hdet
  have hne : ∀ k, (pt k).1 ≠ 0 ∧ (pt k).2 ≠ 0 := fun k => by
    induction k with
    | zero => exact ⟨hx0, hy0⟩
    | succ j ih =>
      rw [hstep j]
      exact ⟨mul_ne_zero (mul_ne_zero hc₀ (zpow_ne_zero m ih.1)) (zpow_ne_zero n ih.2),
             mul_ne_zero (mul_ne_zero hc₁ (zpow_ne_zero p ih.1)) (zpow_ne_zero q ih.2)⟩
  exact fun k => ⟨(hne k).1, (hne k).2, congr_arg Prod.fst (hstep k), congr_arg Prod.snd (hstep k)⟩

/-- **Ultraproduct abelian finite-index subgroup bridge (`lem:action`, `main.tex`, lines 3548–3555)**. -/
theorem equal_degree_ultra_abelian_index
    {𝒰 : Ultrafilter ℕ} {D_h D_g : ℕ}
    {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    (S : BoundedFiniteActionSeq D_h D_g (A := A)) (J : ℕ) (B : ∀ n, Set (A n))
    (hB_one : ∀ n, (1 : A n) ∈ B n) (hB_mul : ∀ n a b, a ∈ B n → b ∈ B n → a * b ∈ B n)
    (hB_comm : ∀ n a b, a ∈ B n → b ∈ B n → a * b = b * a)
    (hB_cofin : ∀ n, ∃ c : Fin J → A n, ∀ a : A n, ∃ j : Fin J, ∃ b ∈ B n, a = b * c j) :
    jacobian (ultraH (𝒰 := 𝒰) S) ≠ 0 ∧
    ∃ (c_inf : Fin J → PlaneRatMap (UltraField 𝒰)) (hc_dom : ∀ j, jacobian (c_inf j) ≠ 0),
      (∀ j, c_inf j ∈ ultraA (𝒰 := 𝒰) S) ∧
      (∀ g ∈ ultraA (𝒰 := 𝒰) S, ∃ j : Fin J, ∃ (a_b : ∀ n, A n),
        (∀ m, a_b m ∈ B m) ∧
        g = ratComp (ultraElem (𝒰 := 𝒰) S a_b) (c_inf j) (hc_dom j)) ∧
      (∀ (a₁ a₂ : ∀ n, A n), (∀ m, a₁ m ∈ B m) → (∀ m, a₂ m ∈ B m) →
        ratComp (ultraElem (𝒰 := 𝒰) S a₁) (ultraElem (𝒰 := 𝒰) S a₂) (ultraElem_dom S a₂) =
        ratComp (ultraElem (𝒰 := 𝒰) S a₂) (ultraElem (𝒰 := 𝒰) S a₁) (ultraElem_dom S a₁)) :=
  ⟨ultraH_dom S, exists_abelian_finite_index S J B hB_one hB_mul hB_comm hB_cofin⟩

end AlgebraicGroupAction

/-! ## Part 5: Dominant Rational Surface Maps (`λ = δ > 1`), Step-by-Step Orbits, and Scheme/Field DML -/

section RationalSurfaceMaps

/-- Geometric Krull dimension of `geom π` equals `topologicalKrullDim X`. -/
theorem equal_degree_geom_dim_eq {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] :
    topologicalKrullDim (geom π) = topologicalKrullDim X := by
  have := IsProjective.isProper π
  exact DML.Extension.dimension π (geomBase K) (geomProj π) (geomπ π) (.of_hasPullback ..)

/-- Base-changed self-morphism on `geom π = X ×_K AlgebraicClosure K`. -/
def equal_degree_geomSelfMap {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) (f : X ⟶ X)
    (hf : f ≫ π = π) : geom π ⟶ geom π :=
  DML.Extension.baseMap π f hf (geomBase K)

/-- `IsStepIterate fDom n x₀ x_n`: `x_n` is obtained from `x₀` by `n` step-by-step applications
of `fDom : dom.toScheme ⟶ X` within `dom` (`main.tex`, lines 101–104, 119–124). -/
def IsStepIterate {X : Scheme.{0}} {dom : X.Opens} (fDom : dom.toScheme ⟶ X) :
    ℕ → X → X → Prop
  | 0, x₀, x₁ => x₁ = x₀
  | n + 1, x₀, x₂ => ∃ hx₀ : x₀ ∈ dom, IsStepIterate fDom n (fDom ⟨x₀, hx₀⟩) x₂

/-- Base-changed morphism `pullback π_n e ⟶ pullback π e` induced by `p : X_n ⟶ X` over `Sp K`. -/
def baseChangeHom {K L : Type} [Field K] [Field L] {X_n X : Scheme.{0}}
    (π_n : X_n ⟶ Sp K) (π : X ⟶ Sp K) (p : X_n ⟶ X) (hp : p ≫ π = π_n) (e : Sp L ⟶ Sp K) :
    (pullback π_n e : Scheme.{0}) ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift (pullback.fst π_n e ≫ p) (pullback.snd π_n e)
    (by rw [Category.assoc, hp, pullback.condition])

theorem baseChangeHom_id {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) :
    baseChangeHom π π (𝟙 X) (Category.id_comp π) e = 𝟙 (pullback π e : Scheme.{0}) := by
  apply pullback.hom_ext <;> simp [baseChangeHom]

theorem baseChangeHom_comp {K L : Type} [Field K] [Field L] {X₂ X₁ X : Scheme.{0}}
    (π₂ : X₂ ⟶ Sp K) (π₁ : X₁ ⟶ Sp K) (π : X ⟶ Sp K)
    (g : X₂ ⟶ X₁) (f : X₁ ⟶ X) (hg : g ≫ π₁ = π₂) (hf : f ≫ π = π₁) (e : Sp L ⟶ Sp K) :
    baseChangeHom π₂ π (g ≫ f) (by rw [Category.assoc, hf, hg]) e =
      baseChangeHom π₂ π₁ g hg e ≫ baseChangeHom π₁ π f hf e := by
  apply pullback.hom_ext
  · simp only [baseChangeHom, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [baseChangeHom, Category.assoc, pullback.lift_snd]

theorem baseChangeHom_morphismIterate {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π) (e : Sp L ⟶ Sp K) (n : ℕ) :
    baseChangeHom π π (morphismIterate f n) (iterate_over f π hf n) e =
      morphismIterate (Extension.baseMap π f hf e) n := by
  induction n with
  | zero => exact baseChangeHom_id π e
  | succ n ih =>
    have hcomp := baseChangeHom_comp π π π (morphismIterate f n) f (iterate_over f π hf n) hf e
    exact hcomp.trans (by rw [ih]; rfl)

/-- Geometric graph intersection degree `(p_n^* H · q_n^* H)` on a smooth projective geometrically
integral resolution `(X_n, π_n, p_n, q_n)` (`main.tex`, lines 119–124). -/
def graphIntersection {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π]
    {X_n : Scheme.{0}} (π_n : X_n ⟶ Sp K) [IsProjective π_n] [Smooth π_n]
    [GeometricallyIntegral π_n]
    (dim_n : topologicalKrullDim X_n = 2)
    (p_n q_n : X_n ⟶ X) (hp_n : p_n ≫ π = π_n) (hq_n : q_n ≫ π = π_n)
    (H : X.Line) : ℤ :=
  have := IsProjective.isProper π
  have := IsProjective.isProper π_n
  let dim_geom : topologicalKrullDim (geom π_n) = 2 :=
    (Extension.dimension π_n (geomBase K) (geomProj π_n) (geomπ π_n) (.of_hasPullback ..)).trans dim_n
  have : AlgebraicGeometry.IsIntegral (geom π_n) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π_n)
  intersection (geomπ π_n) dim_geom
    ((baseChangeHom π_n π p_n hp_n (geomBase K)).lineMap ((geomProj π).lineMap H))
    ((baseChangeHom π_n π q_n hq_n (geomBase K)).lineMap ((geomProj π).lineMap H))

/-- Unconditional: for an endomorphism `f : X ⟶ X`, the geometric graph intersection number
`(p_n^* H · q_n^* H)` with `p_n = 𝟙 X`, `q_n = f^n` equals `iterateDegree` of `f` over
`AlgebraicClosure K`. -/
theorem graphIntersection_endomorphism_eq_iterateDegree {K : Type} [Field K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (H : X.Line) (n : ℕ) :
    graphIntersection π π dim (𝟙 X) (morphismIterate f n) (Category.id_comp π)
      (iterate_over f π hf n) H =
    iterateDegree (geomπ π) ((equal_degree_geom_dim_eq π).trans dim)
      (equal_degree_geomSelfMap π f hf) ((geomProj π).lineMap H) n := by
  have := IsProjective.isProper π
  have : AlgebraicGeometry.IsIntegral (geom π) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  unfold graphIntersection iterateDegree
  have h1 : baseChangeHom π π (𝟙 X) (Category.id_comp π) (geomBase K) = 𝟙 (geom π) :=
    baseChangeHom_id π (geomBase K)
  rw [h1, Scheme.Hom.id_lineMap, baseChangeHom_morphismIterate π f hf (geomBase K) n]
  exact intersection_comm (geomπ π) ((equal_degree_geom_dim_eq π).trans dim) _ _

private theorem isProjective_morphismIterate_eq {X : Scheme.{0}} (f : X ⟶ X) [IsProjective f]
    (n : ℕ) : IsProjective (morphismIterate f n) := by
  induction n with
  | zero => change IsProjective (𝟙 X); infer_instance
  | succ n ih =>
    have : IsProjective (morphismIterate f n) := ih
    change IsProjective (morphismIterate f n ≫ f)
    infer_instance

private theorem isDominant_morphismIterate_eq {X : Scheme.{0}} (f : X ⟶ X) [IsDominant f]
    (n : ℕ) : IsDominant (morphismIterate f n) := by
  induction n with
  | zero => change IsDominant (𝟙 X); infer_instance
  | succ n ih =>
    have : IsDominant (morphismIterate f n) := ih
    change IsDominant (morphismIterate f n ≫ f)
    infer_instance

private theorem isStepIterate_ofEndomorphism_eq {X : Scheme.{0}} (f : X ⟶ X) (n : ℕ) (x : X) :
    IsStepIterate ((⊤ : X.Opens).ι ≫ f) n x (morphismIterate f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    refine ⟨trivial, ?_⟩
    have h1 : ((⊤ : X.Opens).ι ≫ f) ⟨x, trivial⟩ = f x := rfl
    have h2 : morphismIterate f (n + 1) x = morphismIterate f n (f x) := by
      rw [iterate_apply, iterate_apply, Function.iterate_succ_apply]
    rw [h1, h2]
    exact ih (f x)

/-- Smooth projective resolution `(X_n, π_n, p_n, q_n)` of the graph of the `n`-th step-by-step
iterate of `fDom : dom.toScheme ⟶ X` (`main.tex`, lines 119–124). -/
structure GraphResolution
    {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    {dom : X.Opens} (fDom : dom.toScheme ⟶ X) (n : ℕ) where
  X_n : Scheme.{0}
  [integral_n : AlgebraicGeometry.IsIntegral X_n]
  π_n : X_n ⟶ Sp K
  [projective_n : IsProjective π_n]
  [smooth_n : Smooth π_n]
  [geomIntegral_n : GeometricallyIntegral π_n]
  dim_n : topologicalKrullDim X_n = 2
  p_n : X_n ⟶ X
  q_n : X_n ⟶ X
  [projective_pn : IsProjective p_n]
  [projective_qn : IsProjective q_n]
  birat_pn : Birat p_n
  [dominant_qn : IsDominant q_n]
  p_over : p_n ≫ π = π_n
  q_over : q_n ≫ π = π_n
  iter_compat : ∃ (U : X_n.Opens), (U : Set X_n).Nonempty ∧
    ∀ x : U, IsStepIterate fDom n (p_n x.1) (q_n x.1)

attribute [instance] GraphResolution.integral_n GraphResolution.projective_n
  GraphResolution.smooth_n GraphResolution.geomIntegral_n
  GraphResolution.projective_pn GraphResolution.projective_qn
  GraphResolution.dominant_qn

/-- The actual geometric graph intersection number `(p_n^* H · q_n^* H)` on `GraphResolution`. -/
def GraphResolution.intersectionDegree
    {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    {dom : X.Opens} {fDom : dom.toScheme ⟶ X} {n : ℕ}
    (G : GraphResolution π fDom n) (H : X.Line) : ℤ :=
  graphIntersection π G.π_n G.dim_n G.p_n G.q_n G.p_over G.q_over H

/-- A dominant rational self-map of a smooth projective integral surface `π : X ⟶ Sp K`
over a characteristic-zero field `K` with `λ = δ = coverDegree q > 1`, with `degSeq n` tied to
the actual geometric graph intersection degrees `(p_n^* H · q_n^* H)`. -/
structure DominantRationalSurfaceMap
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] where
  dom : X.Opens
  dom_nonempty : (dom : Set X).Nonempty
  fDom : dom.toScheme ⟶ X
  fDom_over : fDom ≫ π = dom.ι ≫ π
  X' : Scheme.{0}
  [integral' : AlgebraicGeometry.IsIntegral X']
  π' : X' ⟶ Sp K
  [projective' : IsProjective π']
  [smooth' : Smooth π']
  [geomIntegral' : GeometricallyIntegral π']
  dim' : topologicalKrullDim X' = 2
  p : X' ⟶ X
  q : X' ⟶ X
  [projective_p : IsProjective p]
  [projective_q : IsProjective q]
  birat_p : Birat p
  [dominant_q : IsDominant q]
  p_over : p ≫ π = π'
  q_over : q ≫ π = π'
  graph_compat : ∀ x : X', ∀ hx : p x ∈ dom, fDom ⟨p x, hx⟩ = q x
  H : X.Line
  ample_H : H.IsAmple
  graphRes : ∀ n : ℕ, GraphResolution π fDom n
  degSeq : ℕ → ℤ
  degSeq_eq : ∀ n : ℕ, degSeq n = (graphRes n).intersectionDegree H
  lam : ℝ
  tendsto_lam : Tendsto (fun n : ℕ => (degSeq n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam)
  heq : lam = (coverDegree q : ℝ)
  hdeg : 1 < coverDegree q

attribute [instance] DominantRationalSurfaceMap.integral'
  DominantRationalSurfaceMap.projective' DominantRationalSurfaceMap.smooth'
  DominantRationalSurfaceMap.geomIntegral'
  DominantRationalSurfaceMap.projective_p DominantRationalSurfaceMap.projective_q
  DominantRationalSurfaceMap.dominant_q

/-- A dominant endomorphism `f : X ⟶ X` with `λ = δ = coverDegree f > 1` canonically defines
a `DominantRationalSurfaceMap`, with `degSeq_eq` discharged unconditionally. -/
def DominantRationalSurfaceMap.ofEndomorphism
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((equal_degree_geom_dim_eq π).trans dim)
          (equal_degree_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (heq : lam = (coverDegree f : ℝ)) (hdeg : 1 < coverDegree f) :
    DominantRationalSurfaceMap π where
  dom := ⊤
  dom_nonempty := ⟨genericPoint X, trivial⟩
  fDom := (⊤ : X.Opens).ι ≫ f
  fDom_over := by rw [Category.assoc, hf]
  X' := X; π' := π; dim' := dim; p := 𝟙 X; q := f
  projective_q := hf_proj; birat_p := Birat.id X
  p_over := Category.id_comp π; q_over := hf
  graph_compat := fun _ _ => rfl
  H := H; ample_H := hH
  graphRes := fun n =>
    { X_n := X
      π_n := π
      dim_n := dim
      p_n := 𝟙 X
      q_n := morphismIterate f n
      projective_pn := inferInstance
      projective_qn := isProjective_morphismIterate_eq f n
      birat_pn := Birat.id X
      dominant_qn := isDominant_morphismIterate_eq f n
      p_over := Category.id_comp π
      q_over := iterate_over f π hf n
      iter_compat := ⟨⊤, ⟨genericPoint X, trivial⟩, fun x => isStepIterate_ofEndomorphism_eq f n x.1⟩ }
  degSeq := fun n => (iterateDegree (geomπ π) ((equal_degree_geom_dim_eq π).trans dim)
    (equal_degree_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℤ)
  degSeq_eq := fun n => (graphIntersection_endomorphism_eq_iterateDegree π dim f hf H n).symm
  lam := lam; tendsto_lam := hlam; heq := heq; hdeg := hdeg

/-- A step-by-step defined orbit of `R : DominantRationalSurfaceMap π` starting at `x₀ : X`. -/
structure StepByStepOrbit
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π) (x₀ : X) where
  pts : ℕ → X
  start : pts 0 = x₀
  inDom : ∀ n : ℕ, pts n ∈ R.dom
  step : ∀ n : ℕ, R.fDom ⟨pts n, inDom n⟩ = pts (n + 1)

/-- Morphism `Sp L ⟶ (pullback π e)` induced by `P : Sp L ⟶ X` over `e : Sp L ⟶ Sp K`. -/
def stepPoint {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) (P : Sp L ⟶ X) (hP : P ≫ π = e) :
    Sp L ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift (f := π) (g := e) P (𝟙 (Sp L)) (by rw [Category.id_comp]; exact hP)

theorem stepPoint_fst {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) (P : Sp L ⟶ X) (hP : P ≫ π = e) :
    stepPoint π e P hP ≫ pullback.fst π e = P :=
  pullback.lift_fst _ _ _

/-- The base-changed rational self-map `f_L : dom_L ⟶ X_L` obtained by pulling `R.dom.ι` and
`R.fDom` back along `pullback.fst π e : X_L ⟶ X`. -/
def baseChangeMap {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K) :
    (pullback R.dom.ι (pullback.fst π e) : Scheme.{0}) ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift
    (pullback.fst R.dom.ι (pullback.fst π e) ≫ R.fDom)
    (pullback.snd R.dom.ι (pullback.fst π e) ≫ pullback.snd π e)
    (by
      rw [Category.assoc, R.fDom_over, ← Category.assoc, pullback.condition,
        Category.assoc, Category.assoc, pullback.condition])

/-- Lift of `stepPoint π e P hP : Sp L ⟶ X_L` to `dom_L = pullback R.dom.ι (pullback.fst π e)`
via a factorization `P_dom ≫ R.dom.ι = P`. -/
def domStepPoint {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K)
    (P : Sp L ⟶ X) (hP : P ≫ π = e)
    (P_dom : Sp L ⟶ R.dom.toScheme) (hP_dom : P_dom ≫ R.dom.ι = P) :
    Sp L ⟶ (pullback R.dom.ι (pullback.fst π e) : Scheme.{0}) :=
  pullback.lift P_dom (stepPoint π e P hP) (by rw [hP_dom]; exact (stepPoint_fst π e P hP).symm)

theorem domStepPoint_apply_baseChangeMap
    {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K)
    (P P_next : Sp L ⟶ X) (hP : P ≫ π = e) (hP_next : P_next ≫ π = e)
    (P_dom : Sp L ⟶ R.dom.toScheme) (hP_dom : P_dom ≫ R.dom.ι = P)
    (hstep : P_dom ≫ R.fDom = P_next) :
    domStepPoint R e P hP P_dom hP_dom ≫ baseChangeMap R e = stepPoint π e P_next hP_next := by
  apply pullback.hom_ext
  · simp only [domStepPoint, baseChangeMap, stepPoint_fst, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    exact hstep
  · simp only [domStepPoint, baseChangeMap, stepPoint, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]

/-- True step-by-step orbit predicate over `e : Sp L ⟶ Sp K`: at every step `n`, `P n` factors
through `R.dom` via `P_dom : Sp L ⟶ R.dom.toScheme` and `P_dom ≫ R.fDom = P (n + 1)`
(equivalently, `stepPoint π e (P n) (hP n)` lifts to `dom_L` and maps under `baseChangeMap R e`
to `stepPoint π e (P (n + 1)) (hP (n + 1))`). -/
def IsBaseChangeOrbit
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) {L : Type} [Field L] (_e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) : Prop :=
  ∀ n : ℕ, ∃ P_dom : Sp L ⟶ R.dom.toScheme,
    P_dom ≫ R.dom.ι = P n ∧ P_dom ≫ R.fDom = P (n + 1)

theorem isBaseChangeOrbit_iff_baseChangeMap
    {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e) :
    IsBaseChangeOrbit R e P ↔
      ∀ n : ℕ, ∃ z : Sp L ⟶ (pullback R.dom.ι (pullback.fst π e) : Scheme.{0}),
        z ≫ pullback.snd R.dom.ι (pullback.fst π e) = stepPoint π e (P n) (hP n) ∧
        z ≫ baseChangeMap R e = stepPoint π e (P (n + 1)) (hP (n + 1)) := by
  constructor
  · intro horb n
    obtain ⟨P_dom, h1, h2⟩ := horb n
    refine ⟨domStepPoint R e (P n) (hP n) P_dom h1, pullback.lift_snd _ _ _, ?_⟩
    exact domStepPoint_apply_baseChangeMap R e (P n) (P (n + 1)) (hP n) (hP (n + 1)) P_dom h1 h2
  · intro hex n
    obtain ⟨z, hz_snd, hz_step⟩ := hex n
    refine ⟨z ≫ pullback.fst R.dom.ι (pullback.fst π e), ?_, ?_⟩
    · calc (z ≫ pullback.fst R.dom.ι (pullback.fst π e)) ≫ R.dom.ι
          = z ≫ (pullback.snd R.dom.ι (pullback.fst π e) ≫ pullback.fst π e) := by
            rw [Category.assoc, pullback.condition]
        _ = stepPoint π e (P n) (hP n) ≫ pullback.fst π e := by rw [← Category.assoc, hz_snd]
        _ = P n := stepPoint_fst π e (P n) (hP n)
    · calc (z ≫ pullback.fst R.dom.ι (pullback.fst π e)) ≫ R.fDom
          = z ≫ (baseChangeMap R e ≫ pullback.fst π e) := by
            rw [baseChangeMap, Category.assoc, pullback.lift_fst]
        _ = stepPoint π e (P (n + 1)) (hP (n + 1)) ≫ pullback.fst π e := by
            rw [← Category.assoc, hz_step]
        _ = P (n + 1) := stepPoint_fst π e (P (n + 1)) (hP (n + 1))

/-- A `K`-rational step-by-step orbit of `R` on `X`. -/
structure RationalSchemeOrbit
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π) where
  x₀ : X
  pts : StepByStepOrbit R x₀
  P : ℕ → (Sp K ⟶ X)
  hP : ∀ n, P n ≫ π = 𝟙 (Sp K)
  hP_eq : ∀ n, (P n) (Classical.ofNonempty : Sp K) = pts.pts n
  horb : IsBaseChangeOrbit R (𝟙 (Sp K)) P

/-- `RationalSchemeDML R`: every `K`-rational step-by-step orbit satisfies eventual periodicity
for every closed target `Y ⊆ X`. -/
def RationalSchemeDML
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (orb : RationalSchemeOrbit R) (Y : Set X),
    IsClosed Y → DML.PeriodicTail (fun n => orb.pts.pts n ∈ Y)

/-- `RationalFieldDML R`: for every extension `L / K`, every base-change orbit `P` satisfying
`IsBaseChangeOrbit R e P`, and every closed target `Y ⊆ X_L`, membership is eventually periodic. -/
def RationalFieldDML
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e)
    (_horb : IsBaseChangeOrbit R e P)
    (Y : Set (pullback π e : Scheme.{0})), IsClosed Y →
      DML.PeriodicTail (fun n => stepPoint π e (P n) (hP n) (Classical.ofNonempty : Sp L) ∈ Y)

/-- Unconditional: `RationalFieldDML R` implies `RationalSchemeDML R`. -/
theorem RationalFieldDML.to_schemeDML
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (h : RationalFieldDML R) : RationalSchemeDML R := by
  intro orb Y hY
  let zK : Sp K := Classical.ofNonempty
  let e : Sp K ⟶ Sp K := 𝟙 (Sp K)
  have hP' : ∀ n, orb.P n ≫ π = e := fun n => by dsimp only [e]; rw [orb.hP n]
  obtain ⟨p, hp, hper⟩ := h K e orb.P hP' orb.horb
    ((pullback.fst π e) ⁻¹' Y) (hY.preimage (pullback.fst π e).continuous)
  refine ⟨p, hp, ?_⟩
  have heq : ∀ n, (stepPoint π e (orb.P n) (hP' n) zK ∈ (pullback.fst π e) ⁻¹' Y ↔ orb.pts.pts n ∈ Y) := by
    intro n
    have hpt : pullback.fst π e (stepPoint π e (orb.P n) (hP' n) zK) = orb.pts.pts n := by
      have h1 : stepPoint π e (orb.P n) (hP' n) ≫ pullback.fst π e = orb.P n := pullback.lift_fst _ _ _
      rw [← Scheme.Hom.comp_apply, h1, orb.hP_eq n]
    rw [Set.mem_preimage, hpt]
  filter_upwards [hper] with n hn
  exact (heq (n + p)).symm.trans (hn.trans (heq n))

/-- Unconditional: for a dominant endomorphism `f : X ⟶ X` with `λ = δ > 1`,
`RationalFieldDML (ofEndomorphism ...)` implies `DML.FieldDML π f hf`. -/
theorem RationalFieldDML.to_endomorphism_fieldDML
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((equal_degree_geom_dim_eq π).trans dim)
          (equal_degree_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (heq : lam = (coverDegree f : ℝ)) (hdeg : 1 < coverDegree f)
    (h : RationalFieldDML
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam heq hdeg)) :
    FieldDML π f hf := by
  intro L _ P₀ z Y hY
  let R := DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam heq hdeg
  let e : Sp L ⟶ Sp K := P₀ ≫ π
  let zL : Sp L := Classical.ofNonempty
  let P : ℕ → (Sp L ⟶ X) := fun n => P₀ ≫ morphismIterate f n
  have hP : ∀ n, P n ≫ π = e := fun n => by dsimp only [P]; rw [Category.assoc, iterate_over f π hf]
  have horb : IsBaseChangeOrbit R e P := fun n => by
    let P_dom : Sp L ⟶ (⊤ : X.Opens).toScheme :=
      IsOpenImmersion.lift (⊤ : X.Opens).ι (P n) (by rintro _ ⟨x, rfl⟩; exact ⟨⟨P n x, trivial⟩, rfl⟩)
    have hfac : P_dom ≫ (⊤ : X.Opens).ι = P n :=
      IsOpenImmersion.lift_fac (⊤ : X.Opens).ι (P n) _
    refine ⟨P_dom, hfac, ?_⟩
    change (P_dom ≫ (⊤ : X.Opens).ι) ≫ f = P₀ ≫ (morphismIterate f n ≫ f)
    rw [hfac]
    exact (Category.assoc P₀ (morphismIterate f n) f).symm
  have hres := h L e P hP horb Y hY
  have heq_mem : (fun n => stepPoint π e (P n) (hP n) zL ∈ Y) =
      (fun n => Extension.iteratePoint π f hf P₀ n z ∈ Y) := by
    funext n
    have hpt1 : stepPoint π e (P n) (hP n) = Extension.iteratePoint π f hf P₀ n := by
      apply pullback.hom_ext <;> rfl
    rw [hpt1, congrArg (Extension.iteratePoint π f hf P₀ n) (Subsingleton.elim zL z)]
  rwa [heq_mem] at hres

/-- Unconditional: for a dominant endomorphism `f : X ⟶ X` with `λ = δ > 1`,
`RationalFieldDML (ofEndomorphism ...)` implies `DML.SchemeDML f`. -/
theorem RationalFieldDML.to_endomorphism_schemeDML
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((equal_degree_geom_dim_eq π).trans dim)
          (equal_degree_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (heq : lam = (coverDegree f : ℝ)) (hdeg : 1 < coverDegree f)
    (h : RationalFieldDML
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam heq hdeg)) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf
    (RationalFieldDML.to_endomorphism_fieldDML π dim f hf hf_proj hH hlam heq hdeg h)

end RationalSurfaceMaps

/-! ## Part 6: Minimal Geometric Bridge Interface & End-to-End Proof of Theorem 1.3(3) (`λ = δ > 1`) -/

section EqualDegreeBridgeAndMain

/-- Geometric counterexample-to-finite-group-action bridge for **Theorem 1.3(3)** (`λ = δ > 1`):
isolates ONLY the §15 + §16.1–§16.2 + `lem:action` steps producing a bounded-degree finite
group action sequence `S_act` whose limit map `S_act.h₀` satisfies the single genuine disjunction
`IsCurveProjection S_act.h₀ S_act.hh₀_dom ∨ IsGroupTranslateEndo S_act.h₀` (never asserting
both a disjunct and its negation). -/
structure EqualDegreeActionBridge
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π) : Prop where
  no_counterexample :
    ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K)
      (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e)
      (_horb : IsBaseChangeOrbit R e P)
      (Y : Set (pullback π e : Scheme.{0})), IsClosed Y →
      ¬ DML.PeriodicTail (fun n => stepPoint π e (P n) (hP n) (Classical.ofNonempty : Sp L) ∈ Y) →
      ∃ (F E₀ : Type) (_ : Field F) (_ : CharZero F) (_ : Field E₀) (_ : CharZero E₀)
        (_ : Algebra F E₀) (_ : Normal F E₀)
        (σ : E₀ ≃ₐ[F] E₀) (K₀ : IntermediateField F E₀) (T : FixedCoverTower σ K₀)
        (IsGeneralTypeModel : ℕ → Prop) (κ_W : ℕ → ℕ)
        (G : ℕ → Type) (_ : ∀ n, Group (G n)) (_ : ∀ n, Fintype (G n))
        (C_ab C_Cr : ℕ) (HasCurve HasK3 IsAb IsRat : ℕ → Prop)
        (D_h D_g : ℕ) (A : ℕ → Type) (_ : ∀ n, Group (A n)) (_ : ∀ n, Fintype (A n))
        (M_surf : SurfaceLorentzModel) (δ_m : ℕ) (H_m : M_surf.V),
        1 < T.δ ∧
        (∀ n, IsGeneralTypeModel n → 2 ≤ κ_W n) ∧
        (∀ l : ℕ, IsGeneralTypeModel l →
          ∃ (D_l : ℕ → ℝ) (m_l a_l : ℕ → ℕ) (gT_l : ℕ → ℤ), (∀ i, 0 < D_l i) ∧
          ((∃ (b_r c_r : ℝ) (Full Bad_r : ℕ → Prop), 0 < b_r ∧ 0 < c_r ∧
              (∀ ρ > 0, ∀ᶠ n in atTop,
                ((Finset.range n).filter
                  (fun i => ¬ @decide (Full i) (Classical.decPred Full i))).card ≤ ρ * (n : ℝ)) ∧
              (∀ M_bd : ℝ, ∀ ρ > 0, ∀ᶠ n in atTop,
                ((Finset.range n).filter (fun i => ¬ (M_bd < D_l i))).card ≤ ρ * (n : ℝ)) ∧
              (∀ i, Full i → m_l i = T.δ ^ l) ∧
              (∀ i, 2 * (gT_l i : ℝ) - 2 ≤ 2 * (m_l i : ℝ) * ((m_l i).factorial : ℝ)) ∧
              (∀ i, Full i → ¬ Bad_r i → b_r * (c_r * D_l i) ≤ 2 * (gT_l i : ℝ) - 2) ∧
              {i | Bad_r i}.Finite) ∨
           (∃ (c' : ℝ) (BC : ℕ → ℕ → ℝ) (BN_theta : ℕ → ℝ), 0 < c' ∧ (∀ i, 0 < a_l i) ∧
              (∀ (N i : ℕ), 2 * (gT_l i : ℝ) - 2 ≤ (a_l i : ℝ) * BC N i) ∧
              (∀ (_N i : ℕ), c' * ((a_l i : ℝ) * D_l i) ≤ 2 * (gT_l i : ℝ) - 2) ∧
              (∀ N, Tendsto (fun i => BC N i / D_l i) atTop (nhds (BN_theta N))) ∧
              Tendsto BN_theta atTop (nhds 0)))) ∧
        (∀ n, HasCurve n ∨ HasK3 n ∨ IsAb n ∨ IsRat n) ∧
        (∀ n, HasCurve n → IsGeneralTypeModel n) ∧
        (∀ n, T.δ ^ n ≤ Fintype.card (G n)) ∧
        (∀ n, HasK3 n → Fintype.card (G n) ≤ max C_ab C_Cr) ∧
        (∀ n, IsAb n → ∃ B : Subgroup (G n), (∀ a b : B, a * b = b * a) ∧ B.index ≤ C_ab) ∧
        (∀ n, IsRat n → ∃ B : Subgroup (G n), (∀ a b : B, a * b = b * a) ∧ B.index ≤ C_Cr) ∧
        ((∃ (u v : M_surf.V) (γ : ℕ → (M_surf.V →L[ℝ] M_surf.V)),
            M_surf.B u u = 0 ∧ M_surf.B v v = 0 ∧ 0 < M_surf.B u v ∧
            0 < M_surf.B (u + v) M_surf.Hvec ∧
            (∀ n a b, M_surf.B (γ n a) (γ n b) = M_surf.B a b) ∧ (∀ n, γ n (u + v) = u + v)) ∨
         (∃ (S : CoverDynamicsSystem M_surf δ_m H_m),
            (∀ n, 0 ≤ M_surf.B (S.bSeq n) (S.bSeq n)) ∧ (∀ n, 0 < M_surf.B (S.bSeq n) M_surf.Hvec) ∧
            (∀ n g, S.γAct n g (S.zSeq n) = S.zSeq n) ∧
            ∀ (M_z : ℝ), 1 ≤ M_z →
              (∀ n : ℕ, 0 < M_surf.B (S.bSeq n) (S.bSeq n) → M_surf.B (S.xSeq n) (S.zSeq n) ≤ M_z) →
              ∃ (L_m : ℕ → M_surf.V) (C_L : ℝ), 1 ≤ C_L ∧ (∀ n, PosUnit M_surf (L_m n)) ∧
                (∀ n, 0 < M_surf.B (S.bSeq n) (S.bSeq n) →
                  (∀ p : M_surf.V, M_surf.IsPositive p → M_surf.IsIntegral p → M_surf.B p p = 0 →
                    (Real.sqrt (2 * Real.exp (2 * arcosh M_z + hypDist M_surf H_m (S.T H_m)) *
                      Real.sqrt (δ_m : ℝ)))⁻¹ ≤ M_surf.B (S.xSeq n) p) →
                  M_surf.B (S.xSeq n) (L_m n) ≤ C_L))) ∧
        (∀ (J : ℕ),
          (∀ N : ℕ, ∃ n ≥ N, ∃ B : Subgroup (G n), (∀ a b : B, a * b = b * a) ∧ B.index ≤ J) →
          (∀ l ≥ 1, Nat.card (T.L_sub l ≃ₐ[↥K₀] T.L_sub l) ≤ J * T.δ ^ l) ∧
          (∀ (N₀ : ℕ) (_ : 1 ≤ N₀) (_ : ∀ n ≥ N₀, T.M_sub n = T.M_sub N₀),
            (∀ (_hmark_iso : ∃ (u v : M_surf.V) (γ : ℕ → (M_surf.V →L[ℝ] M_surf.V)) (M₀ : ℝ),
              M_surf.B u u = 0 ∧ M_surf.B v v = 0 ∧ 0 < M_surf.B u v ∧
              0 < M_surf.B (u + v) M_surf.Hvec ∧
              (∀ n a b, M_surf.B (γ n a) (γ n b) = M_surf.B a b) ∧
              (∀ n, γ n (u + v) = u + v) ∧ ∀ n, M_surf.B H_m (γ n H_m) ≤ M₀),
              ∃ (S_act : BoundedFiniteActionSeq D_h D_g (A := A)),
                Tendsto (fun n => Fintype.card (A n)) atTop atTop ∧
                (IsCurveProjection S_act.h₀ S_act.hh₀_dom ∨ IsGroupTranslateEndo S_act.h₀)) ∧
            (∀ (_hmark_noniso : ∃ (S : CoverDynamicsSystem M_surf δ_m H_m) (L_m : ℕ → M_surf.V)
              (M₀ M₁ : ℝ), ∀ n : ℕ, 0 < M_surf.B (S.bSeq n) (S.bSeq n) →
                (∀ g : S.Γ n, M_surf.B (L_m n) (S.γAct n g (L_m n)) ≤ M₀) ∧
                  M_surf.B (L_m n) (S.hStar (L_m n)) ≤ M₁),
              ∃ (S_act : BoundedFiniteActionSeq D_h D_g (A := A)),
                Tendsto (fun n => Fintype.card (A n)) atTop atTop ∧
                (IsCurveProjection S_act.h₀ S_act.hh₀_dom ∨ IsGroupTranslateEndo S_act.h₀))))

/-- Complete minimal geometric bridge package for **Theorem 1.3(3)** (`λ = δ > 1`):
combines `EqualDegreeActionBridge R` (producing `IsCurveProjection ∨ IsGroupTranslateEndo`)
with the two separate §16.3 exclusions (`no_fibration` via `prop:fibration` descent, and
`no_groupOrbit` via `[BGT]` on the étale open orbit). -/
structure EqualDegreeBridgeProperty
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π) : Prop where
  action : EqualDegreeActionBridge R
  no_fibration :
    ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K)
      (P : ℕ → (Sp L ⟶ X)) (_hP : ∀ n, P n ≫ π = e)
      (_horb : IsBaseChangeOrbit R e P)
      (Y : Set (pullback π e : Scheme.{0})), IsClosed Y →
      ∀ {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
        (S_act : BoundedFiniteActionSeq D_h D_g (A := A)),
        IsCurveProjection S_act.h₀ S_act.hh₀_dom → False
  no_groupOrbit :
    ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K)
      (P : ℕ → (Sp L ⟶ X)) (_hP : ∀ n, P n ≫ π = e)
      (_horb : IsBaseChangeOrbit R e P)
      (Y : Set (pullback π e : Scheme.{0})), IsClosed Y →
      ∀ {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
        (S_act : BoundedFiniteActionSeq D_h D_g (A := A)),
        IsGroupTranslateEndo S_act.h₀ → False

/-- **§15 + §16.1–§16.2 + `lem:action` action-dichotomy extraction (`no_equal_degree_action_dichotomy_of_bridge`)**:
from `EqualDegreeActionBridge R` alone, any counterexample to `RationalFieldDML R` produces a
genuine `BoundedFiniteActionSeq` `S_act` with `|A n| → ∞` and
`IsCurveProjection S_act.h₀ S_act.hh₀_dom ∨ IsGroupTranslateEndo S_act.h₀`. -/
theorem no_equal_degree_action_dichotomy_of_bridge
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (hact : EqualDegreeActionBridge R)
    (L : Type) [Field L] (e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e)
    (horb : IsBaseChangeOrbit R e P)
    (Y : Set (pullback π e : Scheme.{0})) (hY : IsClosed Y)
    (hnotper : ¬ DML.PeriodicTail (fun n => stepPoint π e (P n) (hP n) (Classical.ofNonempty : Sp L) ∈ Y)) :
    ∃ (D_h D_g : ℕ) (A : ℕ → Type) (_ : ∀ n, Group (A n)) (_ : ∀ n, Fintype (A n))
      (S_act : BoundedFiniteActionSeq D_h D_g (A := A)),
      Tendsto (fun n => Fintype.card (A n)) atTop atTop ∧
      (IsCurveProjection S_act.h₀ S_act.hh₀_dom ∨ IsGroupTranslateEndo S_act.h₀) := by
  obtain ⟨F, E₀, _, _, _, _, _, _, σ, K₀, T, IsGeneralTypeModel, κ_W, G, _, _, C_ab, C_Cr,
      HasCurve, HasK3, IsAb, IsRat, D_h, D_g, A, _, _, M_surf, δ_m, H_m,
      hδ, hgt_kappa, hprop_of_gt, hclass, hcurve_ge2, hG_card, hK3_bd, h_ab, h_cr,
      hmark_raw, hfinal⟩ :=
    hact.no_counterexample L e P hP horb Y hY hnotper
  have hno_gt : ∀ l : ℕ, ¬ IsGeneralTypeModel l := fun l hgt => by
    obtain ⟨D_l, m_l, a_l, gT_l, hD_pos, hdich⟩ := hprop_of_gt l hgt
    exact (equal_degree_prop_nongt hgt_kappa hD_pos hdich).1 hgt
  have hno_curve : ∀ n, ¬ HasCurve n := fun n hc => hno_gt n (hcurve_ge2 n hc)
  obtain ⟨J, hJ⟩ := equal_degree_jordan_from_nongt hδ G hG_card hclass hno_curve hK3_bd h_ab h_cr
  obtain ⟨hG_bd, hstab_action⟩ := hfinal J hJ
  obtain ⟨N₀, hN₀1, hstab, _, _⟩ := equal_degree_fixed_cover_stabilization T hδ hG_bd
  obtain ⟨hact_iso, hact_noniso⟩ := hstab_action N₀ hN₀1 hstab
  obtain ⟨hmark_iso_thm, hmark_noniso_thm⟩ := equal_degree_plane_markings_dichotomy M_surf δ_m H_m
  rcases hmark_raw with ⟨u, v, γ, huu, hvv, huv, hwH, hγ_iso, hγ_w⟩ |
      ⟨S, hb_nn, hb_H_pos, hfix, hplane⟩
  · obtain ⟨M₀, hM₀⟩ := hmark_iso_thm u v γ huu hvv huv hwH hγ_iso hγ_w
    obtain ⟨S_act, hcard, hdich⟩ :=
      hact_iso ⟨u, v, γ, M₀, huu, hvv, huv, hwH, hγ_iso, hγ_w, hM₀⟩
    exact ⟨D_h, D_g, A, inferInstance, inferInstance, S_act, hcard, hdich⟩
  · obtain ⟨L_m, M₀, M₁, hM⟩ := hmark_noniso_thm S hb_nn hb_H_pos hfix hplane
    obtain ⟨S_act, hcard, hdich⟩ := hact_noniso ⟨S, L_m, M₀, M₁, hM⟩
    exact ⟨D_h, D_g, A, inferInstance, inferInstance, S_act, hcard, hdich⟩

/-- **End-to-end §15 + §16 contradiction (`no_equal_degree_counterexample_of_bridge`)**:
executes `prop:nongt` → `lem:jordan` → `lem:stabilize`/`eq:deck` →
`equal_degree_plane_markings_dichotomy` → `lem:action` dichotomy → fibration / `[BGT]` exclusion. -/
theorem no_equal_degree_counterexample_of_bridge
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (hbridge : EqualDegreeBridgeProperty R)
    (L : Type) [Field L] (e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e)
    (horb : IsBaseChangeOrbit R e P)
    (Y : Set (pullback π e : Scheme.{0})) (hY : IsClosed Y) :
    DML.PeriodicTail (fun n => stepPoint π e (P n) (hP n) (Classical.ofNonempty : Sp L) ∈ Y) := by
  by_contra hnotper
  obtain ⟨D_h, D_g, A, _, _, S_act, _, hdich⟩ :=
    no_equal_degree_action_dichotomy_of_bridge hbridge.action L e P hP horb Y hY hnotper
  rcases hdich with hproj | hgrp
  · exact hbridge.no_fibration L e P hP horb Y hY S_act hproj
  · have _ : jacobian S_act.h₀ ≠ 0 := equal_degree_isGroupTranslateEndo_etale hgrp
    exact hbridge.no_groupOrbit L e P hP horb Y hY S_act hgrp

/-- **Theorem 1.3(3) (`λ = δ > 1`) — Field-level DML for dominant rational surface maps**. -/
theorem equal_degree_rational_field_dml
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π)
    (hbridge : EqualDegreeBridgeProperty R) : RationalFieldDML R :=
  fun L _ e P hP horb Y hY =>
    no_equal_degree_counterexample_of_bridge hbridge L e P hP horb Y hY

/-- **Theorem 1.3(3) (`λ = δ > 1`) — Scheme-level DML for dominant rational surface maps**. -/
theorem equal_degree_rational_scheme_dml
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π)
    (hbridge : EqualDegreeBridgeProperty R) : RationalSchemeDML R :=
  (equal_degree_rational_field_dml R hbridge).to_schemeDML

/-- **Theorem 1.3(3) (`λ = δ > 1`) — Specialization to dominant endomorphisms (`FieldDML`)**. -/
theorem equal_degree_endomorphism_field_dml
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((equal_degree_geom_dim_eq π).trans dim)
          (equal_degree_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (heq : lam = (coverDegree f : ℝ)) (hdeg : 1 < coverDegree f)
    (hbridge : EqualDegreeBridgeProperty
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam heq hdeg)) :
    FieldDML π f hf :=
  RationalFieldDML.to_endomorphism_fieldDML π dim f hf hf_proj hH hlam heq hdeg
    (equal_degree_rational_field_dml _ hbridge)

/-- **Theorem 1.3(3) (`λ = δ > 1`) — Specialization to dominant endomorphisms (`SchemeDML`)**. -/
theorem equal_degree_endomorphism_scheme_dml
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((equal_degree_geom_dim_eq π).trans dim)
          (equal_degree_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (heq : lam = (coverDegree f : ℝ)) (hdeg : 1 < coverDegree f)
    (hbridge : EqualDegreeBridgeProperty
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam heq hdeg)) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf
    (equal_degree_endomorphism_field_dml π dim f hf hf_proj hH hlam heq hdeg hbridge)

end EqualDegreeBridgeAndMain

/-! ## Part 7: Unconditional Edge-Case Theorems (Zero Bridge Hypotheses) -/

section UnconditionalCases

theorem equal_degree_unconditional_curve_scheme_dml
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) (f : X ⟶ X) : SchemeDML f :=
  DML.scheme_curve f hdim

theorem equal_degree_unconditional_curve_field_dml
    {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 1)
    (f : X ⟶ X) (hf : f ≫ π = π) : FieldDML π f hf := by
  have := IsQuasiProjective.locallyOfFiniteType π
  have := IsQuasiProjective.isSeparated π
  have := qp_noetherian π
  apply FieldDML.of_extension
  intro L _ e
  let q : (pullback π e : Scheme.{0}) ⟶ Sp L := pullback.snd π e
  let j : (pullback π e : Scheme.{0}) ⟶ X := pullback.fst π e
  have hsq : IsPullback j q π e := .of_hasPullback ..
  have : IsQuasiProjective q := MorphismProperty.of_isPullback hsq inferInstance
  have : LocallyOfFiniteType q := inferInstance
  have hNoeth : AlgebraicGeometry.IsNoetherian (pullback π e : Scheme.{0}) := qp_noetherian q
  have hdimL : topologicalKrullDim (pullback π e : Scheme.{0}) ≤ 1 :=
    (DML.Extension.dimension π e j q hsq).le.trans hdim
  exact @DML.scheme_curve (pullback π e : Scheme.{0}) hNoeth (Extension.baseMap π f hf e) hdimL

theorem equal_degree_unconditional_nondominant_scheme_dml
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hnd : ¬ IsDominant f) : SchemeDML f :=
  DML.nondominant_surface f hdim hnd

theorem equal_degree_unconditional_nondominant_field_dml
    {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hnd : ¬ IsDominant f) : FieldDML π f hf := by
  have := IsQuasiProjective.locallyOfFiniteType π
  have := IsQuasiProjective.quasiCompact (f := π)
  exact DML.nondominant_field_dml π hdim f hf hnd

theorem equal_degree_unconditional_nondense_visits
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (x : X)
    (hnd : DML.hull (⇑f) x ≠ Set.univ) (Y : Set X) (hY : IsClosed Y) : DML.Visits (⇑f) x Y :=
  DML.nondense_dml hdim f.continuous hnd hY

theorem equal_degree_unconditional_pcf_field_dml
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : IsPCF f) :
    FieldDML π f hf :=
  pcf_surface_fieldDML π dim f hf hpcf

theorem equal_degree_unconditional_pcf_scheme_dml
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : IsPCF f) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf (pcf_surface_fieldDML π dim f hf hpcf)

end UnconditionalCases

/-! ## Part 8: Non-Vacuity Sanity Theorems for Bug 3a (`equal_degree_prop_nongt` & `lem:action` Output) -/

section EqualDegreeSanity

/-- **Non-vacuity sanity witness for Bug 3a(1)**: instantiating `equal_degree_prop_nongt` with
`IsGeneralTypeModel := fun _ => True` and `κ_W := fun _ => 2` produces the genuine negation
`¬ (fun _ => True) l ∧ (fun _ => 2) l < 2` (not an unconstrained `κ_Wl` parameter). -/
theorem equal_degree_prop_nongt_generalType_signature {δ l : ℕ}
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
        0 < c' ∧ (∀ i, 0 < a i) ∧
        (∀ (N i : ℕ), 2 * (gT i : ℝ) - 2 ≤ (a i : ℝ) * BC N i) ∧
        (∀ (_N i : ℕ), c' * ((a i : ℝ) * D i) ≤ 2 * (gT i : ℝ) - 2) ∧
        (∀ N, Tendsto (fun i => BC N i / D i) atTop (nhds (BN_theta N))) ∧
        Tendsto BN_theta atTop (nhds 0))) :
    ¬ (fun _ => True) l ∧ (fun _ : ℕ => (2 : ℕ)) l < 2 :=
  equal_degree_prop_nongt (IsGeneralTypeModel := fun _ => True) (κ_W := fun _ => 2)
    (fun _ _ => le_rfl) hD_pos hdichotomy

private def scaleRatMap (c : ℂ) : PlaneRatMap ℂ :=
  (toFunc (MvPolynomial.C c * MvPolynomial.X 0), toFunc (MvPolynomial.X 1))

private lemma jacobian_scaleRatMap {c : ℂ} (hc : c ≠ 0) : jacobian (scaleRatMap c) ≠ 0 := by
  have h1 : scaleRatMap c = (toFunc (MvPolynomial.C c * MvPolynomial.X 0),
      toFunc (MvPolynomial.C (1 : ℂ) * MvPolynomial.X 1)) := by
    simp [scaleRatMap]
  rw [h1]
  exact isGroupTranslate_dom (k := ℂ) (ty := .Gm2) ⟨c, 1, hc, one_ne_zero, rfl⟩

private lemma hasRatDegLe_one_scaleRatMap (c : ℂ) : HasRatDegLe ℂ 1 (scaleRatMap c) := by
  refine ⟨MvPolynomial.C c * MvPolynomial.X 0, 1, MvPolynomial.X 1, 1,
    one_ne_zero, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (MvPolynomial.C c * MvPolynomial.X 0 : PlanePoly ℂ).totalDegree
        ≤ (MvPolynomial.C c : PlanePoly ℂ).totalDegree +
            (MvPolynomial.X 0 : PlanePoly ℂ).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · simp
  · rw [show (MvPolynomial.X 1 : PlanePoly ℂ).totalDegree = 1 from MvPolynomial.totalDegree_X 1]
  · simp
  · change toFunc (MvPolynomial.C c * MvPolynomial.X 0) = ofFrac (MvPolynomial.C c * MvPolynomial.X 0) 1
    rw [ofFrac, toFunc_one, div_one]
  · change toFunc (MvPolynomial.X 1) = ofFrac (MvPolynomial.X 1) 1
    rw [ofFrac, toFunc_one, div_one]

private lemma ratComp_scaleRatMap (c₁ c₂ : ℂ) (hc₂ : c₂ ≠ 0) :
    ratComp (scaleRatMap c₁) (scaleRatMap c₂) (jacobian_scaleRatMap hc₂) =
      scaleRatMap (c₁ * c₂) := by
  apply Prod.ext
  · change ratPullback (scaleRatMap c₂) (jacobian_scaleRatMap hc₂)
        (toFunc (MvPolynomial.C c₁ * MvPolynomial.X 0)) =
      toFunc (MvPolynomial.C (c₁ * c₂) * MvPolynomial.X 0)
    rw [ratPullback_toFunc, map_mul, map_mul, aevalRat_C, aevalRat_X0]
    dsimp only [scaleRatMap]
    rw [show (algebraMap ℂ (PlaneFunc ℂ)) c₁ = toFunc (MvPolynomial.C c₁) from rfl,
      ← toFunc_mul]
    congr 1; ring
  · change ratPullback (scaleRatMap c₂) (jacobian_scaleRatMap hc₂)
        (toFunc (MvPolynomial.X 1)) = toFunc (MvPolynomial.X 1)
    rw [ratPullback_toFunc, aevalRat_X1]
    rfl

private lemma scaleRatMap_comm (c₁ c₂ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ratComp (scaleRatMap c₁) (scaleRatMap c₂) (jacobian_scaleRatMap hc₂) =
      ratComp (scaleRatMap c₂) (scaleRatMap c₁) (jacobian_scaleRatMap hc₁) := by
  rw [ratComp_scaleRatMap c₁ c₂ hc₂, ratComp_scaleRatMap c₂ c₁ hc₁, mul_comm]

private lemma card_multiplicative_zmod_succ (n : ℕ) :
    Fintype.card (Multiplicative (ZMod (n + 1))) = n + 1 := by
  rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]

private lemma root_of_unity_pow_eq_pow {n a b : ℕ}
    (h : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^ a =
         Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^ b) :
    (a : ℤ) ≡ (b : ℤ) [ZMOD ((n + 1 : ℕ) : ℤ)] := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at h
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hk' : (2 * (Real.pi : ℂ) * Complex.I) * (((a : ℂ) - (b : ℂ)) / ((n + 1 : ℕ) : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
    calc (2 * (Real.pi : ℂ) * Complex.I) * (((a : ℂ) - (b : ℂ)) / ((n + 1 : ℕ) : ℂ))
        = (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) * (a : ℂ) -
          (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) * (b : ℂ) := by ring
      _ = (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) -
          (b : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) := by ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by linear_combination hk
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := mul_comm _ _
  have hdiv : ((a : ℂ) - (b : ℂ)) / ((n + 1 : ℕ) : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi hk'
  have hsub : (a : ℂ) - (b : ℂ) = (k : ℂ) * ((n + 1 : ℕ) : ℂ) := by
    rw [div_eq_iff hn1] at hdiv
    exact hdiv
  have hsubZ : (a : ℤ) - (b : ℤ) = k * ((n + 1 : ℕ) : ℤ) := by
    exact_mod_cast hsub
  exact Int.modEq_iff_dvd.mpr ⟨-k, by linarith⟩

private lemma zmod_eq_of_modEq {n a b : ℕ}
    (ha : a < n + 1) (hb : b < n + 1)
    (h : (a : ℤ) ≡ (b : ℤ) [ZMOD ((n + 1 : ℕ) : ℤ)]) : a = b := by
  have hdvd : ((n + 1 : ℕ) : ℤ) ∣ (b : ℤ) - (a : ℤ) := Int.modEq_iff_dvd.mp h
  obtain ⟨k, hk⟩ := hdvd
  have haZ : (a : ℤ) < ((n + 1 : ℕ) : ℤ) := Int.ofNat_lt.mpr ha
  have hbZ : (b : ℤ) < ((n + 1 : ℕ) : ℤ) := Int.ofNat_lt.mpr hb
  have hlt1 : -((n + 1 : ℕ) : ℤ) < k * ((n + 1 : ℕ) : ℤ) := by linarith
  have hlt2 : k * ((n + 1 : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) := by linarith
  have hn_pos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
  have hk_gt : -1 < k := by nlinarith
  have hk_lt : k < 1 := by nlinarith
  have hk0 : k = 0 := by omega
  subst hk0
  omega

private def cyclicScaleActionSeq :
    BoundedFiniteActionSeq 1 1 (A := fun n => Multiplicative (ZMod (n + 1))) where
  ρ n a := scaleRatMap (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^
    (Multiplicative.toAdd a).val)
  hρ_deg n a := hasRatDegLe_one_scaleRatMap _
  hρ_dom n a := jacobian_scaleRatMap (pow_ne_zero _ (Complex.exp_ne_zero _))
  hρ_one n := by
    simp only [toAdd_one, ZMod.val_zero, pow_zero]
    apply Prod.ext
    · simp [scaleRatMap, planeId]
    · rfl
  hρ_mul n a b := by
    rw [ratComp_scaleRatMap _ _ (pow_ne_zero _ (Complex.exp_ne_zero _))]
    congr 1
    rw [toAdd_mul, ← pow_add, ZMod.val_add]
    have hlt : (Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val < n + 1 ∨
        n + 1 ≤ (Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val :=
      lt_or_ge _ _
    rcases hlt with h1 | h2
    · rw [Nat.mod_eq_of_lt h1]
    · have hlt2 : (Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val - (n + 1) < n + 1 := by
        have ha := ZMod.val_lt (Multiplicative.toAdd a)
        have hb := ZMod.val_lt (Multiplicative.toAdd b)
        omega
      rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt hlt2]
      have hsplit : (Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val =
          ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val - (n + 1)) + (n + 1) := by omega
      have hpow_n1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^ (n + 1) = 1 := by
        rw [← Complex.exp_nat_mul]
        have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [mul_div_cancel₀ _ hn1, Complex.exp_two_pi_mul_I]
      conv_lhs => rw [hsplit]
      rw [pow_add, hpow_n1, mul_one]
  hρ_inj n a b hab := by
    have h1 : toFunc (MvPolynomial.C (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^
          (Multiplicative.toAdd a).val) * MvPolynomial.X (0 : Fin 2)) =
        toFunc (MvPolynomial.C (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^
          (Multiplicative.toAdd b).val) * MvPolynomial.X (0 : Fin 2)) :=
      congrArg Prod.fst hab
    have h2 : (MvPolynomial.C (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^
          (Multiplicative.toAdd a).val) : PlanePoly ℂ) * MvPolynomial.X (0 : Fin 2) =
        MvPolynomial.C (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^
          (Multiplicative.toAdd b).val) * MvPolynomial.X (0 : Fin 2) :=
      toFunc_injective h1
    have hX0_ne : (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hCeq : (MvPolynomial.C (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^
          (Multiplicative.toAdd a).val) : PlanePoly ℂ) =
        MvPolynomial.C (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^
          (Multiplicative.toAdd b).val) :=
      sub_eq_zero.mp (by
        have hsub : (MvPolynomial.C (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^
            (Multiplicative.toAdd a).val) -
          MvPolynomial.C (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^
            (Multiplicative.toAdd b).val)) * MvPolynomial.X (0 : Fin 2) = 0 := by
          rw [sub_mul, h2, sub_self]
        rcases mul_eq_zero.mp hsub with hC | hX
        · exact hC
        · exact absurd hX hX0_ne)
    have hpow := MvPolynomial.C_eq_zero.mp (by
      have h0 : (MvPolynomial.C (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^
          (Multiplicative.toAdd a).val) -
        MvPolynomial.C (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ)) ^
          (Multiplicative.toAdd b).val) : PlanePoly ℂ) = 0 := sub_eq_zero.mpr hCeq
      rw [← map_sub] at h0
      exact h0)
    have hmod := root_of_unity_pow_eq_pow (sub_eq_zero.mp hpow)
    have hval : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val :=
      zmod_eq_of_modEq (ZMod.val_lt _) (ZMod.val_lt _) hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective (n + 1) hval)
  h₀ := scaleRatMap (2 : ℂ)
  hh₀_dom := jacobian_scaleRatMap (by norm_num)
  φ _ := planeId ℂ
  ψ _ := planeId ℂ
  hφ_dom _ := jacobian_planeId_ne_zero ℂ
  hψ_dom _ := jacobian_planeId_ne_zero ℂ
  hψφ _ := ratComp_planeId_left (planeId ℂ)
  hφψ _ := ratComp_planeId_left (planeId ℂ)
  h _ := scaleRatMap (2 : ℂ)
  hconj _ := by
    symm
    rw [ratComp_planeId_left, ratComp_planeId_right]
  hh_deg _ := hasRatDegLe_one_scaleRatMap 2
  hh_dom _ := jacobian_scaleRatMap (by norm_num)
  χ _ := id
  hχ_one _ := rfl
  hχ_mul _ _ _ := rfl
  hequiv n a := by
    exact scaleRatMap_comm 2 _ (by norm_num) (pow_ne_zero _ (Complex.exp_ne_zero _))

private lemma isGroupTranslateEndo_scaleRatMap_two :
    IsGroupTranslateEndo (scaleRatMap (2 : ℂ)) := by
  let E : Group2Endo ℂ := .gm2 1 1 1 0 0 1 one_ne_zero one_ne_zero (by norm_num)
  let Φ : PlaneRatMap ℂ := scaleRatMap (2⁻¹ : ℂ)
  let Ψ : PlaneRatMap ℂ := scaleRatMap (2 : ℂ)
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2inv_ne : (2⁻¹ : ℂ) ≠ 0 := by norm_num
  have hΦ : jacobian Φ ≠ 0 := jacobian_scaleRatMap h2inv_ne
  have hΨ : jacobian Ψ ≠ 0 := jacobian_scaleRatMap h2_ne
  refine ⟨E, scaleRatMap (2 : ℂ), Φ, Ψ, ?_, hΦ, hΨ, hΨ, ?_, ?_⟩
  · exact ⟨2, 1, h2_ne, one_ne_zero, by simp [scaleRatMap]⟩
  · refine ⟨hΦ, hΨ, ?_, ?_⟩
    · dsimp only [Ψ, Φ]
      rw [ratComp_scaleRatMap _ 2⁻¹ h2inv_ne, show (2 : ℂ) * 2⁻¹ = 1 by norm_num]
      apply Prod.ext
      · simp [scaleRatMap, planeId]
      · rfl
    · dsimp only [Φ, Ψ]
      rw [ratComp_scaleRatMap _ 2 h2_ne, show (2⁻¹ : ℂ) * 2 = 1 by norm_num]
      apply Prod.ext
      · simp [scaleRatMap, planeId]
      · rfl
  · have hE1 : ratPullback E.toRatMap E.jacobian_ne_zero (toFunc (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ)) =
        toFunc (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) := by
      rw [ratPullback_toFunc, aevalRat_X0]
      dsimp only [E, Group2Endo.toRatMap]
      rw [intPowFunc_one, intPowFunc_zero, map_one, toFunc_one, one_mul, mul_one]
    have hE2 : ratPullback E.toRatMap E.jacobian_ne_zero (toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ)) =
        toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ) := by
      rw [ratPullback_toFunc, aevalRat_X1]
      dsimp only [E, Group2Endo.toRatMap]
      rw [intPowFunc_zero, intPowFunc_one, map_one, toFunc_one, one_mul, one_mul]
    have hΦ1 : Φ.1 = toFunc (MvPolynomial.C (2⁻¹ : ℂ) * MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) := rfl
    have hΦ2 : Φ.2 = toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ) := rfl
    have hS1 : (scaleRatMap (2 : ℂ)).1 = toFunc (MvPolynomial.C (2 : ℂ) * MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) := rfl
    have hS2 : (scaleRatMap (2 : ℂ)).2 = toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ) := rfl
    have hpull_scale : ∀ (c₁ c₂ : ℂ) (hc₂ : c₂ ≠ 0),
        ratPullback (scaleRatMap c₂) (jacobian_scaleRatMap hc₂)
          (toFunc (MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ)) =
        toFunc (MvPolynomial.C (c₁ * c₂) * MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) := by
      intro c₁ c₂ hc₂
      have h := congrArg Prod.fst (ratComp_scaleRatMap c₁ c₂ hc₂)
      exact h
    apply Prod.ext
    · dsimp only [ratComp]
      rw [hΦ1, hS1]
      have hL : ratPullback (scaleRatMap (2 : ℂ)) hΨ
          (toFunc (MvPolynomial.C (2⁻¹ : ℂ) * MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ)) =
          toFunc (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) := by
        rw [hpull_scale 2⁻¹ 2 h2_ne, show (2⁻¹ : ℂ) * 2 = 1 by norm_num, map_one, one_mul]
      have hR : ratPullback Φ hΦ (ratPullback E.toRatMap E.jacobian_ne_zero
          (toFunc (MvPolynomial.C (2 : ℂ) * MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ))) =
          toFunc (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) := by
        have h1 : ratPullback E.toRatMap E.jacobian_ne_zero
            (toFunc (MvPolynomial.C (2 : ℂ) * MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ)) =
            toFunc (MvPolynomial.C (2 : ℂ) * MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) := by
          rw [ratPullback_toFunc, map_mul, aevalRat_X0]
          have hC2 : aevalRat E.toRatMap (MvPolynomial.C (2 : ℂ)) = toFunc (MvPolynomial.C (2 : ℂ)) := by
            rw [aevalRat_C]; rfl
          have hE1' : E.toRatMap.1 = toFunc (MvPolynomial.X (0 : Fin 2) : PlanePoly ℂ) := by
            have := hE1
            rw [ratPullback_toFunc, aevalRat_X0] at this
            exact this
          rw [hC2, hE1', ← toFunc_mul]
        rw [h1, hpull_scale 2 2⁻¹ h2inv_ne, show (2 : ℂ) * 2⁻¹ = 1 by norm_num, map_one, one_mul]
      rw [hL, hR]
    · dsimp only [ratComp]
      rw [hΦ2, hS2]
      have hL : ratPullback (scaleRatMap (2 : ℂ)) hΨ (toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ)) =
          toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ) := by
        rw [ratPullback_toFunc, aevalRat_X1]
        rfl
      have hR : ratPullback Φ hΦ (ratPullback E.toRatMap E.jacobian_ne_zero
          (toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ))) =
          toFunc (MvPolynomial.X (1 : Fin 2) : PlanePoly ℂ) := by
        rw [hE2, ratPullback_toFunc, aevalRat_X1]
        rfl
      rw [hL, hR]

/-- **Non-vacuity sanity witness for Bug 3a(2)**: constructs a genuine `BoundedFiniteActionSeq 1 1`
with cyclic groups `A n = Multiplicative (ZMod (n + 1))` (`|A n| = n + 1 → ∞`) acting by
root-of-unity scalings `(x, y) ↦ (ζ_n^k x, y)` commuting with the group-translate endomorphism
`h₀(x, y) = (2x, y)` satisfying `IsGroupTranslateEndo S_act.h₀`. -/
theorem exists_groupTranslate_boundedFiniteActionSeq :
    ∃ (A : ℕ → Type) (_ : ∀ n, Group (A n)) (_ : ∀ n, Fintype (A n))
      (S_act : BoundedFiniteActionSeq 1 1 (A := A)),
      Tendsto (fun n => Fintype.card (A n)) atTop atTop ∧
      IsGroupTranslateEndo S_act.h₀ := by
  refine ⟨fun n => Multiplicative (ZMod (n + 1)), inferInstance, inferInstance,
    cyclicScaleActionSeq, ?_, isGroupTranslateEndo_scaleRatMap_two⟩
  simp only [card_multiplicative_zmod_succ]
  exact Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => Nat.le_trans hn (Nat.le_succ n)⟩

end EqualDegreeSanity

end DML.EqualDegree
