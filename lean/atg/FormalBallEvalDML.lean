import FormalDisc
import TameLiftBall
import WittBackward
import StalkReturn
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# 1D Formal Disc Evaluation at `z = p` and Unconditional `N`-Dimensional Formal Ball (`eq:ball`)

100% unconditional analytic/formal-power-series ingredients for Theorem 1.7 (`\label{th:L}`, §4):
1. `witt_adic_t2_complete_hasEval`, `isLocalHom_disc_eval_at_p`, `disc_eval_deep_witt_point`,
   `disc_eval_deep_witt_point_witt`: equips `W(k)` with its `(p)`-adic topology (`T2Space`,
   `CompleteSpace`, `PowerSeries.HasEval p`), and evaluates a 1D formal disc at `z₀ = p` to produce
   a `W(k)`-point `y₀ : Sp W ⟶ X` centered at `z` with `y₀ g ≠ 0` and arbitrarily deep
   `W(k)`-valued preimages (`main.tex` ll. 1054–1058).
2. `mvPowerSeries_henselian_monic_X`, `formal_ball_from_standard_etale`: unconditional Henselian
   lifting over `MvPowerSeries (Fin N) R` via quadratic Newton iteration in the `(X₁, …, X_N)`-adic
   topology, constructing the injective `N`-dimensional formal ball
   `λ : S →+* MvPowerSeries (Fin N) (WittVector p k)` (`eq:ball`, `main.tex` ll. 953–972).
-/

noncomputable section

namespace DML.CurveTargets

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace
open IsLocalRing
open DML DML.Stalk
open scoped Topology Uniformity

section DiscEvalPoint

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

private theorem comap_maximalIdeal_eq_of_isLocalHom'
    {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] :
    (maximalIdeal S).comap f = maximalIdeal R := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal] at hx
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu; exact hx (hu.map f)
  · intro x hx
    rw [IsLocalRing.mem_maximalIdeal] at hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
    intro hu; exact hx (isUnit_of_map_unit f x hu)

private theorem witt_ker_truncate_eq_span_p_pow (n : ℕ) :
    RingHom.ker (WittVector.truncate (p := p) (n := n) (R := k)) =
      (Ideal.span {(p : WittVector p k)}) ^ n := by
  ext x
  rw [WittVector.mem_ker_truncate, Ideal.span_singleton_pow,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

private theorem ker_constantCoeff_eq_span_X (W : Type*) [CommRing W] (N : ℕ) :
    RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin N) (R := W)) =
      Ideal.span (Set.range (MvPowerSeries.X (σ := Fin N) (R := W))) := by
  let IL : Ideal (MvPowerSeries (Fin N) W) :=
    Ideal.span (Set.range (MvPowerSeries.X (σ := Fin N) (R := W)))
  ext f; rw [RingHom.mem_ker]
  constructor
  · intro hf0
    change f ∈ IL
    rw [← pow_one IL]
    refine DML.TameLift.mem_span_X_pow_of_coeff_eq_zero 1 f fun α hα => ?_
    have hα0 : α = 0 := by
      ext i; rw [Finsupp.coe_zero, Pi.zero_apply]; by_contra hi
      have hsum : (α.sum fun _ e => e) = ∑ j : Fin N, α j := Finsupp.sum_fintype _ _ (fun _ => rfl)
      have hlt : ∑ j : Fin N, α j < 1 := by rw [← hsum]; exact hα
      have hge : α i ≤ ∑ j : Fin N, α j :=
        Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact hi (Nat.lt_one_iff.mp (lt_of_le_of_lt hge hlt))
    subst hα0; exact hf0
  · intro hf
    rw [Ideal.mem_span_range_iff_exists_fun] at hf
    obtain ⟨c, rfl⟩ := hf; rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_comm (c i) (MvPowerSeries.X i), map_mul, MvPowerSeries.constantCoeff_X, zero_mul]

omit [Fact (Nat.Prime p)] [Field k] [CharP k p] in
private lemma finite_truncatedWittVector (m : ℕ) : Finite (TruncatedWittVector p m k) := by
  refine Finite.of_injective (fun y : TruncatedWittVector p m k => fun i : Fin m => y.coeff i) ?_
  intro a b hab
  ext i
  exact congrFun hab i

/-- In the `(p)`-adic topology `I.adicTopology` on `W(k)` (`I = Ideal.span {p}`),
`W(k)` is Hausdorff (`T2Space`), `CompleteSpace`, and satisfies `PowerSeries.HasEval p`. -/
theorem witt_adic_t2_complete_hasEval :
    let W := WittVector p k
    let I : Ideal W := Ideal.span {(p : W)}
    letI : WithIdeal W := ⟨I⟩
    T2Space W ∧ CompleteSpace W ∧ PowerSeries.HasEval (p : W) := by
  classical
  let W := WittVector p k
  let I : Ideal W := Ideal.span {(p : W)}
  let : WithIdeal W := ⟨I⟩
  have : IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k) := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer (R := WittVector p k)
      (p : WittVector p k)).mp (WittVector.irreducible p)]
    infer_instance
  have hmax : I = maximalIdeal (WittVector p k) :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer (R := WittVector p k)
      (p : WittVector p k)).mp (WittVector.irreducible p)).symm
  have hI_comp : IsAdicComplete I W := hmax.symm ▸ this
  have hI_open : ∀ n : ℕ, IsOpen ((I ^ n : Ideal W) : Set W) := fun n => by
    rw [isOpen_iff_mem_nhds]; intro u hu
    have hmem : (fun y => u + y) '' ((I ^ n : Ideal W) : Set W) ∈ 𝓝 u :=
      (I.hasBasis_nhds_adic u).mem_of_mem (i := n) trivial
    have heq : (fun y => u + y) '' ((I ^ n : Ideal W) : Set W) = ((I ^ n : Ideal W) : Set W) := by
      ext z; simp only [Set.mem_image]
      exact ⟨fun ⟨y, hy, hzy⟩ => hzy ▸ (I ^ n).add_mem hu hy,
        fun hz => ⟨z - u, (I ^ n).sub_mem hz hu, add_sub_cancel u z⟩⟩
    rwa [heq] at hmem
  have hcoset_open : ∀ (n : ℕ) (w : W),
      IsOpen ((WittVector.truncate (p := p) (n := n) (R := k)) ⁻¹'
        ({WittVector.truncate (p := p) (n := n) (R := k) w} : Set _)) := fun n w => by
    have heq : (WittVector.truncate (p := p) (n := n) (R := k)) ⁻¹'
        ({WittVector.truncate (p := p) (n := n) (R := k) w} : Set _) =
        (Homeomorph.addRight w) '' ((I ^ n : Ideal W) : Set W) := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · intro hz; refine ⟨z - w, ?_, sub_add_cancel z w⟩
        rw [← witt_ker_truncate_eq_span_p_pow n]
        change z - w ∈ RingHom.ker (WittVector.truncate n)
        rw [RingHom.mem_ker, map_sub, hz, sub_self]
      · rintro ⟨u, hu, rfl⟩
        change WittVector.truncate n (u + w) = WittVector.truncate n w
        rw [map_add, show WittVector.truncate n u = 0 from by
          rwa [← RingHom.mem_ker, witt_ker_truncate_eq_span_p_pow n], zero_add]
    rw [heq]
    exact (Homeomorph.addRight w).isOpenMap _ (hI_open n)
  let : ∀ m : ℕ, TopologicalSpace (TruncatedWittVector p m k) := fun _ => ⊥
  let : ∀ m : ℕ, DiscreteTopology (TruncatedWittVector p m k) := fun _ => ⟨rfl⟩
  have htr_cont : ∀ m : ℕ, Continuous (WittVector.truncate (p := p) (n := m) (R := k)) := fun m => by
    have : Finite (TruncatedWittVector p m k) := finite_truncatedWittVector m
    rw [continuous_def]; intro U _
    have hcov : (WittVector.truncate (p := p) (n := m) (R := k)) ⁻¹' U =
        ⋃ y ∈ (Set.toFinite (U : Set (TruncatedWittVector p m k))).toFinset,
          (WittVector.truncate (p := p) (n := m) (R := k)) ⁻¹' ({y} : Set _) := by
      ext w; simp
    rw [hcov]; refine isOpen_biUnion fun y _ => ?_
    obtain ⟨w, rfl⟩ := WittVector.truncate_surjective (p := p) (n := m) (R := k) y
    exact hcoset_open m w
  have ht2 : T2Space W := by
    rw [t2Space_iff_nhds]; intro x y hxy
    have hex : ∃ n : ℕ, x - y ∉ I ^ n := by
      by_contra! hall
      exact sub_ne_zero.mpr hxy (hI_comp.toIsHausdorff.haus (x - y) fun n =>
        SModEq.sub_mem.mpr (by rw [smul_eq_mul, Ideal.mul_top, sub_zero]; exact hall n))
    obtain ⟨n, hn⟩ := hex
    have htr_ne : WittVector.truncate (p := p) (n := n) (R := k) x ≠
        WittVector.truncate (p := p) (n := n) (R := k) y := fun heq => hn (by
      rw [← witt_ker_truncate_eq_span_p_pow n, RingHom.mem_ker, map_sub, heq, sub_self])
    have hx : (WittVector.truncate (p := p) (n := n) (R := k)) ⁻¹'
        ({WittVector.truncate n x} : Set _) ∈ 𝓝 x :=
      ((htr_cont n).isOpen_preimage _ (isOpen_discrete _)).mem_nhds rfl
    have hy : (WittVector.truncate (p := p) (n := n) (R := k)) ⁻¹'
        ({WittVector.truncate n y} : Set _) ∈ 𝓝 y :=
      ((htr_cont n).isOpen_preimage _ (isOpen_discrete _)).mem_nhds rfl
    refine ⟨_, hx, _, hy, Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    exact htr_ne ((mem_singleton_iff.mp (mem_preimage.mp hzx)).symm.trans
      (mem_singleton_iff.mp (mem_preimage.mp hzy)))
  have hcomp : CompleteSpace W := by
    rw [completeSpace_iff_isComplete_univ]; intro F hFC _
    have hstep : ∀ n : ℕ, ∃ x : W, ∀ᶠ w in F, w - x ∈ I ^ n := fun n => by
      have hmemU : { q : W × W | q.2 - q.1 ∈ I ^ n } ∈ 𝓤 W := by
        rw [uniformity_eq_comap_nhds_zero W]
        exact Filter.preimage_mem_comap ((hI_open n).mem_nhds (I ^ n).zero_mem)
      obtain ⟨t, htF, htt⟩ := (cauchy_iff.mp hFC).2 _ hmemU
      obtain ⟨w₀, hw₀⟩ := hFC.1.nonempty_of_mem htF
      refine ⟨w₀, Filter.mem_of_superset htF fun w hw => ?_⟩
      simpa using @htt (w₀, w) ⟨hw₀, hw⟩
    let a : ℕ → W := fun n => Classical.choose (hstep n)
    have ha_mem : ∀ n : ℕ, ∀ᶠ w in F, w - a n ∈ I ^ n := fun n => Classical.choose_spec (hstep n)
    have ha_cauchy : ∀ {m n : ℕ}, m ≤ n → a m ≡ a n [SMOD (I ^ m • (⊤ : Ideal W))] := fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have hboth : ∀ᶠ w in F, (w - a m ∈ I ^ m) ∧ (w - a n ∈ I ^ m) :=
        (ha_mem m).and ((ha_mem n).mono fun _ hw => Ideal.pow_le_pow_right hmn hw)
      obtain ⟨w, hwm, hwn⟩ := hFC.1.nonempty_of_mem hboth
      rw [show a m - a n = (w - a n) - (w - a m) by ring]; exact (I ^ m).sub_mem hwn hwm
    obtain ⟨L, hL⟩ := hI_comp.toIsPrecomplete.prec ha_cauchy
    refine ⟨L, mem_univ L, ?_⟩
    change Filter.Tendsto id F (𝓝 L)
    rw [Filter.tendsto_iff_forall_eventually_mem]; intro U hU
    have hU' : ∀ᶠ u in 𝓝 (0 : W), L + u ∈ U :=
      (continuous_const.add continuous_id).continuousAt (by simp; exact hU)
    obtain ⟨n, _, hn⟩ := (I.hasBasis_nhds_zero_adic).eventually_iff.mp hU'
    have hLn : L - a n ∈ I ^ n := by
      have h1 : a n - L ∈ I ^ n := by
        have h := SModEq.sub_mem.mp (hL n); rwa [smul_eq_mul, Ideal.mul_top] at h
      rw [show L - a n = -(a n - L) by ring]; exact (I ^ n).neg_mem h1
    filter_upwards [ha_mem n] with w hw
    have hwL : w - L ∈ I ^ n := by
      rw [show w - L = (w - a n) - (L - a n) by ring]; exact (I ^ n).sub_mem hw hLn
    exact add_sub_cancel L w ▸ hn hwL
  have heval : PowerSeries.HasEval (p : W) :=
    WithIdeal.isTopologicallyNilpotent_of_mem (Ideal.subset_span (Set.mem_singleton (p : W)))
  exact ⟨ht2, hcomp, heval⟩

/-- Evaluation `MvPowerSeries (Fin 1) W →+* W` sending `C r ↦ r` and `X 0 ↦ maximalIdeal W`
is a local ring homomorphism. -/
theorem isLocalHom_disc_eval_at_p
    {W : Type*} [CommRing W] [IsLocalRing W] (evM : MvPowerSeries (Fin 1) W →+* W)
    (hevC : ∀ r : W, evM (MvPowerSeries.C r) = r)
    (hevX : evM (MvPowerSeries.X 0) ∈ maximalIdeal W) :
    IsLocalHom evM := by
  refine ⟨fun f hf => ?_⟩
  by_contra hnot
  have hc0 : MvPowerSeries.constantCoeff f ∈ maximalIdeal W := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hnot (MvPowerSeries.isUnit_iff_constantCoeff.mpr hu)
  have hf_c : evM f = evM (MvPowerSeries.C (MvPowerSeries.constantCoeff f)) +
      evM (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) := by
    rw [← map_add, add_sub_cancel]
  have hdiff_mem : f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈
      Ideal.span (Set.range (MvPowerSeries.X (σ := Fin 1) (R := W))) := by
    rw [← ker_constantCoeff_eq_span_X W 1, RingHom.mem_ker, map_sub, sub_eq_zero]; rfl
  have hev_diff : evM (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) ∈ maximalIdeal W := by
    have hle : Ideal.span (Set.range (MvPowerSeries.X (σ := Fin 1) (R := W))) ≤
        (maximalIdeal W).comap evM := by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exact hevX
    exact hle hdiff_mem
  exact (IsLocalRing.mem_maximalIdeal _).mp (hf_c ▸ (maximalIdeal W).add_mem (hevC _ ▸ hc0) hev_diff) hf

/-- **Unconditional 1D formal disc evaluation at `z = p`** (`main.tex` ll. 1054–1058). -/
theorem disc_eval_deep_witt_point
    {X : Scheme.{0}} {z : X}
    [UniformSpace (WittVector p k)] [IsUniformAddGroup (WittVector p k)]
    [IsTopologicalRing (WittVector p k)] [IsLinearTopology (WittVector p k) (WittVector p k)]
    [T2Space (WittVector p k)] [CompleteSpace (WittVector p k)]
    (hp_eval : PowerSeries.HasEval (p : WittVector p k))
    (F : X ⟶ X) (Φ : X.Os z →+* X.Os z) [IsLocalHom Φ]
    (hΦ : Sp.map Φ ≫ germ z = germ z ≫ F)
    (lam₀ : X.Os z →+* MvPowerSeries (Fin 1) (WittVector p k)) [IsLocalHom lam₀]
    (lamj : ℕ → (X.Os z →+* MvPowerSeries (Fin 1) (WittVector p k)))
    (hlamj_loc : ∀ j : ℕ, 1 ≤ j → IsLocalHom (lamj j))
    (hlift : ∀ j : ℕ, 1 ≤ j → (lamj j).comp (Φ ^ j) = lam₀)
    (g : X.Os z) (h b : ℕ) (u : MvPowerSeries (Fin 1) (WittVector p k)) (hu : IsUnit u)
    (himg : lam₀ g = (MvPowerSeries.C (p : WittVector p k)) ^ h * (MvPowerSeries.X 0) ^ b * u) :
    let W := WittVector p k
    let ev : PowerSeries W →+* W :=
      PowerSeries.eval₂Hom (φ := RingHom.id W) continuous_id hp_eval
    let evM : MvPowerSeries (Fin 1) W →+* W :=
      ev.comp (DML.FormalDisc.mvPowerSeriesFinOneEquiv W).toRingHom
    let y₀ : Sp W ⟶ X := Sp.map (evM.comp lam₀) ≫ germ z
    (∀ j : ℕ, 1 ≤ j → ∃ yj : Sp W ⟶ X,
      yj (closedPoint W) = z ∧ yj ≫ morphismIterate F j = y₀) ∧
    (evM.comp lam₀) g = (p : W) ^ (h + b) * evM u ∧
    (evM.comp lam₀) g ≠ 0 := by
  intro W ev evM y₀
  have hevC : ∀ r : W, ev (PowerSeries.C r) = r := fun r =>
    (congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id W) continuous_id hp_eval)
      (PowerSeries.C r)).trans (PowerSeries.eval₂_C (RingHom.id W) (p : W) r)
  have hevX : ev PowerSeries.X = (p : W) :=
    (congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id W) continuous_id hp_eval)
      PowerSeries.X).trans (PowerSeries.eval₂_X (RingHom.id W) (p : W))
  have hevM_C : ∀ r : W, evM (MvPowerSeries.C r) = r := fun r => by
    have h1 : (DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.C r) = PowerSeries.C r :=
      MvPowerSeries.rename_C (fun _ : Fin 1 => ()) r
    change ev ((DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.C r)) = r
    rw [h1, hevC]
  have hevM_X : evM (MvPowerSeries.X 0) = (p : W) := by
    have h1 : (DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.X 0) = PowerSeries.X := by
      simp [DML.FormalDisc.mvPowerSeriesFinOneEquiv, MvPowerSeries.rename_X]; rfl
    change ev ((DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.X 0)) = (p : W)
    rw [h1, hevX]
  have hevM_loc : IsLocalHom evM := isLocalHom_disc_eval_at_p evM hevM_C (by
    rw [hevM_X, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)]
    exact Ideal.subset_span (Set.mem_singleton (p : W)))
  have hres := DML.FormalDisc.disc_eval_mv_boundary_ne_zero (S := W) Φ ev (p : W) (p : W)
    hevC hevX lam₀ lamj hlift g h b u hu himg
    (mem_nonZeroDivisors_of_ne_zero (WittVector.irreducible p).ne_zero)
    (mem_nonZeroDivisors_of_ne_zero (WittVector.irreducible p).ne_zero)
  have hcenter : ∀ (ψ : X.Os z →+* MvPowerSeries (Fin 1) W), IsLocalHom ψ →
      (Sp.map (evM.comp ψ) ≫ germ z) (closedPoint W) = z := fun ψ hψ => by
    change germ z (Sp.map (evM.comp ψ) (closedPoint W)) = z
    have hloc : IsLocalHom (evM.comp ψ) := RingHom.isLocalHom_comp _ _
    have hcl : Sp.map (evM.comp ψ) (closedPoint W) = closedPoint (X.Os z) :=
      PrimeSpectrum.ext (comap_maximalIdeal_eq_of_isLocalHom' (evM.comp ψ))
    rw [hcl, germ_closed]
  refine ⟨fun j hj => ?_, ?_, hres.2.2.2⟩
  · refine ⟨Sp.map (evM.comp (lamj j)) ≫ germ z, hcenter (lamj j) (hlamj_loc j hj), ?_⟩
    rw [Category.assoc, ← DML.Stalk.iterate_stalk F Φ hΦ j, ← Category.assoc, ← Sp.map_comp, hres.1 j hj]
  · have hev_g := hres.2.2.1; rw [hev_g, ← pow_add]

/-- **Fully self-contained unconditional 1D formal disc evaluation at `z = p`** (instantiating
`disc_eval_deep_witt_point` with the `(p)`-adic topology on `W(k)`). -/
theorem disc_eval_deep_witt_point_witt
    {X : Scheme.{0}} {z : X}
    (F : X ⟶ X) (Φ : X.Os z →+* X.Os z) [IsLocalHom Φ]
    (hΦ : Sp.map Φ ≫ germ z = germ z ≫ F)
    (lam₀ : X.Os z →+* MvPowerSeries (Fin 1) (WittVector p k)) [IsLocalHom lam₀]
    (lamj : ℕ → (X.Os z →+* MvPowerSeries (Fin 1) (WittVector p k)))
    (hlamj_loc : ∀ j : ℕ, 1 ≤ j → IsLocalHom (lamj j))
    (hlift : ∀ j : ℕ, 1 ≤ j → (lamj j).comp (Φ ^ j) = lam₀)
    (g : X.Os z) (h b : ℕ) (u : MvPowerSeries (Fin 1) (WittVector p k)) (hu : IsUnit u)
    (himg : lam₀ g = (MvPowerSeries.C (p : WittVector p k)) ^ h * (MvPowerSeries.X 0) ^ b * u) :
    let W := WittVector p k
    ∃ (evM : MvPowerSeries (Fin 1) W →+* W),
      (∀ r : W, evM (MvPowerSeries.C r) = r) ∧
      evM (MvPowerSeries.X 0) = (p : W) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ yj : Sp W ⟶ X,
        yj (closedPoint W) = z ∧ yj ≫ morphismIterate F j = Sp.map (evM.comp lam₀) ≫ germ z) ∧
      evM (lam₀ g) = (p : W) ^ (h + b) * evM u ∧
      evM (lam₀ g) ≠ 0 := by
  let W := WittVector p k
  let I : Ideal W := Ideal.span {(p : W)}
  let : WithIdeal W := ⟨I⟩
  obtain ⟨ht2, hcomp, heval⟩ := witt_adic_t2_complete_hasEval (p := p) (k := k)
  have : T2Space W := ht2
  have : CompleteSpace W := hcomp
  let ev : PowerSeries W →+* W := PowerSeries.eval₂Hom (φ := RingHom.id W) continuous_id heval
  let evM : MvPowerSeries (Fin 1) W →+* W :=
    ev.comp (DML.FormalDisc.mvPowerSeriesFinOneEquiv W).toRingHom
  obtain ⟨hpre, hev_g, hne⟩ :=
    disc_eval_deep_witt_point heval F Φ hΦ lam₀ lamj hlamj_loc hlift g h b u hu himg
  refine ⟨evM, ?_, ?_, hpre, hev_g, hne⟩
  · intro r
    have h1 : (DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.C r) = PowerSeries.C r :=
      MvPowerSeries.rename_C (fun _ : Fin 1 => ()) r
    change ev ((DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.C r)) = r
    rw [h1]
    exact (congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id W) continuous_id heval)
      (PowerSeries.C r)).trans (PowerSeries.eval₂_C (RingHom.id W) (p : W) r)
  · have h1 : (DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.X 0) = PowerSeries.X := by
      simp [DML.FormalDisc.mvPowerSeriesFinOneEquiv, MvPowerSeries.rename_X]; rfl
    change ev ((DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.X 0)) = (p : W)
    rw [h1]
    exact (congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id W) continuous_id heval)
      PowerSeries.X).trans (PowerSeries.eval₂_X (RingHom.id W) (p : W))

end DiscEvalPoint

/-! ### Part 2: Unconditional construction of the `N`-dimensional formal ball (`eq:ball`) -/

section FormalBallConstruction

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

private lemma polynomial_eval_sub_mem_span {A : Type*} [CommRing A] (P : Polynomial A) (u v : A) :
    P.eval u - P.eval v ∈ Ideal.span {u - v} := by
  let g : Polynomial A := P.comp (Polynomial.X + Polynomial.C v)
  have h0 : g.coeff 0 = P.eval v := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [g, Polynomial.eval_comp]
  have h1 := congrArg (Polynomial.comp · (Polynomial.X - Polynomial.C v)) (Polynomial.X_mul_divX_add g)
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp, h0] at h1
  have hgP : g.comp (Polynomial.X - Polynomial.C v) = P := by
    dsimp only [g]
    rw [Polynomial.comp_assoc]
    have hlin : (Polynomial.X + Polynomial.C v).comp (Polynomial.X - Polynomial.C v) = Polynomial.X := by
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      ring
    rw [hlin, Polynomial.comp_X]
  rw [hgP] at h1
  have hev := congrArg (Polynomial.eval u) h1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hev
  rw [← hev, show (u - v) * (g.divX.comp (Polynomial.X - Polynomial.C v)).eval u + P.eval v -
      P.eval v = (u - v) * (g.divX.comp (Polynomial.X - Polynomial.C v)).eval u by ring]
  exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩

/-- **Unconditional Henselian lifting for monic polynomials over `MvPowerSeries (Fin N) R`**:
if `f ∈ A[X]`, `f.eval a₀ ∈ J := Ideal.span (Set.range MvPowerSeries.X)`, and
`IsUnit (f.derivative.eval a₀)`, then `f` has a root `a ∈ A` with `a - a₀ ∈ J`. -/
theorem mvPowerSeries_henselian_monic_X {R : Type*} [CommRing R] (N : ℕ)
    (f : Polynomial (MvPowerSeries (Fin N) R)) (a₀ : MvPowerSeries (Fin N) R)
    (ha₀ : f.eval a₀ ∈ Ideal.span (Set.range (MvPowerSeries.X (σ := Fin N) (R := R))))
    (hu : IsUnit (f.derivative.eval a₀)) :
    ∃ a : MvPowerSeries (Fin N) R,
      f.eval a = 0 ∧ a - a₀ ∈ Ideal.span (Set.range (MvPowerSeries.X (σ := Fin N) (R := R))) := by
  let A := MvPowerSeries (Fin N) R
  let J : Ideal A := Ideal.span (Set.range (MvPowerSeries.X (σ := Fin N) (R := R)))
  have hstep_quad : ∀ (x δ : A),
      f.eval (x - δ) = f.eval x - δ * f.derivative.eval x +
        δ ^ 2 * ((f.comp (Polynomial.X + Polynomial.C x)).divX.divX.eval (-δ)) := by
    intro x δ
    let g : Polynomial A := f.comp (Polynomial.X + Polynomial.C x)
    have hg_div := Polynomial.X_mul_divX_add g
    have hg2_div := Polynomial.X_mul_divX_add g.divX
    have hg_eval : ∀ z : A, g.eval z = f.eval (z + x) := fun z => by simp [g, Polynomial.eval_comp]
    have hg_c0 : g.coeff 0 = f.eval x := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hg_eval, zero_add]
    have hg_d0 : g.divX.coeff 0 = f.derivative.eval x := by
      rw [Polynomial.coeff_divX, show g.coeff (0 + 1) = g.derivative.coeff 0 from by
        rw [Polynomial.coeff_derivative]; ring]
      rw [Polynomial.coeff_zero_eq_eval_zero]
      rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
        Polynomial.eval_add, Polynomial.eval_one, one_mul, Polynomial.eval_X, Polynomial.eval_C,
        zero_add]
    have h1 := congrArg (Polynomial.eval (-δ)) hg_div
    have h2 := congrArg (Polynomial.eval (-δ)) hg2_div
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      hg_eval, hg_c0, hg_d0] at h1 h2
    have h1' : -δ * g.divX.eval (-δ) + f.eval x = f.eval (x - δ) := by
      simpa [show -δ + x = x - δ from by ring] using h1
    have h2' : -δ * g.divX.divX.eval (-δ) + f.derivative.eval x = g.divX.eval (-δ) := h2
    linear_combination -h1' + δ * h2'
  obtain ⟨v, hv⟩ := hu
  let y : ℕ → A := Nat.rec a₀ (fun _ prev => prev - f.eval prev * (↑v⁻¹ : A))
  have hy_J : ∀ n : ℕ, f.eval (y n) ∈ J ^ (n + 1) ∧ y n - a₀ ∈ J := by
    intro n
    induction n with
    | zero => exact ⟨by change f.eval a₀ ∈ J ^ 1; rwa [pow_one], by simp [y]⟩
    | succ n ih =>
      have hsub : y (n + 1) - a₀ ∈ J := by
        change (y n - f.eval (y n) * (↑v⁻¹ : A)) - a₀ ∈ J
        rw [show (y n - f.eval (y n) * (↑v⁻¹ : A)) - a₀ = (y n - a₀) - f.eval (y n) * (↑v⁻¹ : A) by ring]
        have hJ1 : f.eval (y n) ∈ J := by
          rw [← pow_one J]; exact Ideal.pow_le_pow_right (Nat.succ_pos n) ih.1
        exact J.sub_mem ih.2 (J.mul_mem_right _ hJ1)
      refine ⟨?_, hsub⟩
      let ε : A := f.eval (y n) * (↑v⁻¹ : A)
      have hyn1 : y (n + 1) = y n - ε := rfl
      rw [hyn1, hstep_quad]
      have hd_mem : f.derivative.eval (y n) - (↑v : A) ∈ J := by
        have h1 := polynomial_eval_sub_mem_span f.derivative (y n) a₀
        rw [← hv, Ideal.mem_span_singleton] at h1
        obtain ⟨q, hq⟩ := h1
        rw [hq]; exact J.mul_mem_right q ih.2
      have hε_Jn : ε ∈ J ^ (n + 1) := (J ^ (n + 1)).mul_mem_right _ ih.1
      have hterm1 : -(ε * (f.derivative.eval (y n) - (↑v : A))) ∈ J ^ (n + 2) := by
        rw [Ideal.neg_mem_iff, pow_succ]
        exact Ideal.mul_mem_mul hε_Jn hd_mem
      have hterm2 : ε ^ 2 * ((f.comp (Polynomial.X + Polynomial.C (y n))).divX.divX.eval (-ε)) ∈
          J ^ (n + 2) := by
        have hsq : ε ^ 2 ∈ J ^ (n + 2) := by
          rw [sq]
          have hle : J ^ ((n + 1) + (n + 1)) ≤ J ^ (n + 2) :=
            Ideal.pow_le_pow_right (show n + 2 ≤ (n + 1) + (n + 1) by omega)
          exact hle (by rw [pow_add]; exact Ideal.mul_mem_mul hε_Jn hε_Jn)
        exact (J ^ (n + 2)).mul_mem_right _ hsq
      have hlin : f.eval (y n) - ε * f.derivative.eval (y n) =
          -(ε * (f.derivative.eval (y n) - (↑v : A))) := by
        have hvv : (↑v⁻¹ : A) * (↑v : A) = 1 := Units.inv_mul v
        dsimp only [ε]
        simp only [mul_sub, mul_assoc, hvv, mul_one]
        ring
      rw [hlin]; exact (J ^ (n + 2)).add_mem hterm1 hterm2
  have hy_cauchy : ∀ {m n : ℕ}, m ≤ n → y m ≡ y n [SMOD (J ^ m • (⊤ : Ideal A))] := by
    intro m n hmn; rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hstep : ∀ k : ℕ, y k - y (k + 1) ∈ J ^ (k + 1) := fun k => by
      change y k - (y k - f.eval (y k) * (↑v⁻¹ : A)) ∈ J ^ (k + 1)
      rw [sub_sub_cancel]; exact (J ^ (k + 1)).mul_mem_right _ (hy_J k).1
    have hmono : ∀ a b : ℕ, a ≤ b → y a - y b ∈ J ^ a := fun a b hab => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show a + (d + 1) = (a + d) + 1 by omega,
          show y a - y (a + d + 1) = (y a - y (a + d)) + (y (a + d) - y (a + d + 1)) by ring]
        exact (J ^ a).add_mem (ih (Nat.le_add_right a d))
          (Ideal.pow_le_pow_right (show a ≤ a + d + 1 by omega) (hstep (a + d)))
    exact hmono m n hmn
  obtain ⟨a_lim, ha_lim⟩ := (inferInstance : IsPrecomplete J A).prec hy_cauchy
  have hf_eval_zero : f.eval a_lim = 0 := by
    refine (inferInstance : IsHausdorff J A).haus (f.eval a_lim) fun n => ?_
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero]
    have hdiff_mem : a_lim - y n ∈ J ^ n := by
      have h1 : y n - a_lim ∈ J ^ n := by
        have h := SModEq.sub_mem.mp (ha_lim n); rwa [smul_eq_mul, Ideal.mul_top] at h
      rw [show a_lim - y n = -(y n - a_lim) by ring]; exact (J ^ n).neg_mem h1
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (polynomial_eval_sub_mem_span f a_lim (y n))
    rw [show f.eval a_lim = (a_lim - y n) * q + f.eval (y n) by linear_combination hq]
    exact (J ^ n).add_mem ((J ^ n).mul_mem_right _ hdiff_mem)
      (Ideal.pow_le_pow_right (Nat.le_succ n) (hy_J n).1)
  refine ⟨a_lim, hf_eval_zero, ?_⟩
  have h1 : y 1 - a_lim ∈ J := by
    have h := SModEq.sub_mem.mp (ha_lim 1); rwa [pow_one, smul_eq_mul, Ideal.mul_top] at h
  have hsum : a_lim - a₀ = -(y 1 - a_lim) + (y 1 - a₀) := by ring
  rw [hsum]; exact J.add_mem (J.neg_mem h1) (hy_J 1).2

private theorem mvPolynomial_eval₂Hom_mvPowerSeries_monomial {W : Type*} [CommRing W] {N : ℕ}
    (b : Fin N →₀ ℕ) (r : W) :
    MvPolynomial.eval₂Hom (MvPowerSeries.C (σ := Fin N)) (MvPowerSeries.X (σ := Fin N))
      (MvPolynomial.monomial b r) =
    MvPowerSeries.monomial (R := W) b r := by
  rw [MvPolynomial.eval₂Hom_monomial, MvPowerSeries.monomial_eq']

omit [Finite k] in
/-- **Unconditional `N`-dimensional formal ball construction (`eq:ball`, `main.tex` ll. 953–972)**:
given a standard-étale presentation `S ≃ₐ[P] AdjoinRoot g` over `P = MvPolynomial (Fin N) (WittVector p k)`,
an initial approximation `a₀ : W` with `constantCoeff (g.eval (C a₀)) = 0` and
`IsUnit (constantCoeff (g.derivative.eval (C a₀)))`, constructs an injective ring homomorphism
`λ : S →+* MvPowerSeries (Fin N) (WittVector p k)` sending `C w ↦ C w` and `X i ↦ X i`. -/
theorem formal_ball_from_standard_etale (N : ℕ)
    {S : Type} [CommRing S] [IsDomain S]
    [Algebra (MvPolynomial (Fin N) (WittVector p k)) S]
    [Algebra.QuasiFinite (MvPolynomial (Fin N) (WittVector p k)) S]
    (g : Polynomial (MvPolynomial (Fin N) (WittVector p k)))
    (eS : S ≃ₐ[MvPolynomial (Fin N) (WittVector p k)] AdjoinRoot g)
    (a₀ : WittVector p k)
    (ha₀_g : MvPowerSeries.constantCoeff
      ((g.map (MvPolynomial.eval₂Hom MvPowerSeries.C MvPowerSeries.X)).eval (MvPowerSeries.C a₀)) = 0)
    (hu_deriv : IsUnit (MvPowerSeries.constantCoeff
      ((g.map (MvPolynomial.eval₂Hom MvPowerSeries.C MvPowerSeries.X)).derivative.eval
        (MvPowerSeries.C a₀)))) :
    let W := WittVector p k
    let A := MvPowerSeries (Fin N) W
    ∃ lam : S →+* A,
      Function.Injective lam ∧
      (∀ w : W, lam (algebraMap (MvPolynomial (Fin N) W) S (MvPolynomial.C w)) = MvPowerSeries.C w) ∧
      (∀ i : Fin N, lam (algebraMap (MvPolynomial (Fin N) W) S (MvPolynomial.X i)) = MvPowerSeries.X i) := by
  classical
  let W := WittVector p k
  let P := MvPolynomial (Fin N) W
  let A := MvPowerSeries (Fin N) W
  let φP : P →+* A := MvPolynomial.eval₂Hom MvPowerSeries.C MvPowerSeries.X
  let gA : Polynomial A := g.map φP
  have hgA_mem : gA.eval (MvPowerSeries.C a₀) ∈
      Ideal.span (Set.range (MvPowerSeries.X (σ := Fin N) (R := W))) := by
    rw [← ker_constantCoeff_eq_span_X W N]; exact ha₀_g
  obtain ⟨a_root, ha_root0, _⟩ := mvPowerSeries_henselian_monic_X N gA (MvPowerSeries.C a₀)
    hgA_mem (MvPowerSeries.isUnit_iff_constantCoeff.mpr hu_deriv)
  have hgar : Polynomial.eval₂ φP a_root g = 0 := by
    rw [← Polynomial.eval_map]; exact ha_root0
  let toAR : S →+* AdjoinRoot g := eS.toRingHom
  let evAR : AdjoinRoot g →+* A := AdjoinRoot.lift φP a_root hgar
  let lam : S →+* A := evAR.comp toAR
  have hφP_inj : Function.Injective φP := by
    intro a b hab
    have hsum : φP (a - b) = 0 := by rw [map_sub, hab, sub_self]
    rw [← sub_eq_zero]; apply MvPolynomial.ext; intro d
    have hsum2 : φP (a - b) = ∑ c ∈ (a - b).support, φP (MvPolynomial.monomial c ((a - b).coeff c)) := by
      conv_lhs => rw [MvPolynomial.as_sum (a - b)]
      rw [map_sum]
    rw [hsum2] at hsum
    have hc := congrArg (MvPowerSeries.coeff d) hsum
    rw [MvPowerSeries.coeff_zero, map_sum] at hc
    rw [Finset.sum_eq_single d] at hc
    · rw [mvPolynomial_eval₂Hom_mvPowerSeries_monomial (W := W) d ((a - b).coeff d),
        MvPowerSeries.coeff_monomial_same] at hc
      exact hc
    · intro b' _ hb'
      rw [mvPolynomial_eval₂Hom_mvPowerSeries_monomial (W := W) b' ((a - b).coeff b'),
        MvPowerSeries.coeff_monomial_ne (Ne.symm hb')]
    · intro hnot
      have h0 : MvPolynomial.coeff d (a - b) = 0 := MvPolynomial.notMem_support_iff.mp hnot
      rw [h0, map_zero]
      exact MvPowerSeries.coeff_zero d
  have hdeg_pos : 0 < gA.natDegree := by
    have hderiv_ne : gA.derivative ≠ 0 := by
      intro h0
      have hcu : IsUnit (MvPowerSeries.constantCoeff (gA.derivative.eval (MvPowerSeries.C a₀))) := hu_deriv
      rw [h0, Polynomial.eval_zero, map_zero] at hcu
      exact (not_isUnit_zero (M₀ := W)) hcu
    by_contra h0
    have hC : gA = Polynomial.C (gA.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
    rw [hC, Polynomial.derivative_C] at hderiv_ne
    exact hderiv_ne rfl
  have halg_inj : Function.Injective (algebraMap P S) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    have hmk : AdjoinRoot.mk g (Polynomial.C x) = 0 := by
      have hcomm : eS (algebraMap P S x) = AdjoinRoot.mk g (Polynomial.C x) := eS.commutes x
      rw [← hcomm, hx, map_zero]
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hmk
    by_contra hx0
    have hmap := congrArg (Polynomial.map φP) hq
    rw [Polynomial.map_mul, Polynomial.map_C] at hmap
    have hCx0 : (Polynomial.C (φP x) : Polynomial A) ≠ 0 := by
      intro h0
      have h1 : (Polynomial.C (φP x) : Polynomial A).coeff 0 = (0 : Polynomial A).coeff 0 :=
        congrArg (fun p => p.coeff 0) h0
      rw [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h1
      exact hx0 (hφP_inj (h1.trans (map_zero φP).symm))
    have hle : gA.natDegree ≤ (Polynomial.C (φP x) : Polynomial A).natDegree := by
      have hdvd : gA ∣ Polynomial.C (φP x) := ⟨q.map φP, hmap⟩
      exact Polynomial.natDegree_le_of_dvd hdvd hCx0
    rw [Polynomial.natDegree_C] at hle
    omega
  have hlam_inj : Function.Injective lam := by
    rw [RingHom.injective_iff_ker_eq_bot]; symm
    have hker_bot : (⊥ : Ideal S).under P = (⊥ : Ideal P) := by
      change RingHom.ker (algebraMap P S) = ⊥
      exact (RingHom.injective_iff_ker_eq_bot (algebraMap P S)).mp halg_inj
    have hQprime : (RingHom.ker lam).IsPrime := by
      rw [Ideal.isPrime_iff]
      refine ⟨?_, fun {a b} hab => ?_⟩
      · intro h
        have h1 : (1 : S) ∈ RingHom.ker lam := h ▸ Submodule.mem_top
        simp [lam] at h1
      · rw [RingHom.mem_ker, map_mul] at hab
        rcases NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero hab with ha | hb
        · left; exact ha
        · right; exact hb
    refine Algebra.QuasiFinite.eq_of_le_of_under_eq (R := P) (⊥ : Ideal S) (RingHom.ker lam) bot_le ?_
    refine le_antisymm (Ideal.comap_mono bot_le) fun a ha => ?_
    have ha0 : lam (algebraMap P S a) = 0 := ha
    have hcomm : lam (algebraMap P S a) = φP a := by
      change AdjoinRoot.lift φP a_root hgar (eS (algebraMap P S a)) = φP a
      rw [eS.commutes]; exact AdjoinRoot.lift_of (h := hgar)
    have hφa0 : φP a = 0 := hcomm ▸ ha0
    rw [hφP_inj (hφa0.trans (map_zero φP).symm)]
    exact Ideal.zero_mem _
  refine ⟨lam, hlam_inj, fun w => ?_, fun i => ?_⟩
  · have hC : eS (algebraMap P S (MvPolynomial.C w)) = AdjoinRoot.of g (MvPolynomial.C w) :=
      eS.commutes (MvPolynomial.C w)
    change AdjoinRoot.lift φP a_root hgar (eS (algebraMap P S (MvPolynomial.C w))) = MvPowerSeries.C w
    rw [hC, AdjoinRoot.lift_of (i := φP) (a := a_root) (h := hgar)]
    exact MvPolynomial.eval₂Hom_C (σ := Fin N) (R := WittVector p k) MvPowerSeries.C MvPowerSeries.X w
  · have hX : eS (algebraMap P S (MvPolynomial.X i)) = AdjoinRoot.of g (MvPolynomial.X i) :=
      eS.commutes (MvPolynomial.X i)
    change AdjoinRoot.lift φP a_root hgar (eS (algebraMap P S (MvPolynomial.X i))) = MvPowerSeries.X i
    rw [hX, AdjoinRoot.lift_of (i := φP) (a := a_root) (h := hgar)]
    exact MvPolynomial.eval₂Hom_X' (σ := Fin N) (R := WittVector p k) MvPowerSeries.C MvPowerSeries.X i

end FormalBallConstruction

end DML.CurveTargets
