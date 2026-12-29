import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Vanishing
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Sections
import OAI.NumberTheory.Transcendence.Geo.An.HolSheaf
import OAI.NumberTheory.Transcendence.Geo.Analytic.DbarLocal
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCR
import OAI.NumberTheory.Transcendence.Geo.Analytic.HolChart
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSoft
import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
import OAI.NumberTheory.Transcendence.Geo.TopSite.Acyclic
import OAI.NumberTheory.Transcendence.Geo.TopSite.Compute
import OAI.NumberTheory.Transcendence.Geo.Topos.AbShift
import OAI.NumberTheory.Transcendence.Geo.Topos.AssocCx
import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
import OAI.NumberTheory.Transcendence.Geo.QC.GAGAProof
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Frame
import OAI.NumberTheory.Vojta.Geometry.Numerical.HyperplaneSections
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC

/-!
# Analytic Kodaira Vanishing for `H¹(X, B⁻¹)`

1. Constructs the `(0, q)`-twisted Dolbeault resolution `DolbCx` of a holomorphic line bundle
   `L` on a compact complex manifold `Y` (as a soft `CxSh (TopSite Y)`), identifying
   `L.toMod.H 1` with the global Dolbeault `H¹`.
2. On a compact complex surface `Y` (`∀ x, cdim x = 2`) with a positive setting
   `t : Setting (frames B)`, proves that every `∂̄`-closed `(0, 1)`-form with values in
   `frames (1 / B)` is `∂̄`-exact, deducing `Subsingleton ((1 / B).toMod.H 1)`.
3. Descends from `ℂ` to arbitrary `[Field K] [CharZero K]` for smooth projective surfaces.
-/

@[expose] public noncomputable section

namespace DML.KodairaHOneVanish

open CategoryTheory Opposite TopologicalSpace Filter Topology Set Function
open OAI.NumberTheory.Transcendence
open Analytic Analytic.Kahler Analytic.Form PeriodRelations.Kodaira PeriodRelations.Picard
open Wirtinger

/-! ### Part 1: Pure `(n, 0)`-forms and chartwise `∂̄`-closedness -/

section LocalDolbeault

/-- The unique subset of `Fin (finrank ℂ (Cn n)) ×ₗ Bool` with all `n` holomorphic (`false`)
indices and no antiholomorphic (`true`) indices. -/
def topF (n : ℕ) : Finset (Fin (Module.finrank ℂ (Cn n)) ×ₗ Bool) :=
  Finset.univ.image (fun i : Fin (Module.finrank ℂ (Cn n)) => toLex (i, false))

lemma mem_topF_iff {n : ℕ} {k : Fin (Module.finrank ℂ (Cn n)) ×ₗ Bool} :
    k ∈ topF n ↔ (ofLex k).2 = false := by
  simp only [topF, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; rfl
  · intro h
    refine ⟨(ofLex k).1, ofLex.injective (Prod.ext rfl ?_)⟩
    exact h.symm

lemma finrank_cn (n : ℕ) : Module.finrank ℂ (Cn n) = n := by
  simp [Cn]

lemma count_topF_false (n : ℕ) : Ext.count (topF n) false = n := by
  have h : (topF n).filter (fun k => (ofLex k).2 = false) = topF n := by
    ext k; simp [mem_topF_iff]
  have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ (Cn n)) => toLex (i, false)) :=
    fun i j hij => congrArg Prod.fst (ofLex.injective hij)
  rw [Ext.count, h, topF, Finset.card_image_of_injective _ hinj, Finset.card_fin, finrank_cn]

lemma count_topF_true (n : ℕ) : Ext.count (topF n) true = 0 := by
  have h : (topF n).filter (fun k => (ofLex k).2 = true) = ∅ := by
    ext k; simp [mem_topF_iff]
  rw [Ext.count, h, Finset.card_empty]

lemma eq_topF_of_count {n : ℕ} {s : Finset (Fin (Module.finrank ℂ (Cn n)) ×ₗ Bool)}
    (hf : Ext.count s false = n) (ht : Ext.count s true = 0) : s = topF n := by
  have hsub : s ⊆ topF n := by
    intro k hk
    rw [mem_topF_iff]
    by_contra hne
    have ht' : k ∈ s.filter (fun j => (ofLex j).2 = true) := by
      rw [Finset.mem_filter]; exact ⟨hk, Bool.eq_true_of_not_eq_false hne⟩
    have hpos : 0 < Ext.count s true := Finset.card_pos.mpr ⟨k, ht'⟩
    omega
  have hcard : s.card = (topF n).card := by
    have hsum := Ext.count_add_count s
    have hsum_top := Ext.count_add_count (topF n)
    rw [hf, ht, add_zero] at hsum
    rw [count_topF_false, count_topF_true, add_zero] at hsum_top
    omega
  exact Finset.eq_of_subset_of_card_le hsub hcard.ge

lemma dzBasis_topF_ne_zero (n : ℕ) :
    Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n) ≠ 0 :=
  (Ext.dzBasis (Module.finBasis ℂ (Cn n))).ne_zero (topF n)

lemma hasType_dzBasis_topF (n : ℕ) :
    (Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n)).HasType n 0 := by
  have hf : (Ext.count (topF n) false : ℤ) = n := by exact_mod_cast count_topF_false n
  have ht : (Ext.count (topF n) true : ℤ) = 0 := by exact_mod_cast count_topF_true n
  rw [← hf, ← ht]
  exact Ext.hasType_basis (Module.finBasis ℂ (Cn n)) (topF n)

lemma eq_smul_dzBasis_topF_of_hasType {n : ℕ} {v : Ext (Cn n)} (hv : v.HasType n 0) :
    v = (Ext.dzBasis (Module.finBasis ℂ (Cn n))).repr v (topF n) •
      Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n) := by
  let b := Module.finBasis ℂ (Cn n)
  conv_lhs => rw [← (Ext.dzBasis b).sum_repr v]
  rw [Finset.sum_eq_single (topF n)]
  · intro s _ hs
    have h0 : (Ext.dzBasis b).repr v s = 0 := by
      by_contra hne
      obtain ⟨hf, ht⟩ := hv.of_repr_ne b hne
      have hf' : Ext.count s false = n := by exact_mod_cast hf.symm
      have ht' : Ext.count s true = 0 := by exact_mod_cast ht.symm
      exact hs (eq_topF_of_count hf' ht')
    rw [h0, zero_smul]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma dzBasis_topF_smul_inj (n : ℕ) {c : ℂ}
    (h : c • Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n) = 0) : c = 0 :=
  (smul_eq_zero.mp h).resolve_right (dzBasis_topF_ne_zero n)

private lemma ext_sum_mul {n m : ℕ} (f : Fin n → Ext (Cn m)) (v : Ext (Cn m)) :
    (∑ i : Fin n, f i) * v = ∑ i : Fin n, f i * v :=
  Finset.sum_mul Finset.univ f v

lemma ext_dbar_mul_const {n : ℕ} {g : Cn n → Ext (Cn n)} {y : Cn n}
    (hg : DifferentiableAt ℝ g y) (c : Ext (Cn n)) :
    Ext.dbar (fun z => g z * c) y = Ext.dbar g y * c := by
  let b := complexFinBasis (Cn n)
  rw [Ext.dbar_eq b (fun z => g z * c) y, Ext.dbar_eq b g y]
  trans (∑ i : Fin (Module.finrank ℂ (Cn n)),
    Ext.ι (Cov.bar (Cov.dz b i)) * (minus (fderiv ℝ g y) (b i) * c))
  · refine Finset.sum_congr rfl fun i _ => ?_
    trans (Ext.ι (Cov.bar (Cov.dz b i)) * LinearMap.mulRight ℂ c (minus (fderiv ℝ g y) (b i)))
    · exact congrArg (Ext.ι (Cov.bar (Cov.dz b i)) * ·)
        (minus_fderiv_post_linear (LinearMap.mulRight ℂ c) hg (b i))
    · rfl
  · rw [ext_sum_mul]
    refine Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

lemma ext_dbar_smul_topF {n : ℕ} {f : Cn n → ℂ} {y : Cn n} (hf : DifferentiableAt ℝ f y) :
    Ext.dbar (fun z => f z • Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n)) y =
      Ext.ι (minus (fderiv ℝ f y)) * Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n) := by
  have hfn : (fun z => f z • Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n)) =
      fun z => algebraMap ℂ (Ext (Cn n)) (f z) * Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n) := by
    funext z; rw [Algebra.smul_def]
  let L : ℂ →L[ℝ] Ext (Cn n) := ((Algebra.linearMap ℂ (Ext (Cn n))).restrictScalars ℝ).toContinuousLinearMap
  have hg : DifferentiableAt ℝ (fun z => algebraMap ℂ (Ext (Cn n)) (f z)) y :=
    L.differentiableAt.comp y hf
  rw [hfn, ext_dbar_mul_const hg, Ext.dbar_algebraMap hf]

lemma cov_ext_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] {m : ℕ} (b : Module.Basis (Fin m) ℂ E)
    {ℓ₁ ℓ₂ : Cov E}
    (hc₁ : ∀ (c : ℂ) x, ℓ₁ (c • x) = starRingEnd ℂ c * ℓ₁ x)
    (hc₂ : ∀ (c : ℂ) x, ℓ₂ (c • x) = starRingEnd ℂ c * ℓ₂ x)
    (h : ∀ i, ℓ₁ (b i) = ℓ₂ (b i)) : ℓ₁ = ℓ₂ := by
  refine ContinuousLinearMap.ext fun x => ?_
  change (ℓ₁.toLinearMap : E →ₗ[ℝ] ℂ) x = (ℓ₂.toLinearMap : E →ₗ[ℝ] ℂ) x
  rw [← b.sum_repr x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ℓ₁ ((b.repr x i) • b i) = ℓ₂ ((b.repr x i) • b i)
  rw [hc₁, hc₂, h i]

lemma minus_bar_dz_eq (n : ℕ) (i j : Fin (Module.finrank ℂ (Cn n))) :
    minus (Cov.bar (Cov.dz (Module.finBasis ℂ (Cn n)) i)) (Module.finBasis ℂ (Cn n) j) =
      if i = j then 1 else 0 := by
  let b := Module.finBasis ℂ (Cn n)
  have hm : minus (Cov.bar (Cov.dz b i)) = Cov.bar (Cov.dz b i) :=
    (Cov.isMinus_bar_dz b i).minus_eq
  rw [hm]
  change starRingEnd ℂ (Cov.dz b i (b j)) = if i = j then 1 else 0
  rw [Cov.dz_basis]
  split_ifs <;> simp

lemma ext_insMinus_dzBasis_topF (n : ℕ) (i : Fin (Module.finrank ℂ (Cn n))) :
    Ext.insMinus (Module.finBasis ℂ (Cn n) i)
      (Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n)) = 0 := by
  have ht : (Ext.insMinus (Module.finBasis ℂ (Cn n) i)
      (Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n))).HasType n (-1) := by
    have := (hasType_dzBasis_topF n).insMinus (Module.finBasis ℂ (Cn n) i)
    simpa using this
  exact ht.eq_zero_of_neg (Or.inr (by decide))

lemma ext_insMinus_bar_dz_topF (n : ℕ) (i : Fin (Module.finrank ℂ (Cn n))) :
    Ext.insMinus (Module.finBasis ℂ (Cn n) i)
      (Ext.ι (Cov.bar (Cov.dz (Module.finBasis ℂ (Cn n)) i)) *
        Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n)) =
      Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n) := by
  rw [Ext.insMinus_ι_mul, ext_insMinus_dzBasis_topF, mul_zero, sub_zero, minus_bar_dz_eq,
    ite_eq_left rfl, one_smul]

lemma ext_insMinus_bar_dz_topF_ne (n : ℕ) {i j : Fin (Module.finrank ℂ (Cn n))} (hij : i ≠ j) :
    Ext.insMinus (Module.finBasis ℂ (Cn n) j)
      (Ext.ι (Cov.bar (Cov.dz (Module.finBasis ℂ (Cn n)) i)) *
        Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n)) = 0 := by
  rw [Ext.insMinus_ι_mul, ext_insMinus_dzBasis_topF, mul_zero, sub_zero, minus_bar_dz_eq,
    ite_eq_right hij, zero_smul]

lemma ext_ι_dz_mul_topF (n : ℕ) (i : Fin (Module.finrank ℂ (Cn n))) :
    Ext.ι (Cov.dz (Module.finBasis ℂ (Cn n)) i) *
      Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n) = 0 := by
  let b := Module.finBasis ℂ (Cn n)
  have ht : (Ext.ι (Cov.dz b i) * Ext.dzBasis b (topF n)).HasType ((n : ℤ) + 1) 0 := by
    have h1 : (Ext.ι (Cov.dz b i)).HasType 1 0 := by
      simpa using Ext.hasType_ι_plus (Cov.isPlus_dz b i)
    have h2 := h1.mul (hasType_dzBasis_topF n)
    rwa [add_comm] at h2
  have hbar : Ext.bar (Ext.ι (Cov.dz b i) * Ext.dzBasis b (topF n)) = 0 := by
    have hb := ht.bar
    exact hb.eq_zero_of_lt (Or.inr (by rw [finrank_cn n]; omega))
  have := congrArg Ext.bar hbar
  rwa [Ext.bar_bar, map_zero] at this

lemma ext_ι_mul_topF_minus_eq_zero {n : ℕ} {ℓ : Cov (Cn n)}
    (h : Ext.ι ℓ * Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n) = 0) : minus ℓ = 0 := by
  let b := Module.finBasis ℂ (Cn n)
  have hsplit : ℓ = plus ℓ + minus ℓ := by
    ext x; exact (plus_add_minus_apply ℓ x).symm
  have h' : Ext.ι (plus ℓ) * Ext.dzBasis b (topF n) +
      Ext.ι (minus ℓ) * Ext.dzBasis b (topF n) = 0 := by
    rw [← add_mul, ← map_add, ← hsplit]; exact h
  have hmin_smul : ∀ (c : ℂ) (x : Cn n), minus ℓ (c • x) = starRingEnd ℂ c * minus ℓ x :=
    fun c x => by rw [(Wirtinger.isMinus_minus ℓ).map_smul c x, smul_eq_mul]
  apply cov_ext_clm b hmin_smul (fun _ _ => by simp) (fun j => ?_)
  change minus ℓ (b j) = 0
  have h0 := congrArg (Ext.insMinus (b j)) h'
  rw [map_add, map_zero] at h0
  have hm_sum : Ext.insMinus (b j) (Ext.ι (minus ℓ) * Ext.dzBasis b (topF n)) =
      minus ℓ (b j) • Ext.dzBasis b (topF n) := by
    have hsum : Ext.ι (minus ℓ) = ∑ i, minus ℓ (b i) • Ext.ι (Cov.bar (Cov.dz b i)) := by
      conv_lhs => rw [← Cov.sum_dz_minus b ℓ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
    have hsm (r : ℂ) (v : Ext (Cn n)) :
        Ext.insMinus (b j) (r • v) = r • Ext.insMinus (b j) v :=
      (Ext.insMinus (b j)).map_smul r v
    rw [hsum, ext_sum_mul, map_sum, Finset.sum_eq_single j]
    · rw [smul_mul_assoc, hsm, ext_insMinus_bar_dz_topF]
    · intro i _ hij
      have hne : Ext.insMinus (Module.finBasis ℂ (Cn n) j)
          (Ext.ι (Cov.bar (Cov.dz (Module.finBasis ℂ (Cn n)) i)) *
            Ext.dzBasis (Module.finBasis ℂ (Cn n)) (topF n)) = 0 :=
        ext_insMinus_bar_dz_topF_ne (n := n) hij
      rw [smul_mul_assoc, hsm, hne, smul_zero]
    · intro hn; exact (hn (Finset.mem_univ j)).elim
  have hz : Ext.insMinus (b j) (Ext.ι (plus ℓ) * Ext.dzBasis b (topF n)) = 0 := by
    have ht1 : (Ext.ι (plus ℓ)).HasType 1 0 := by
      simpa using Ext.hasType_ι_plus (Wirtinger.isPlus_plus ℓ)
    have ht2 : (Ext.insMinus (b j) (Ext.ι (plus ℓ) * Ext.dzBasis b (topF n))).HasType (n + 1) (-1) := by
      have := (ht1.mul (hasType_dzBasis_topF n)).insMinus (b j)
      simpa [add_comm] using this
    exact ht2.eq_zero_of_neg (Or.inr (by decide))
  have h0' : minus ℓ (b j) • Ext.dzBasis b (topF n) = 0 := by
    change Ext.insMinus (b j) (Ext.ι (plus ℓ) * Ext.dzBasis b (topF n)) +
      Ext.insMinus (b j) (Ext.ι (minus ℓ) * Ext.dzBasis b (topF n)) = 0 at h0
    rw [hz, zero_add, hm_sum] at h0
    exact h0
  exact dzBasis_topF_smul_inj n h0'

end LocalDolbeault

/-! ### Part 2: `(0, q)`-twisted Dolbeault complex `DolbCx` -/

section DolbCx

open scoped ContDiff ComplexConjugate Classical

variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [T2Space Y]

/-- Twisted smooth forms with values in `F : Frames Y` supported on an open set `U : Opens Y`. -/
def formsOn (F : Frames Y) (U : Opens Y) : Submodule ℂ (Raw Y) where
  carrier := {A | (∀ s : Spot Y, s.pt ∉ U → A s = 0) ∧
    ∀ x ∈ U, ∀ f, F.frame f x → ∃ a : Form Y, Models x A f a}
  add_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨fun s hs => by simp [hA s hs, hB s hs], fun x hx f hf => ?_⟩
    obtain ⟨a, ha⟩ := hA' x hx f hf
    obtain ⟨b, hb⟩ := hB' x hx f hf
    exact ⟨a + b, ha.add hb⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨0, Models.zero⟩⟩
  smul_mem' := by
    rintro c A ⟨hA, hA'⟩
    refine ⟨fun s hs => by simp [hA s hs], fun x hx f hf => ?_⟩
    obtain ⟨a, ha⟩ := hA' x hx f hf
    exact ⟨c • a, ha.smul c⟩

/-- Pure `(0, q)` twisted forms on an open set `U : Opens Y`. -/
def formsOnQ (F : Frames Y) (U : Opens Y) (q : ℤ) : Submodule ℂ (Raw Y) where
  carrier := {A | (∀ s : Spot Y, s.pt ∉ U → A s = 0) ∧
    (∀ x ∈ U, ∀ f, F.frame f x → ∃ a : Form Y, Models x A f a) ∧
    (∀ s : Spot Y, s.pt ∈ U → ∃ (f : Y → ℂ) (a : Form Y),
      F.frame f s.pt ∧ Models s.pt A f a ∧ a.HasType 0 q)}
  add_mem' := by
    rintro A B ⟨hA, hA', hAq⟩ ⟨hB, hB', hBq⟩
    refine ⟨fun s hs => by simp [hA s hs, hB s hs],
      fun x hx f hf => by
        obtain ⟨a, ha⟩ := hA' x hx f hf
        obtain ⟨b, hb⟩ := hB' x hx f hf
        exact ⟨a + b, ha.add hb⟩,
      fun s hs => by
        obtain ⟨f, a, hf, ha, hat⟩ := hAq s hs
        obtain ⟨g, b, hg, hb, hbt⟩ := hBq s hs
        obtain ⟨u, hu⟩ := F.cover s.pt
        obtain ⟨v, dv, hveq, _⟩ := extend_hol (F.ratio hf hu)
        obtain ⟨w, dw, hweq, _⟩ := extend_hol (F.ratio hg hu)
        have hswA : Models s.pt A u (v * a) := ha.switch (g := u) dv (by
          filter_upwards [hveq, F.ne hu] with y hy hne
          rw [hy, Pi.div_apply, mul_div_cancel₀ _ hne])
        have hswB : Models s.pt B u (w * b) := hb.switch (g := u) dw (by
          filter_upwards [hweq, F.ne hu] with y hy hne
          rw [hy, Pi.div_apply, mul_div_cancel₀ _ hne])
        have hta : (v * a).HasType 0 q := by simpa using (dv.type_zero).mul hat
        have htb : (w * b).HasType 0 q := by simpa using (dw.type_zero).mul hbt
        exact ⟨u, v * a + w * b, hu, hswA.add hswB, hta.add htb⟩⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨0, Models.zero⟩,
    fun s _ => by obtain ⟨f, hf⟩ := F.cover s.pt; exact ⟨f, 0, hf, Models.zero, hasType_zero 0 q⟩⟩
  smul_mem' := by
    rintro c A ⟨hA, hA', hAq⟩
    refine ⟨fun s hs => by simp [hA s hs],
      fun x hx f hf => by
        obtain ⟨a, ha⟩ := hA' x hx f hf
        exact ⟨c • a, ha.smul c⟩,
      fun s hs => by
        obtain ⟨f, a, hf, ha, hat⟩ := hAq s hs
        exact ⟨f, c • a, hf, ha.smul c, hat.smul c⟩⟩

lemma mem_formsOnQ_iff {F : Frames Y} {U : Opens Y} {q : ℤ} {A : Raw Y} :
    A ∈ formsOnQ F U q ↔
      (∀ s : Spot Y, s.pt ∉ U → A s = 0) ∧
      (∀ x ∈ U, ∀ f, F.frame f x → ∃ a : Form Y, Models x A f a) ∧
      (∀ s : Spot Y, s.pt ∈ U → ∃ (f : Y → ℂ) (a : Form Y),
        F.frame f s.pt ∧ Models s.pt A f a ∧ a.HasType 0 q) := Iff.rfl

lemma mem_formsOnQ_top_iff (F : Frames Y) (q : ℤ) (A : Raw Y) :
    A ∈ formsOnQ F ⊤ q ↔
      A ∈ F.forms ∧ ∀ s : Spot Y, ∃ (f : Y → ℂ) (a : Form Y),
        F.frame f s.pt ∧ Models s.pt A f a ∧ a.HasType 0 q := by
  simp [formsOnQ, Frames.forms]

/-- Restrict a raw twisted form to an open set `U` by zeroing outside `U`. -/
def restrRaw (U : Opens Y) (A : Raw Y) : Raw Y :=
  fun s => if s.pt ∈ U then A s else 0

omit [CManifold Y] [T2Space Y] in
lemma restrRaw_add (U : Opens Y) (A B : Raw Y) :
    restrRaw U (A + B) = restrRaw U A + restrRaw U B := by
  funext s; dsimp only [restrRaw, Pi.add_apply]; split_ifs <;> simp

omit [CManifold Y] [T2Space Y] in
lemma restrRaw_smul (U : Opens Y) (c : ℂ) (A : Raw Y) :
    restrRaw U (c • A) = c • restrRaw U A := by
  funext s; dsimp only [restrRaw, Pi.smul_apply]; split_ifs <;> simp

omit [CManifold Y] [T2Space Y] in
lemma restrRaw_restrRaw {U V : Opens Y} (h : U ≤ V) (A : Raw Y) :
    restrRaw U (restrRaw V A) = restrRaw U A := by
  funext s; dsimp only [restrRaw]; by_cases hu : s.pt ∈ U
  · rw [ite_eq_left hu, ite_eq_left (h hu), ite_eq_left hu]
  · rw [ite_eq_right hu, ite_eq_right hu]

/-- Multiply a raw twisted form by a global smooth degree-0 form `u : Form Y`. -/
def smulFormRaw (u : Form Y) (A : Raw Y) : Raw Y :=
  fun s => u.value s.pt • A s

omit [CManifold Y] [T2Space Y] in
lemma smulFormRaw_add (u : Form Y) (A B : Raw Y) :
    smulFormRaw u (A + B) = smulFormRaw u A + smulFormRaw u B := by
  funext s; dsimp only [smulFormRaw, Pi.add_apply]; rw [smul_add]

omit [CManifold Y] [T2Space Y] in
lemma smulFormRaw_smul (u : Form Y) (c : ℂ) (A : Raw Y) :
    smulFormRaw u (c • A) = c • smulFormRaw u A := by
  funext s; dsimp only [smulFormRaw, Pi.smul_apply]; rw [smul_comm]

omit [CManifold Y] [T2Space Y] in
lemma smulFormRaw_restrRaw (u : Form Y) (U : Opens Y) (A : Raw Y) :
    restrRaw U (smulFormRaw u A) = smulFormRaw u (restrRaw U A) := by
  funext s; dsimp only [restrRaw, smulFormRaw]; split_ifs <;> simp

omit [T2Space Y] in
lemma dim_eq_of_mem_source {m : ℕ} {e : Chart Y (Cn m)} {y : Y} (hy : y ∈ e.source) :
    cdim y = m :=
  hasDim_iff.mp ⟨e, hy⟩

/-- A global smooth 0-form equal to `1` near `x` and vanishing outside `U`. -/
lemma exists_smooth_cutoff {U : Opens Y} {x : Y} (hx : x ∈ U) :
    ∃ u : Form Y ⊤, u.HasDeg 0 ∧ u.value =ᶠ[𝓝 x] 1 ∧
      (∀ y, y ∉ U → u.ZeroAt y) ∧ (∀ y, y ∉ U → ∀ᶠ z in 𝓝 y, u.value z = 0) := by
  obtain ⟨b, hb, hts, _, _, heq⟩ := exists_bump_compact (s := ({x} : Set Y)) (t := (U : Set Y))
    isCompact_singleton (by rw [nhdsSet_singleton]; exact U.isOpen.mem_nhds hx)
  rw [nhdsSet_singleton] at heq
  have hsm : SmoothOn (fun y => (b y : ℂ)) (⊤ : Opens Y) := fun y _ => (hb y).ofReal
  refine ⟨ofFun (fun y => (b y : ℂ)) hsm, hasDeg_ofFun _, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · filter_upwards [heq] with y hy
    rw [value_ofFun (show y ∈ (⊤ : Opens Y) from trivial)]
    simp [hy]
  · rw [← eqAt_zero_iff]
    intro n q s hqs ht
    have h0 : b y = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hy (hts hm))
    have htest : Tests (⊤ : Opens Y) q s := ⟨ht, by rw [hqs]; trivial⟩
    rw [eval_ofFun (U := (⊤ : Opens Y)) (f := fun y => (b y : ℂ)) htest, hqs, h0,
      Complex.ofReal_zero, map_zero, eval_zero (U := (⊤ : Opens Y))]
  · filter_upwards [(isClosed_tsupport (f := b)).isOpen_compl.mem_nhds (fun hm => hy (hts hm))] with z hz
    rw [value_ofFun (show z ∈ (⊤ : Opens Y) from trivial)]
    simp [image_eq_zero_of_notMem_tsupport hz]

/-- Restriction of pure `(0, q)` twisted forms on opens. -/
def restrOnQ (F : Frames Y) (q : ℤ) {U V : Opens Y} (h : U ≤ V) :
    formsOnQ F V q →ₗ[ℂ] formsOnQ F U q where
  toFun A := ⟨restrRaw U A.1, ⟨
    fun s hs => by simp [restrRaw, hs],
    fun x hx f hf => by
      obtain ⟨a, ha⟩ := (A.2.2.1) x (h hx) f hf
      obtain ⟨u, hu, h1, _⟩ := exists_smooth_cutoff (U := U) hx
      have hsw : Models x A.1 f (u * a) := ha.switch (g := f) hu (by
        filter_upwards [h1] with y hy
        rw [hy, Pi.one_apply, mul_one])
      refine ⟨u * a, ?_⟩
      filter_upwards [hsw, tendsto_pt.eventually (U.isOpen.eventually_mem hx)] with t ht htU
      have htU' : t.pt ∈ U := htU
      dsimp only [restrRaw]
      rw [ite_eq_left htU', ht],
    fun s hs => by
      obtain ⟨f, a, hf, ha, hat⟩ := A.2.2.2 s (h hs)
      obtain ⟨u, hu, h1, _⟩ := exists_smooth_cutoff (U := U) hs
      refine ⟨f, u * a, hf, ?_, by simpa using hu.type_zero.mul hat⟩
      filter_upwards [ha, tendsto_pt.eventually (U.isOpen.eventually_mem hs),
        tendsto_pt.eventually h1] with t ht htU h1t
      have htU' : t.pt ∈ U := htU
      dsimp only [restrRaw]
      rw [ite_eq_left htU', ht, t.read_mul_zero hu, h1t]
      simp⟩⟩
  map_add' A B := Subtype.ext (restrRaw_add U A.1 B.1)
  map_smul' c A := Subtype.ext (restrRaw_smul U c A.1)

lemma restrOnQ_apply (F : Frames Y) (q : ℤ) {U V : Opens Y} (h : U ≤ V)
    (A : formsOnQ F V q) (s : Spot Y) :
    (restrOnQ F q h A).1 s = if s.pt ∈ U then A.1 s else 0 := rfl

lemma restrOnQ_restrOnQ (F : Frames Y) (q : ℤ) {U V W : Opens Y} (hUV : U ≤ V) (hVW : V ≤ W)
    (A : formsOnQ F W q) :
    restrOnQ F q hUV (restrOnQ F q hVW A) = restrOnQ F q (hUV.trans hVW) A :=
  Subtype.ext (restrRaw_restrRaw hUV A.1)

lemma restrOnQ_id (F : Frames Y) (q : ℤ) (U : Opens Y) (A : formsOnQ F U q) :
    restrOnQ F q le_rfl A = A :=
  Subtype.ext (by
    funext s; dsimp only [restrOnQ_apply]; split_ifs with hs
    · rfl
    · exact (A.2.1 s hs).symm)

lemma db_raw_well_def {F : Frames Y} {U : Opens Y} {q : ℤ} (A : formsOnQ F U q)
    {s : Spot Y} {f g : Y → ℂ} {a b : Form Y}
    (hf : F.frame f s.pt) (ha : Models s.pt A.1 f a)
    (hg : F.frame g s.pt) (hb : Models s.pt A.1 g b) :
    f s.pt • s.read (dbar a) = g s.pt • s.read (dbar b) := by
  obtain ⟨u, du, hu, hdu⟩ := extend_hol (F.ratio hf hg)
  have hsw : Models s.pt A.1 g (u * a) := ha.switch (g := g) du (by
    filter_upwards [hu, F.ne hg] with y hy hne
    rw [hy, Pi.div_apply, mul_div_cancel₀ _ hne])
  have hab : ∀ᶠ y in 𝓝 s.pt, (u * a).EqAt b y := Models.unique hsw hb (F.ne hg)
  have hdb : ∀ᶠ y in 𝓝 s.pt, (dbar (u * a)).EqAt (dbar b) y := by
    filter_upwards [hdu.eventually_nhds, hab.eventually_nhds] with y hy0 hy1
    have h1 : (dbar (u * a)).EqAt (u * dbar a) y := dbar_mul_at du hy0.self_of_nhds a
    have h2 : (dbar (u * a)).EqAt (dbar b) y := eqAt_dbar hy1 trivial trivial
    exact h1.trans (h1.symm.trans h2)
  have hread : s.read (dbar (u * a)) = s.read (dbar b) :=
    around_self (around_read.mpr hdb)
  have hmul : s.read (dbar (u * a)) = u.value s.pt • s.read (dbar a) := by
    have h1 : (u * dbar a).EqAt (dbar (u * a)) s.pt :=
      (dbar_mul_at du hdu.self_of_nhds a).symm
    exact ((s.reads_eq.mpr h1).symm).trans (s.read_mul_zero du (dbar a))
  rw [hmul, hu.self_of_nhds, Pi.div_apply] at hread
  calc f s.pt • s.read (dbar a)
      = (g s.pt * (f s.pt / g s.pt)) • s.read (dbar a) := by rw [mul_div_cancel₀ _ (F.ne_zero hg)]
    _ = g s.pt • ((f s.pt / g s.pt) • s.read (dbar a)) := mul_smul _ _ _
    _ = g s.pt • s.read (dbar b) := by rw [hread]

def dbRep {F : Frames Y} {U : Opens Y} {q : ℤ} (A : formsOnQ F U q)
    (s : Spot Y) (hs : s.pt ∈ U) :
    { p : (Y → ℂ) × Form Y // F.frame p.1 s.pt ∧ Models s.pt A.1 p.1 p.2 ∧ p.2.HasType 0 q } :=
  let h := A.2.2.2 s hs
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩

/-- Raw pointwise `∂̄` on `formsOnQ F U q`. -/
def dbRaw (F : Frames Y) (U : Opens Y) (q : ℤ) (A : formsOnQ F U q) : Raw Y :=
  fun s =>
    if hs : s.pt ∈ U then
      (dbRep A s hs).1.1 s.pt • s.read (dbar (dbRep A s hs).1.2)
    else 0

lemma dbRaw_eq (F : Frames Y) (U : Opens Y) (q : ℤ) (A : formsOnQ F U q)
    {s : Spot Y} (hs : s.pt ∈ U) {f : Y → ℂ} {a : Form Y}
    (hf : F.frame f s.pt) (ha : Models s.pt A.1 f a) :
    dbRaw F U q A s = f s.pt • s.read (dbar a) := by
  simp only [dbRaw, hs, ↓reduceDIte]
  exact db_raw_well_def A (dbRep A s hs).2.1 (dbRep A s hs).2.2.1 hf ha

lemma dbRaw_notMem (F : Frames Y) (U : Opens Y) (q : ℤ) (A : formsOnQ F U q)
    {s : Spot Y} (hs : s.pt ∉ U) : dbRaw F U q A s = 0 := by
  simp [dbRaw, hs]

lemma dbRaw_add (F : Frames Y) (U : Opens Y) (q : ℤ) (A B : formsOnQ F U q) :
    dbRaw F U q (A + B) = dbRaw F U q A + dbRaw F U q B := by
  funext s
  by_cases hs : s.pt ∈ U
  · obtain ⟨f, hf⟩ := F.cover s.pt
    obtain ⟨a, ha⟩ := A.2.2.1 s.pt hs f hf
    obtain ⟨b, hb⟩ := B.2.2.1 s.pt hs f hf
    change dbRaw F U q (A + B) s = dbRaw F U q A s + dbRaw F U q B s
    rw [dbRaw_eq F U q (A + B) hs hf (ha.add hb), dbRaw_eq F U q A hs hf ha,
      dbRaw_eq F U q B hs hf hb, map_add, s.read.map_add, smul_add]
  · change dbRaw F U q (A + B) s = dbRaw F U q A s + dbRaw F U q B s
    rw [dbRaw_notMem F U q (A + B) hs, dbRaw_notMem F U q A hs, dbRaw_notMem F U q B hs, add_zero]

lemma dbRaw_smul (F : Frames Y) (U : Opens Y) (q : ℤ) (c : ℂ) (A : formsOnQ F U q) :
    dbRaw F U q (c • A) = c • dbRaw F U q A := by
  funext s
  by_cases hs : s.pt ∈ U
  · obtain ⟨f, hf⟩ := F.cover s.pt
    obtain ⟨a, ha⟩ := A.2.2.1 s.pt hs f hf
    change dbRaw F U q (c • A) s = c • dbRaw F U q A s
    rw [dbRaw_eq F U q (c • A) hs hf (ha.smul c), dbRaw_eq F U q A hs hf ha,
      map_smul, s.read.map_smul, smul_comm]
  · change dbRaw F U q (c • A) s = c • dbRaw F U q A s
    rw [dbRaw_notMem F U q (c • A) hs, dbRaw_notMem F U q A hs, smul_zero]

lemma dbRaw_models_on (F : Frames Y) (U : Opens Y) (q : ℤ) (A : formsOnQ F U q)
    {x : Y} (hx : x ∈ U) {f : Y → ℂ} {a : Form Y} (hf : F.frame f x) (ha : Models x A.1 f a) :
    Models x (dbRaw F U q A) f (dbar a) := by
  filter_upwards [tendsto_pt.eventually (F.persist hf),
    tendsto_pt.eventually (U.isOpen.eventually_mem hx),
    tendsto_pt.eventually ha.persist] with t hft htU hat
  have htU' : t.pt ∈ U := htU
  exact dbRaw_eq F U q A htU' hft hat

omit [T2Space Y] in
lemma eventually_dbar_eq_zero_of_value_eq_one {u : Form Y ⊤} (hu : u.HasDeg 0) {x : Y}
    (h1 : u.value =ᶠ[𝓝 x] 1) :
    ∀ᶠ y in 𝓝 x, (dbar u).EqAt (0 : Form Y ⊤) y := by
  obtain ⟨W, hW, hxW⟩ := around_open h1
  have huW : restr (le_top : W ≤ ⊤) u = 1 := by
    refine (hu.restr le_top).ext hasDeg_one fun y hy => ?_
    rw [value_restr _ _ hy, hW hy, value_one hy]
    rfl
  have hdW : dbar (restr (le_top : W ≤ ⊤) u) = 0 := by rw [huW, dbar_one]
  rw [dbar_restr] at hdW
  filter_upwards [W.isOpen.eventually_mem hxW] with y hy
  have h0 := (restr_eq_iff le_top).mp hdW y hy
  intro n p t hpt hp
  exact (h0 hpt hp).trans ((eval_zero p t).trans (eval_zero p t).symm)

omit [T2Space Y] in
lemma eqAt_dbar_u_mul_zero {u a : Form Y ⊤} (hu : u.HasDeg 0) {y : Y}
    (hy0 : (dbar u).EqAt (0 : Form Y ⊤) y) (hy1 : u.value y = 1) :
    (dbar (u * a)).EqAt (dbar a) y := by
  refine (dbar_mul_at hu hy0 a).trans ?_
  intro n p t hpt hp
  rw [eval_mul, hu.eval_deg_zero hp, ← Algebra.smul_def, hpt, hy1, one_smul]

/-- Pointwise `∂̄` on `formsOnQ F U q`. -/
def dbOnQ (F : Frames Y) (U : Opens Y) (q : ℤ) : formsOnQ F U q →ₗ[ℂ] formsOnQ F U (q + 1) where
  toFun A := ⟨dbRaw F U q A,
    fun s hs => dbRaw_notMem F U q A hs,
    fun x hx f hf => by
      obtain ⟨a, ha⟩ := A.2.2.1 x hx f hf
      exact ⟨dbar a, dbRaw_models_on F U q A hx hf ha⟩,
    fun s hs => by
      refine ⟨(dbRep A s hs).1.1, dbar (dbRep A s hs).1.2, (dbRep A s hs).2.1,
        dbRaw_models_on F U q A hs (dbRep A s hs).2.1 (dbRep A s hs).2.2.1, ?_⟩
      simpa using (dbRep A s hs).2.2.2.deg.dbar.type (dbRep A s hs).2.2.2.hdeg.dbar⟩
  map_add' A B := Subtype.ext (dbRaw_add F U q A B)
  map_smul' c A := Subtype.ext (dbRaw_smul F U q c A)

lemma dbOnQ_dbOnQ (F : Frames Y) (U : Opens Y) (q : ℤ) (A : formsOnQ F U q) :
    dbOnQ F U (q + 1) (dbOnQ F U q A) = 0 := Subtype.ext <| funext fun s => by
  change dbRaw F U (q + 1) (dbOnQ F U q A) s = 0
  by_cases hs : s.pt ∈ U
  · obtain ⟨f, hf⟩ := F.cover s.pt
    obtain ⟨a, ha⟩ := A.2.2.1 s.pt hs f hf
    have hm := dbRaw_models_on F U (q + 1) (dbOnQ F U q A) hs hf (dbRaw_models_on F U q A hs hf ha)
    rw [hm.read, dbar_dbar, map_zero, smul_zero]
  · exact dbRaw_notMem F U (q + 1) (dbOnQ F U q A) hs

lemma dbOnQ_restrOnQ (F : Frames Y) (q : ℤ) {U V : Opens Y} (h : U ≤ V) (A : formsOnQ F V q) :
    dbOnQ F U q (restrOnQ F q h A) = restrOnQ F (q + 1) h (dbOnQ F V q A) :=
  Subtype.ext <| funext fun s => by
    change dbRaw F U q (restrOnQ F q h A) s = restrRaw U (dbRaw F V q A) s
    by_cases hs : s.pt ∈ U
    · obtain ⟨f, hf⟩ := F.cover s.pt
      obtain ⟨a, ha⟩ := A.2.2.1 s.pt (h hs) f hf
      obtain ⟨u, hu, h1, _⟩ := exists_smooth_cutoff (U := U) hs
      have hrestr : Models s.pt (restrOnQ F q h A).1 f (u * a) := by
        have hsw := ha.switch (g := f) hu (by filter_upwards [h1] with y hy; rw [hy, Pi.one_apply, mul_one])
        filter_upwards [hsw, tendsto_pt.eventually (U.isOpen.eventually_mem hs)] with t ht htU
        have htU' : t.pt ∈ U := htU
        dsimp only [restrOnQ_apply]
        rw [ite_eq_left htU', ht]
      have hdb_u : ∀ᶠ y in 𝓝 s.pt, (dbar u).EqAt (0 : Form Y ⊤) y :=
        eventually_dbar_eq_zero_of_value_eq_one hu h1
      have hdb_ua : ∀ᶠ y in 𝓝 s.pt, (dbar (u * a)).EqAt (dbar a) y := by
        filter_upwards [hdb_u, h1] with y hy0 hy1
        exact eqAt_dbar_u_mul_zero hu hy0 (by simpa [Pi.one_apply] using hy1)
      have hmV := dbRaw_eq F V q A (h hs) hf ha
      dsimp only [restrRaw]
      rw [ite_eq_left hs, dbRaw_eq F U q (restrOnQ F q h A) hs hf hrestr, hmV]
      have hread : s.read (dbar (u * a)) = s.read (dbar a) :=
        around_self (around_read.mpr hdb_ua)
      rw [hread]
    · dsimp only [restrRaw]
      rw [ite_eq_right hs, dbRaw_notMem F U q (restrOnQ F q h A) hs]

lemma dbOnQ_top (F : Frames Y) (q : ℤ) (A : formsOnQ F ⊤ q) :
    (dbOnQ F ⊤ q A).1 = (db F ⟨A.1, fun x f hf => A.2.2.1 x trivial f hf⟩).1 := by
  refine Models.ext fun x => ?_
  obtain ⟨f, hf⟩ := F.cover x
  obtain ⟨a, ha⟩ := A.2.2.1 x trivial f hf
  exact ⟨f, dbar a, dbRaw_models_on F ⊤ q A trivial hf ha, Models.db ha hf⟩

def dbHomD (F : Frames Y) (U : Opens Y) {i j : ℤ} (h : i + 1 = j) :
    AddCommGrpCat.of (formsOnQ F U i) →+ AddCommGrpCat.of (formsOnQ F U j) :=
  h.symm ▸ (dbOnQ F U i).toAddMonoidHom

lemma dbHomD_d_d (F : Frames Y) (U : Opens Y) {i j k : ℤ} (h1 : i + 1 = j) (h2 : j + 1 = k)
    (A : formsOnQ F U i) : dbHomD F U h2 (dbHomD F U h1 A) = 0 := by
  subst h2; subst h1
  change dbOnQ F U (i + 1) (dbOnQ F U i A) = 0
  exact dbOnQ_dbOnQ F U i A

lemma dbHomD_restrOnQ (F : Frames Y) {U V : Opens Y} (hUV : U ≤ V) {i j : ℤ} (h : i + 1 = j)
    (A : formsOnQ F V i) :
    dbHomD F U h (restrOnQ F i hUV A) = restrOnQ F j hUV (dbHomD F V h A) := by
  subst h
  change dbOnQ F U i (restrOnQ F i hUV A) = restrOnQ F (i + 1) hUV (dbOnQ F V i A)
  exact dbOnQ_restrOnQ F i hUV A

/-- Presheaf of `(0, q)` twisted Dolbeault complexes on `TopSite Y`. -/
def dolbPre (F : Frames Y) : (TopSite Y).Objᵒᵖ ⥤ Cx where
  obj U :=
    { E := fun q => AddCommGrpCat.of (formsOnQ F U.unop q)
      d := fun h => dbHomD F U.unop h
      d_d := fun h1 h2 A => dbHomD_d_d F U.unop h1 h2 A }
  map {U V} f :=
    { f := fun q => (restrOnQ F q f.unop.le).toAddMonoidHom
      comm := fun h A => dbHomD_restrOnQ F f.unop.le h A }
  map_id U := Cx.Hom.ext fun q A => restrOnQ_id F q U.unop A
  map_comp {U V W} f g := Cx.Hom.ext fun q A => by
    change restrOnQ F q (f ≫ g).unop.le A = restrOnQ F q g.unop.le (restrOnQ F q f.unop.le A)
    exact (restrOnQ_restrOnQ F q g.unop.le f.unop.le A).symm

/-- The sheaf of `(0, q)` twisted Dolbeault complexes on `TopSite Y`. -/
abbrev DolbCx (F : Frames Y) : CxSh (TopSite Y) :=
  (TopSite Y).assocCx (dolbPre F)

lemma dolb_isGE (F : Frames Y) : (DolbCx F).IsGE 0 := by
  intro x q hq
  refine Subsingleton.intro fun a b => ?_
  obtain ⟨U, hx, A, rfl⟩ := (TopSite Y).cxGerm_surj (dolbPre F) q a
  obtain ⟨U', hx', B, rfl⟩ := (TopSite Y).cxGerm_surj (dolbPre F) q b
  have hA0 : (A : formsOnQ F U q) = 0 := by
    apply Subtype.ext; funext s
    by_cases hs : s.pt ∈ U
    · obtain ⟨f, c, _, hc, hct⟩ := A.2.2.2 s hs
      have hc0 : c = 0 := hct.deg.eq_zero_of_neg (by simpa using hq)
      rw [(hc.read).trans (by rw [hc0, map_zero, smul_zero])]
      rfl
    · exact A.2.1 s hs
  have hB0 : (B : formsOnQ F U' q) = 0 := by
    apply Subtype.ext; funext s
    by_cases hs : s.pt ∈ U'
    · obtain ⟨f, c, _, hc, hct⟩ := B.2.2.2 s hs
      have hc0 : c = 0 := hct.deg.eq_zero_of_neg (by simpa using hq)
      rw [(hc.read).trans (by rw [hc0, map_zero, smul_zero])]
      rfl
    · exact B.2.1 s hs
  rw [hA0, hB0, map_zero, map_zero]

lemma dolb_boundedBelow (F : Frames Y) : (DolbCx F).BoundedBelow :=
  (dolb_isGE F).boundedBelow

omit [Plots Y] [CManifold Y] [T2Space Y] in
private lemma ptOver_subsingleton {U : Opens Y} {x : Y} :
    ∀ a b : (TopSite Y).ptOver U x, a = b :=
  fun ⟨_⟩ ⟨_⟩ => rfl

lemma dolb_cxGerm_eq_iff (F : Frames Y) {U V : Opens Y} {x : Y} (hxU : x ∈ U) (hxV : x ∈ V)
    (q : ℤ) (A : formsOnQ F U q) (B : formsOnQ F V q) :
    ((TopSite Y).cxGerm (dolbPre F) ⟨hxU⟩).f q A =
      ((TopSite Y).cxGerm (dolbPre F) ⟨hxV⟩).f q B ↔
      ∃ (W : Opens Y) (_ : x ∈ W) (hWU : W ≤ U) (hWV : W ≤ V),
        restrOnQ F q hWU A = restrOnQ F q hWV B := by
  constructor
  · intro heq
    have hxUV : x ∈ U ⊓ V := ⟨hxU, hxV⟩
    have hUV :
        ((TopSite Y).cxGerm (dolbPre F) (⟨hxUV⟩ : (TopSite Y).ptOver (U ⊓ V) x)).f q
          (restrOnQ F q inf_le_left A) =
        ((TopSite Y).cxGerm (dolbPre F) (⟨hxUV⟩ : (TopSite Y).ptOver (U ⊓ V) x)).f q
          (restrOnQ F q inf_le_right B) := by
      have h1 : ((TopSite Y).cxGerm (dolbPre F) (⟨hxUV⟩ : (TopSite Y).ptOver (U ⊓ V) x)).f q
          (restrOnQ F q inf_le_left A) =
          ((TopSite Y).cxGerm (dolbPre F) ⟨hxU⟩).f q A :=
        (TopSite Y).cxGerm_map (dolbPre F) (⟨⟨inf_le_left⟩⟩ : U ⊓ V ⟶ U) ⟨hxUV⟩ q A
      have h2 : ((TopSite Y).cxGerm (dolbPre F) (⟨hxUV⟩ : (TopSite Y).ptOver (U ⊓ V) x)).f q
          (restrOnQ F q inf_le_right B) =
          ((TopSite Y).cxGerm (dolbPre F) ⟨hxV⟩).f q B :=
        (TopSite Y).cxGerm_map (dolbPre F) (⟨⟨inf_le_right⟩⟩ : U ⊓ V ⟶ V) ⟨hxUV⟩ q B
      rw [h1, h2, heq]
    obtain ⟨W, _hxW, i, _, heq2⟩ := ((TopSite Y).cxGerm_eq (dolbPre F) ⟨hxUV⟩ q _ _).mp hUV
    refine ⟨W, _hxW.down, i.down.down.trans inf_le_left, i.down.down.trans inf_le_right, ?_⟩
    rw [← restrOnQ_restrOnQ F q i.down.down inf_le_left A,
      ← restrOnQ_restrOnQ F q i.down.down inf_le_right B]
    exact heq2
  · rintro ⟨W, hxW, hWU, hWV, hAB⟩
    have h1 : ((TopSite Y).cxGerm (dolbPre F) ⟨hxW⟩).f q (restrOnQ F q hWU A) =
        ((TopSite Y).cxGerm (dolbPre F) ⟨hxU⟩).f q A :=
      (TopSite Y).cxGerm_map (dolbPre F) (⟨⟨hWU⟩⟩ : W ⟶ U) ⟨hxW⟩ q A
    have h2 : ((TopSite Y).cxGerm (dolbPre F) ⟨hxW⟩).f q (restrOnQ F q hWV B) =
        ((TopSite Y).cxGerm (dolbPre F) ⟨hxV⟩).f q B :=
      (TopSite Y).cxGerm_map (dolbPre F) (⟨⟨hWV⟩⟩ : W ⟶ V) ⟨hxW⟩ q B
    rw [← h1, ← h2, hAB]

/-- Multiply a `formsOnQ` section by a global smooth degree-0 form. -/
def smulFormOnQ (F : Frames Y) {u : Form Y} (hu : u.HasDeg 0) (q : ℤ) (V : Opens Y)
    (A : formsOnQ F V q) : formsOnQ F V q :=
  ⟨smulFormRaw u A.1,
    fun s hs => by
      change u.value s.pt • A.1 s = 0
      rw [A.2.1 s hs, smul_zero],
    fun y hy f hf => by
      obtain ⟨a, ha⟩ := A.2.2.1 y hy f hf
      refine ⟨u * a, ?_⟩
      filter_upwards [ha] with t ht
      rw [smulFormRaw, ht, t.read_mul_zero hu, smul_comm],
    fun s hs => by
      obtain ⟨f, a, hf, ha, hat⟩ := A.2.2.2 s hs
      refine ⟨f, u * a, hf, ?_, by simpa using hu.type_zero.mul hat⟩
      filter_upwards [ha] with t ht
      rw [smulFormRaw, ht, t.read_mul_zero hu, smul_comm]⟩

lemma smulFormOnQ_add (F : Frames Y) {u : Form Y} (hu : u.HasDeg 0) (q : ℤ) (V : Opens Y)
    (A B : formsOnQ F V q) :
    smulFormOnQ F hu q V (A + B) = smulFormOnQ F hu q V A + smulFormOnQ F hu q V B :=
  Subtype.ext (smulFormRaw_add u A.1 B.1)

lemma smulFormOnQ_restrOnQ (F : Frames Y) {u : Form Y} (hu : u.HasDeg 0) (q : ℤ)
    {V W : Opens Y} (g : V ⟶ W) (A : formsOnQ F W q) :
    smulFormOnQ F hu q V (restrOnQ F q g.le A) = restrOnQ F q g.le (smulFormOnQ F hu q W A) :=
  Subtype.ext (smulFormRaw_restrRaw u V A.1).symm

/-- Germwise multiplication by a global smooth degree-0 form `u : Form Y` on `(DolbCx F).stalk x`. -/
def dolbSmulStalk (F : Frames Y) (q : ℤ) (u : Form Y) (hu : u.HasDeg 0) (x : Y) :
    ((DolbCx F).stalk x).E q →+ ((DolbCx F).stalk x).E q :=
  (TopSite Y).termLift (dolbPre F) q
    (fun (V : Opens Y) (y : (TopSite Y).ptOver V x) =>
      AddMonoidHom.mk'
        (fun A : formsOnQ F V q =>
          ((TopSite Y).cxGerm (dolbPre F) y).f q (smulFormOnQ F hu q V A))
        (fun (A B : formsOnQ F V q) => by
          let g := ((TopSite Y).cxGerm (dolbPre F) y).f q
          change g (smulFormOnQ F hu q V (A + B)) =
            g (smulFormOnQ F hu q V A) + g (smulFormOnQ F hu q V B)
          rw [smulFormOnQ_add F hu q V A B]
          exact map_add g _ _))
    (fun {U V : Opens Y} (g : V ⟶ U) (y : (TopSite Y).ptOver V x) (A : formsOnQ F U q) => by
      change ((TopSite Y).cxGerm (dolbPre F) y).f q
          (smulFormOnQ F hu q V (restrOnQ F q g.le A)) =
        ((TopSite Y).cxGerm (dolbPre F) ((TopSite Y).map g x y)).f q
          (smulFormOnQ F hu q U A)
      rw [smulFormOnQ_restrOnQ F hu q g A]
      exact (TopSite Y).cxGerm_map (dolbPre F) g y q (smulFormOnQ F hu q U A))

lemma dolb_smul_map [ParacompactSpace Y] (F : Frames Y) (q : ℤ) (u : Form Y) (hu : u.HasDeg 0) :
    ((DolbCx F).sheets q).Map ((DolbCx F).sheets q) (fun x => dolbSmulStalk F q u hu x) := by
  have h := (TopSite Y).pull_assocCx_map (dolbPre F) (.id (TopSite Y)) q
    (m := fun x => dolbSmulStalk F q u hu x)
    (fun U A => ((TopSite Y).cxGerm_good (dolbPre F) q (smulFormOnQ F hu q U A)).map)
  rwa [Geom.pull_id] at h

lemma dolb_soft [ParacompactSpace Y] (F : Frames Y) : (DolbCx F).Soft := by
  intro q
  refine Sheets.soft_of_cutoff fun K L hK hL hKL => ?_
  obtain ⟨b, hb, hsub, _, heq⟩ := exists_bump_closed hK
    (hL.isOpen_compl.mem_nhdsSet.mpr (disjoint_left.mp hKL))
  have hsm : SmoothOn (fun y => (b y : ℂ)) (⊤ : Opens Y) := fun y _ => (hb y).ofReal
  let u : Form Y := ofFun (fun y => (b y : ℂ)) hsm
  have hu : u.HasDeg 0 := hasDeg_ofFun _
  refine ⟨_, dolb_smul_map F q u hu, fun x hx v => ?_, fun x hx v => ?_⟩
  · have h1 : ∀ᶠ y in 𝓝 x, u.value y = 1 := by
      filter_upwards [eventually_nhdsSet_iff_forall.mp heq x hx] with y hy
      rw [value_ofFun (show y ∈ (⊤ : Opens Y) from trivial)]; simp [hy]
    obtain ⟨W, hW, hxW⟩ := around_open h1
    obtain ⟨V, ⟨hxV⟩, A, rfl⟩ := (TopSite Y).cxGerm_surj (dolbPre F) q v
    let A' : formsOnQ F V q := A
    change dolbSmulStalk F q u hu x (((TopSite Y).cxGerm (dolbPre F) ⟨hxV⟩).f q A') =
      ((TopSite Y).cxGerm (dolbPre F) ⟨hxV⟩).f q A'
    change ((TopSite Y).cxGerm (dolbPre F) ⟨hxV⟩).f q (smulFormOnQ F hu q V A') =
      ((TopSite Y).cxGerm (dolbPre F) ⟨hxV⟩).f q A'
    rw [dolb_cxGerm_eq_iff F hxV hxV]
    refine ⟨V ⊓ W, ⟨hxV, hxW⟩, inf_le_left, inf_le_left, Subtype.ext ?_⟩
    funext s
    dsimp only [restrOnQ_apply, smulFormOnQ, smulFormRaw]
    by_cases hs : s.pt ∈ V ⊓ W
    · rw [ite_eq_left hs, ite_eq_left hs, hW hs.2]
      simp
    · rw [ite_eq_right hs, ite_eq_right hs]
  · have h0 : ∀ᶠ y in 𝓝 x, u.value y = 0 := by
      have hnot : x ∉ tsupport b := fun hm => hsub hm hx
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
      rw [value_ofFun (show y ∈ (⊤ : Opens Y) from trivial)]; simp [hy]
    obtain ⟨W, hW, hxW⟩ := around_open h0
    obtain ⟨V, ⟨hxV⟩, A, rfl⟩ := (TopSite Y).cxGerm_surj (dolbPre F) q v
    let A' : formsOnQ F V q := A
    change dolbSmulStalk F q u hu x (((TopSite Y).cxGerm (dolbPre F) ⟨hxV⟩).f q A') = 0
    change ((TopSite Y).cxGerm (dolbPre F) ⟨hxV⟩).f q (smulFormOnQ F hu q V A') = 0
    have hxVW : x ∈ V ⊓ W := ⟨hxV, hxW⟩
    rw [← (TopSite Y).cxGerm_map (dolbPre F) (⟨⟨inf_le_left⟩⟩ : V ⊓ W ⟶ V)
      (⟨hxVW⟩ : (TopSite Y).ptOver (V ⊓ W) x) q (smulFormOnQ F hu q V A')]
    have hz : (((dolbPre F).map (Quiver.Hom.op (⟨⟨inf_le_left⟩⟩ : V ⊓ W ⟶ V))).f q
        (smulFormOnQ F hu q V A' : ((dolbPre F).obj (op V)).E q) :
        ((dolbPre F).obj (op (V ⊓ W))).E q) = 0 := by
      change (restrOnQ F q inf_le_left (smulFormOnQ F hu q V A') : formsOnQ F (V ⊓ W) q) = 0
      apply Subtype.ext; funext s
      change (if s.pt ∈ V ⊓ W then u.value s.pt • A'.1 s else 0) = 0
      by_cases hs : s.pt ∈ V ⊓ W
      · rw [ite_eq_left hs, hW hs.2, zero_smul]
      · rw [ite_eq_right hs]
    rw [hz, map_zero]

/-! #### Presheaf sections equivalence `(dolbPre F).obj (op U) ≃ₖ (DolbCx F).sectionCx (S.yon U)` -/

/-- Canonical map from `dolbPre` on `U` to sections of `DolbCx F` on `(TopSite Y).yon U`. -/
abbrev dolbToSec (F : Frames Y) (U : Opens Y) :
    (dolbPre F).obj (op U) ⟶ₖ (DolbCx F).sectionCx ((TopSite Y).yon U) :=
  ((TopSite Y).assocUnit (dolbPre F)).app (op U)

lemma dolbToSec_eval (F : Frames Y) (U : Opens Y) (q : ℤ) (A : formsOnQ F U q)
    (x : Y) (hx : x ∈ U) :
    ((DolbCx F).sectionEval ((TopSite Y).yon U) x ⟨hx⟩).f q ((dolbToSec F U).f q A) =
      ((TopSite Y).cxGerm (dolbPre F) ⟨hx⟩).f q A :=
  (TopSite Y).eval_assocUnit (dolbPre F) U x ⟨hx⟩ q A

lemma dolbToSec_injective (F : Frames Y) (U : Opens Y) (q : ℤ) :
    Function.Injective ((dolbToSec F U).f q) := by
  intro A B h
  apply Subtype.ext; funext s
  by_cases hs : s.pt ∈ U
  · have heq : ((TopSite Y).cxGerm (dolbPre F) ⟨hs⟩).f q A =
        ((TopSite Y).cxGerm (dolbPre F) ⟨hs⟩).f q B := by
      rw [← dolbToSec_eval F U q A s.pt hs, ← dolbToSec_eval F U q B s.pt hs, h]
    obtain ⟨W, hW, hWU, hWV, hAB⟩ := (dolb_cxGerm_eq_iff F hs hs q A B).mp heq
    have hsW : s.pt ∈ W := hW
    have h1 := congrArg (fun C : formsOnQ F W q => C.1 s) hAB
    change (if s.pt ∈ W then A.1 s else 0) = (if s.pt ∈ W then B.1 s else 0) at h1
    rw [ite_eq_left hsW, ite_eq_left hsW] at h1
    exact h1
  · rw [A.2.1 s hs, B.2.1 s hs]

lemma dolbToSec_surjective (F : Frames Y) (U : Opens Y) (q : ℤ) :
    Function.Surjective ((dolbToSec F U).f q) := by
  intro t
  have hgood : ((DolbCx F).sheets q).Good (U := U) (fun x hx => t.app x hx) :=
    Sheets.Hom.good t
  have hloc : ∀ x (hx : x ∈ U), ∃ (V : Opens Y) (hxV : x ∈ V)
      (f : ((TopSite Y).yon V).sheets.Hom ((TopSite Y).yon U).sheets)
      (A : formsOnQ F V q),
      ∀ y (hy : y ∈ V), ((TopSite Y).cxGerm (dolbPre F) ⟨hy⟩).f q A = t.app y (f.app y ⟨hy⟩) := by
    intro x hx
    obtain ⟨V, ⟨hxV⟩, j, _, A, hA⟩ := hgood x ⟨hx⟩
    refine ⟨V, hxV, ⟨(TopSite Y).map j, ((TopSite Y).chart_good j).map⟩, A, fun y hy => ?_⟩
    exact congrFun (congrFun hA y) ⟨hy⟩
  choose V hxV f A hA using hloc
  have hagree : ∀ (x : Y) (hx : x ∈ U) (y : Y) (hy : y ∈ U) (s : Spot Y),
      s.pt ∈ V x hx → s.pt ∈ V y hy → (A x hx).1 s = (A y hy).1 s := by
    intro x hx y hy s hs1 hs2
    have hz1 : ((TopSite Y).cxGerm (dolbPre F) ⟨hs1⟩).f q (A x hx) =
        t.app s.pt ((f x hx).app s.pt ⟨hs1⟩) := hA x hx s.pt hs1
    have hz2 : ((TopSite Y).cxGerm (dolbPre F) ⟨hs2⟩).f q (A y hy) =
        t.app s.pt ((f y hy).app s.pt ⟨hs2⟩) := hA y hy s.pt hs2
    have hpt : (f x hx).app s.pt ⟨hs1⟩ = (f y hy).app s.pt ⟨hs2⟩ :=
      ptOver_subsingleton _ _
    have heq : ((TopSite Y).cxGerm (dolbPre F) ⟨hs1⟩).f q (A x hx) =
        ((TopSite Y).cxGerm (dolbPre F) ⟨hs2⟩).f q (A y hy) := by
      rw [hz1, hz2, hpt]
    obtain ⟨W, hW, hW1, hW2, hAB⟩ := (dolb_cxGerm_eq_iff F hs1 hs2 q (A x hx) (A y hy)).mp heq
    have hsW : s.pt ∈ W := hW
    have h1 := congrArg (fun C : formsOnQ F W q => C.1 s) hAB
    change (if s.pt ∈ W then (A x hx).1 s else 0) = (if s.pt ∈ W then (A y hy).1 s else 0) at h1
    rw [ite_eq_left hsW, ite_eq_left hsW] at h1
    exact h1
  let raw : Raw Y := fun s => if hs : s.pt ∈ U then (A s.pt hs).1 s else 0
  have hraw_eq : ∀ (x : Y) (hx : x ∈ U) (s : Spot Y), s.pt ∈ V x hx → raw s = (A x hx).1 s := by
    intro x hx s hs
    have hsU : s.pt ∈ U := ((f x hx).app s.pt ⟨hs⟩).down
    dsimp only [raw]
    rw [dite_eq_left hsU]
    exact hagree s.pt hsU x hx s (hxV s.pt hsU) hs
  have hmem : raw ∈ formsOnQ F U q := ⟨
    fun s hs => by simp [raw, hs],
    fun x hx f' hf' => by
      obtain ⟨a, ha⟩ := (A x hx).2.2.1 x (hxV x hx) f' hf'
      refine ⟨a, ?_⟩
      filter_upwards [tendsto_pt.eventually ((V x hx).isOpen.eventually_mem (hxV x hx)),
        ha] with r hr har
      exact (hraw_eq x hx r hr).trans har,
    fun s hs => by
      obtain ⟨f, a, hf, ha, hat⟩ := (A s.pt hs).2.2.2 s (hxV s.pt hs)
      refine ⟨f, a, hf, ?_, hat⟩
      filter_upwards [tendsto_pt.eventually ((V s.pt hs).isOpen.eventually_mem (hxV s.pt hs)),
        ha] with r hr har
      exact (hraw_eq s.pt hs r hr).trans har⟩
  refine ⟨⟨raw, hmem⟩, CxSh.section_ext fun x hx => ?_⟩
  have hxU : x ∈ U := hx.down
  have hx' : hx = (⟨hxU⟩ : ((TopSite Y).yon U).carrier x) := ptOver_subsingleton _ _
  rw [hx', dolbToSec_eval F U q ⟨raw, hmem⟩ x hxU]
  have hx_eq : ((f x hxU).app x ⟨hxV x hxU⟩) = ⟨hxU⟩ := ptOver_subsingleton _ _
  have ht_eval : ((DolbCx F).sectionEval ((TopSite Y).yon U) x ⟨hxU⟩).f q t =
      t.app x ((f x hxU).app x ⟨hxV x hxU⟩) := by
    change t.app x ⟨hxU⟩ = t.app x ((f x hxU).app x ⟨hxV x hxU⟩)
    rw [hx_eq]
  rw [ht_eval, ← hA x hxU x (hxV x hxU)]
  rw [dolb_cxGerm_eq_iff F hxU (hxV x hxU)]
  have hVU : V x hxU ≤ U := fun y hy => ((f x hxU).app y ⟨hy⟩).down
  refine ⟨V x hxU, hxV x hxU, hVU, le_rfl, Subtype.ext ?_⟩
  funext s
  dsimp only [restrOnQ_apply]
  by_cases hs : s.pt ∈ V x hxU
  · rw [hraw_eq x hxU s hs, ite_eq_left hs]
  · rw [ite_eq_right hs, ite_eq_right hs]

/-- `dolbToSec F U` is a chain quasi-isomorphism (in fact an isomorphism in every degree). -/
lemma dolbToSec_qiso (F : Frames Y) (U : Opens Y) : (dolbToSec F U).Qiso := by
  intro q
  constructor
  · intro a b hab
    obtain ⟨a, ha, rfl⟩ := Cx.cl_surj a
    obtain ⟨b, hb, rfl⟩ := Cx.cl_surj b
    change ((dolbToSec F U).H q) (((dolbPre F).obj (op U)).cl a) =
      ((dolbToSec F U).H q) (((dolbPre F).obj (op U)).cl b) at hab
    rw [Cx.Hom.H_cl (dolbToSec F U) ha, Cx.Hom.H_cl (dolbToSec F U) hb] at hab
    have hbdr := (Cx.cl_eq_cl (ha.map (dolbToSec F U)) (hb.map (dolbToSec F U))).mp hab
    rw [← map_sub, Cx.bdry_iff (sub_add_cancel q 1)] at hbdr
    obtain ⟨y, hy⟩ := hbdr
    obtain ⟨z, rfl⟩ := dolbToSec_surjective F U (q - 1) y
    have h0 : (dolbToSec F U).f q (((dolbPre F).obj (op U)).d (sub_add_cancel q 1) z - (a - b)) = 0 := by
      have hc := (dolbToSec F U).comm (sub_add_cancel q 1) z
      rw [map_sub, ← hc, hy, sub_self]
    have heq := sub_eq_zero.mp (dolbToSec_injective F U q (h0.trans (map_zero _).symm))
    rw [← sub_eq_zero, ← Cx.cl_sub ha hb, ← heq,
      (Cx.cl_eq_cl (Cx.cycle_d (sub_add_cancel q 1) z)
        ((Cx.cycle_iff (rfl : q + 1 = q + 1) (0 : ((dolbPre F).obj (op U)).E q)).mpr (map_zero _))).mpr
        ⟨z, by rw [heq, sub_zero]⟩,
      Cx.cl_zero]
  · intro h
    obtain ⟨c, hc, rfl⟩ := Cx.cl_surj h
    obtain ⟨x, rfl⟩ := dolbToSec_surjective F U q c
    have h0 : (dolbToSec F U).f (q + 1) (((dolbPre F).obj (op U)).d (rfl : q + 1 = q + 1) x) = 0 := by
      rw [← (dolbToSec F U).comm (rfl : q + 1 = q + 1) x]
      exact hc.d_zero rfl
    have hx := dolbToSec_injective F U (q + 1) (h0.trans (map_zero _).symm)
    exact ⟨((dolbPre F).obj (op U)).cl x, Cx.Hom.H_cl (dolbToSec F U) hx⟩

/-! #### Augmentation `L.toMod.ab.single 0 ⟶ DolbCx (frames L)` and `H¹` identification -/

/-- Smooth cutoff from `exists_bump_compact`: `b = 1` on `W`, `tsupport b ⊆ V` (so `b = 0` on
an open neighborhood of `Vᶜ`). -/
lemma exists_bump_cutoff {V : Opens Y} {x : Y} (hx : x ∈ V) :
    ∃ (W : Opens Y) (_ : x ∈ W) (_ : W ≤ V) (b : Y → ℝ),
      (∀ y, SmoothAt b y) ∧ tsupport b ⊆ (V : Set Y) ∧
      (∀ y ∈ W, b y = 1) ∧ (∀ y, y ∉ tsupport b → ∀ᶠ z in 𝓝 y, b z = 0) := by
  obtain ⟨b, hb, hts, _, _, heq⟩ := exists_bump_compact (s := ({x} : Set Y)) (t := (V : Set Y))
    isCompact_singleton (by rw [nhdsSet_singleton]; exact V.isOpen.mem_nhds hx)
  rw [nhdsSet_singleton] at heq
  obtain ⟨W₀, hW₀, hxW₀⟩ := around_open heq
  refine ⟨W₀ ⊓ V, ⟨hxW₀, hx⟩, inf_le_right, b, hb, hts, fun y hy => hW₀ hy.1, fun y hy => ?_⟩
  filter_upwards [(isClosed_tsupport (f := b)).isOpen_compl.mem_nhds hy] with z hz
  exact image_eq_zero_of_notMem_tsupport hz

omit [CManifold Y] [T2Space Y] in
lemma value_eq_zero_of_zeroAt {u : Form Y ⊤} (hu : u.HasDeg 0) {y : Y} (h : u.ZeroAt y) :
    u.value y = 0 := by
  have hzu : u.EqAt (0 : Form Y ⊤) y := h
  have h0 := hzu.eval (p := fun _ => y) (t := (0 : ℝ))
  rw [hu.eval_deg_zero regAt_const, eval_zero] at h0
  have h1 : algebraMap ℂ (Ext ℝ) (u.value y) = algebraMap ℂ (Ext ℝ) 0 := by
    simpa [Form.value, Ext.aug] using h0
  exact (algebraMap ℂ (Ext ℝ)).injective h1

/-- Build a global smooth degree-0 form modeling a local section `s` of `L` in a local frame `u₀`. -/
lemma exists_global_form_of_regAt {L : HolLine Y} {x : Y} {u₀ : (HolSheaf Y).Rawˣ}
    {s : (HolSheaf Y).Raw} (hu₀ : L.RegAt x u₀) (hs : L.RegAt x s) :
    ∃ (W : Opens Y) (_ : x ∈ W) (a : Form Y),
      a.HasDeg 0 ∧
      (∀ y ∈ W, L.RegAt y u₀ ∧ L.RegAt y s ∧
        a.value y = vals s y / vals u₀.val y ∧ (dbar a).ZeroAt y) := by
  have hVo : IsOpen {y : Y | L.RegAt y u₀ ∧ L.RegAt y s} :=
    isOpen_iff_mem_nhds.mpr fun _ ⟨h1, h2⟩ => h1.eventually.and h2.eventually
  let V' : Opens Y := ⟨{y | L.RegAt y u₀ ∧ L.RegAt y s}, hVo⟩
  have hxV : x ∈ V' := ⟨hu₀, hs⟩
  obtain ⟨W, hxW, hWV, b, hb_sm, hts, hb1, hb0⟩ := exists_bump_cutoff hxV
  have hb_c_sm : SmoothOn (fun y => (b y : ℂ)) (⊤ : Opens Y) := fun y _ => (hb_sm y).ofReal
  let g : Y → ℂ := fun y => vals s y / vals u₀.val y
  let h : Y → ℂ := fun y => (b y : ℂ) * (if y ∈ V' then g y else 0)
  have hsm : SmoothOn h (⊤ : Opens Y) := fun y _ => by
    by_cases hy : y ∈ V'
    · have hV_ev : (fun z => if z ∈ V' then g z else 0) =ᶠ[𝓝 y] g := by
        filter_upwards [V'.isOpen.eventually_mem hy] with z hz
        have hz' : z ∈ V' := hz
        exact ite_eq_left hz'
      have hg : SmoothAt g y := (holAt_ratio hy.2 hy.1).smoothAt
      exact (hb_c_sm trivial).mul (hg.congr hV_ev.symm)
    · have hy_not : y ∉ tsupport b := fun hm => hy (hts hm)
      have h0 : h =ᶠ[𝓝 y] 0 := by
        filter_upwards [hb0 y hy_not] with z hz
        simp only [h, hz, Complex.ofReal_zero, zero_mul]
        rfl
      exact (regAt_const (c := (0 : ℂ))).congr h0.symm
  refine ⟨W, hxW, ofFun h hsm, hasDeg_ofFun _, fun y hy => ⟨(hWV hy).1, (hWV hy).2, ?_, ?_⟩⟩
  · rw [value_ofFun (show y ∈ (⊤ : Opens Y) from trivial)]
    simp only [h, hb1 y hy, Complex.ofReal_one, one_mul]
    exact ite_eq_left (hWV hy)
  · have hdW : dbar (restr (le_top : W ≤ ⊤) (ofFun h hsm)) = 0 := by
      have hsmW : SmoothOn (restr (le_top : W ≤ ⊤) (ofFun h hsm)).value W :=
        Form.smoothOn_value (restr (le_top : W ≤ ⊤) (ofFun h hsm))
      have hholW : HolOn (restr (le_top : W ≤ ⊤) (ofFun h hsm)).value W := fun z hz =>
        (holAt_ratio (hWV hz).2 (hWV hz).1).congr (by
          filter_upwards [W.isOpen.eventually_mem hz] with w hw
          rw [value_restr _ _ hw, value_ofFun (show w ∈ (⊤ : Opens Y) from trivial)]
          simp only [h, hb1 w hw, Complex.ofReal_one, one_mul]
          exact (ite_eq_left (hWV hw)).symm)
      have hof : restr (le_top : W ≤ ⊤) (ofFun h hsm) =
          ofFun (restr (le_top : W ≤ ⊤) (ofFun h hsm)).value hsmW :=
        ((hasDeg_ofFun (f := h) hsm).restr le_top).ofFun_value.symm
      rw [hof]
      exact (Form.dbar_ofFun_eq_zero_iff hsmW).mpr hholW
    rw [dbar_restr] at hdW
    have h0 := (restr_eq_iff le_top).mp hdW y hy
    rw [← eqAt_zero_iff]
    intro m p r hpr hp
    exact h0 hpr hp

/-- Local `(0, 0)` twisted form attached to a local section `s` of `L` and local frame `u₀`. -/
lemma exists_formsOnQ_zero_of_regAt {L : HolLine Y} {x : Y} {u₀ : (HolSheaf Y).Rawˣ}
    {s : (HolSheaf Y).Raw} (hu₀ : L.RegAt x u₀) (hs : L.RegAt x s) :
    ∃ (W : Opens Y) (_ : x ∈ W) (A : formsOnQ (frames L) W 0)
      (a : Form Y),
      a.HasDeg 0 ∧
      (∀ y ∈ W, L.RegAt y u₀ ∧ L.RegAt y s ∧
        a.value y = vals s y / vals u₀.val y ∧ (dbar a).ZeroAt y) ∧
      (∀ t : Spot Y, t.pt ∈ W → A.1 t = vals u₀.val t.pt • t.read a) := by
  obtain ⟨W, hxW, a, ha, hval⟩ := exists_global_form_of_regAt hu₀ hs
  let raw : Raw Y := fun t => if t.pt ∈ W then vals u₀.val t.pt • t.read a else 0
  have hframe : ∀ y ∈ W, (frames L).frame (vals u₀.val) y := fun y hy => ⟨u₀, (hval y hy).1, rfl⟩
  have hmod : ∀ y ∈ W, Models y raw (vals u₀.val) a := fun y hy => by
    filter_upwards [tendsto_pt.eventually (W.isOpen.eventually_mem hy)] with t ht
    have ht' : t.pt ∈ W := ht
    dsimp only [raw]
    rw [ite_eq_left ht']
  have hmem : raw ∈ formsOnQ (frames L) W 0 := ⟨
    fun t ht => by simp [raw, ht],
    fun y hy f hf => by
      obtain ⟨v, dv, hveq, _⟩ := extend_hol ((frames L).ratio (hframe y hy) hf)
      have hsw : Models y raw f (v * a) := (hmod y hy).switch (g := f) dv (by
        filter_upwards [hveq, (frames L).ne hf] with z hz hne
        rw [hz, Pi.div_apply, mul_div_cancel₀ _ hne])
      exact ⟨v * a, by
        filter_upwards [hsw, tendsto_pt.eventually (W.isOpen.eventually_mem hy)] with t ht htW
        have ht' : t.pt ∈ W := htW
        exact ht⟩,
    fun t ht => ⟨vals u₀.val, a, hframe t.pt ht, hmod t.pt ht, by simpa using ha.type_zero⟩⟩
  exact ⟨W, hxW, ⟨raw, hmem⟩, a, ha, hval, fun t ht => by dsimp only [raw]; rw [ite_eq_left ht]⟩

/-- Local `(0, q)` twisted form on an open set `W` built from a global degree-0 form `a` and a
local frame `f` on `W`. -/
lemma mk_formsOnQ_of_frame {F : Frames Y} {W : Opens Y} {q : ℤ}
    {f : Y → ℂ} {a : Form Y} (hf : ∀ y ∈ W, F.frame f y) (ha : a.HasType 0 q) :
    ∃ A : formsOnQ F W q, ∀ t : Spot Y, t.pt ∈ W → A.1 t = f t.pt • t.read a := by
  let raw : Raw Y := fun t => if t.pt ∈ W then f t.pt • t.read a else 0
  have hmod : ∀ y ∈ W, Models y raw f a := fun y hy => by
    filter_upwards [tendsto_pt.eventually (W.isOpen.eventually_mem hy)] with t ht
    have ht' : t.pt ∈ W := ht
    dsimp only [raw]
    rw [ite_eq_left ht']
  have hmem : raw ∈ formsOnQ F W q := ⟨
    fun t ht => by simp [raw, ht],
    fun y hy g hg => by
      obtain ⟨v, dv, hveq, _⟩ := extend_hol (F.ratio (hf y hy) hg)
      have hsw : Models y raw g (v * a) := (hmod y hy).switch (g := g) dv (by
        filter_upwards [hveq, F.ne hg] with z hz hne
        rw [hz, Pi.div_apply, mul_div_cancel₀ _ hne])
      exact ⟨v * a, by
        filter_upwards [hsw, tendsto_pt.eventually (W.isOpen.eventually_mem hy)] with t ht htW
        have ht' : t.pt ∈ W := htW
        exact ht⟩,
    fun t ht => ⟨f, a, hf t.pt ht, hmod t.pt ht, ha⟩⟩
  exact ⟨⟨raw, hmem⟩, fun t ht => by dsimp only [raw]; rw [ite_eq_left ht]⟩

omit [CManifold Y] [T2Space Y] in
lemma value_mul_deg_zero {u a : Form Y} (hu : u.HasDeg 0) (ha : a.HasDeg 0) (y : Y) :
    (u * a).value y = u.value y * a.value y := by
  have h1 : (u * a).eval (fun _ => y) (0 : ℝ) =
      u.value y • a.eval (fun _ => y) (0 : ℝ) := by
    rw [eval_mul, ha.eval_deg_zero (p := fun _ => y) (t := (0 : ℝ)) regAt_const,
      hu.eval_deg_zero (p := fun _ => y) (t := (0 : ℝ)) regAt_const]
    simp [Algebra.smul_def]
  rw [Form.value, h1, map_smul, smul_eq_mul]
  rfl

omit [CManifold Y] [T2Space Y] in
lemma eqAt_of_deg_zero_value_eq {α β : Form Y} (hα : α.HasDeg 0) (hβ : β.HasDeg 0)
    {x : Y} (h : α.value x = β.value x) : α.EqAt β x := by
  intro n p t hpt hp
  rw [hα.eval_deg_zero hp, hβ.eval_deg_zero hp, hpt, h]

omit [CManifold Y] [T2Space Y] in
lemma vals_eventually_of_regAt_of_eq {L : HolLine Y} {x : Y} {s₁ s₂ : (HolSheaf Y).Raw}
    (hs₁ : L.RegAt x s₁) (hs₂ : L.RegAt x s₂) (heq : s₁ x = s₂ x) :
    vals s₁ =ᶠ[𝓝 x] vals s₂ := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  have hr₁ : (HolSheaf Y).RegAt x ((u⁻¹).val * s₁) := hu.frame_iff.mp hs₁
  have hr₂ : (HolSheaf Y).RegAt x ((u⁻¹).val * s₂) := hu.frame_iff.mp hs₂
  have h1 := (HolSheaf.regAt_values hr₁).2
  have h2 := (HolSheaf.regAt_values hr₂).2
  have hg_eq : holGerm x (vals ((u⁻¹).val * s₁)) = holGerm x (vals ((u⁻¹).val * s₂)) := by
    have hmul_eq : ((u⁻¹).val * s₁) x = ((u⁻¹).val * s₂) x := by
      change (u⁻¹).val x * s₁ x = (u⁻¹).val x * s₂ x
      rw [heq]
    change holGerm x (fun y => HolRing.value (((u⁻¹).val * s₁) y)) =
      holGerm x (fun y => HolRing.value (((u⁻¹).val * s₂) y))
    rw [h1, h2, hmul_eq]
  have hev_q : vals ((u⁻¹).val * s₁) =ᶠ[𝓝 x] vals ((u⁻¹).val * s₂) :=
    ((holGerm_eq_iff (HolSheaf.regAt_values hr₁).1 (HolSheaf.regAt_values hr₂).1).mp hg_eq)
  filter_upwards [hev_q] with y hy
  have hy1 : vals ((u⁻¹).val * s₁) y = vals (u⁻¹).val y * vals s₁ y := by
    simp [vals, Pi.mul_apply, map_mul]
  have hy2 : vals ((u⁻¹).val * s₂) y = vals (u⁻¹).val y * vals s₂ y := by
    simp [vals, Pi.mul_apply, map_mul]
  rw [hy1, hy2] at hy
  exact mul_left_cancel₀ (vals_ne u⁻¹ y) hy

/-- Underlying stalk map sending a germ `v : L.toMod.ab.stalk x` to a local holomorphic `(0,0)` form. -/
def dolbAugStalkFun (L : HolLine Y) (x : Y) (v : L.toMod.ab.stalk x) :
    ((DolbCx (frames L)).stalk x).E 0 :=
  let _u₀ := (L.exists_frame x).choose
  let hu₀ := (L.exists_frame x).choose_spec
  let hex := L.toMod.exists_regAt v
  let h := exists_formsOnQ_zero_of_regAt (L := L) (x := x) (s := hex.choose) hu₀ hex.choose_spec.1
  ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨h.choose_spec.1⟩).f 0 h.choose_spec.2.choose

/-- Specification of `dolbAugStalkFun` against any local frame `u` and degree-0 model `a`. -/
lemma dolbAugStalkFun_spec (L : HolLine Y) (x : Y) (v : L.toMod.ab.stalk x)
    (W : Opens Y) (hxW : x ∈ W) (B : formsOnQ (frames L) W 0) (u : (HolSheaf Y).Rawˣ)
    (s : (HolSheaf Y).Raw) (a : Form Y) (hu : L.RegAt x u) (hs : L.RegAt x s) (hsv : s x = v)
    (ha : a.HasDeg 0) (hmod : Models x B.1 (vals u.val) a)
    (hval : ∀ᶠ y in 𝓝 x, a.value y = vals s y / vals u.val y) :
    dolbAugStalkFun L x v = ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW⟩).f 0 B := by
  let u₀ := (L.exists_frame x).choose
  have hu₀ := (L.exists_frame x).choose_spec
  let hex := L.toMod.exists_regAt v
  let h0 := exists_formsOnQ_zero_of_regAt (L := L) (x := x) (s := hex.choose) hu₀ hex.choose_spec.1
  let W₀ : Opens Y := h0.choose
  have hxW₀ : x ∈ W₀ := h0.choose_spec.1
  let B₀ : formsOnQ (frames L) W₀ 0 := h0.choose_spec.2.choose
  let a₀ : Form Y := h0.choose_spec.2.choose_spec.choose
  have ha₀ : a₀.HasDeg 0 := h0.choose_spec.2.choose_spec.choose_spec.1
  have hB₀val : ∀ y ∈ W₀, a₀.value y = vals hex.choose y / vals u₀.val y :=
    fun y hy => (h0.choose_spec.2.choose_spec.choose_spec.2.1 y hy).2.2.1
  have hB₀raw : ∀ t : Spot Y, t.pt ∈ W₀ → B₀.1 t = vals u₀.val t.pt • t.read a₀ :=
    h0.choose_spec.2.choose_spec.choose_spec.2.2
  have hs₀v : vals hex.choose =ᶠ[𝓝 x] vals s :=
    vals_eventually_of_regAt_of_eq hex.choose_spec.1 hs (hex.choose_spec.2.trans hsv.symm)
  obtain ⟨v₀, dv₀, hv₀eq, _⟩ := extend_hol ((frames L).ratio ⟨u, hu, rfl⟩ ⟨u₀, hu₀, rfl⟩)
  have hsw : Models x B.1 (vals u₀.val) (v₀ * a) := hmod.switch (g := vals u₀.val) dv₀ (by
    filter_upwards [hv₀eq, (frames L).ne ⟨u₀, hu₀, rfl⟩] with z hz hne
    rw [hz, Pi.div_apply, mul_div_cancel₀ _ hne])
  have hmodB₀ : Models x B₀.1 (vals u₀.val) a₀ := by
    filter_upwards [tendsto_pt.eventually (W₀.isOpen.eventually_mem hxW₀)] with t ht
    exact hB₀raw t ht
  have heq_at : ∀ᶠ y in 𝓝 x, (v₀ * a).EqAt a₀ y := by
    filter_upwards [hv₀eq, hval, hs₀v, W₀.isOpen.eventually_mem hxW₀]
      with z hz1 hz2 hz3 hz4
    have hneu : vals u.val z ≠ 0 := vals_ne u z
    have hd1 : (v₀ * a).HasDeg 0 := by simpa using (dv₀.type_zero.mul ha.type_zero).deg
    refine eqAt_of_deg_zero_value_eq hd1 ha₀ ?_
    rw [value_mul_deg_zero dv₀ ha, hB₀val z hz4]
    have hz1' : v₀.value z = vals u.val z / vals u₀.val z := hz1
    rw [hz1', hz2, hz3]
    have hne0 : vals u₀.val z ≠ 0 := vals_ne u₀ z
    field_simp [hneu, hne0]
  obtain ⟨W₁, hW₁, hxW₁⟩ := around_open heq_at
  obtain ⟨W₂, hW₂, hxW₂⟩ := around_open (eventually_around hsw)
  obtain ⟨W₃, hW₃, hxW₃⟩ := around_open (eventually_around hmodB₀)
  have hdef : dolbAugStalkFun L x v =
      ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW₀⟩).f 0 B₀ := rfl
  rw [hdef, dolb_cxGerm_eq_iff (frames L) hxW₀ hxW]
  refine ⟨W ⊓ W₁ ⊓ W₀ ⊓ W₂ ⊓ W₃, ⟨⟨⟨⟨hxW, hxW₁⟩, hxW₀⟩, hxW₂⟩, hxW₃⟩,
    fun _ hy => hy.1.1.2, fun _ hy => hy.1.1.1.1, Subtype.ext ?_⟩
  funext t
  dsimp only [restrOnQ_apply]
  by_cases ht : t.pt ∈ W ⊓ W₁ ⊓ W₀ ⊓ W₂ ⊓ W₃
  · have ht' : t.pt ∈ W ⊓ W₁ ⊓ W₀ ⊓ W₂ ⊓ W₃ := ht
    have hswt : B.1 t = vals u₀.val t.pt • t.read (v₀ * a) := around_self (hW₂ ht.1.2)
    have hmodB₀t : B₀.1 t = vals u₀.val t.pt • t.read a₀ := around_self (hW₃ ht.2)
    rw [ite_eq_left ht', ite_eq_left ht', hswt, hmodB₀t]
    exact congrArg (vals u₀.val t.pt • ·) ((Spot.reads_eq t).mpr (hW₁ ht.1.1.1.2)).symm
  · have ht' : t.pt ∉ W ⊓ W₁ ⊓ W₀ ⊓ W₂ ⊓ W₃ := ht
    rw [ite_eq_right ht', ite_eq_right ht']

/-- Stalk augmentation `L.toMod.ab.stalk x →+ ((DolbCx (frames L)).stalk x).E 0`. -/
def dolbAugStalk (L : HolLine Y) (x : Y) :
    L.toMod.ab.stalk x →+ ((DolbCx (frames L)).stalk x).E 0 :=
  let u₀ := (L.exists_frame x).choose
  have hu₀ := (L.exists_frame x).choose_spec
  AddMonoidHom.mk' (dolbAugStalkFun L x) (fun v w => by
    obtain ⟨s1, hs1, heq1⟩ := L.toMod.exists_regAt v
    obtain ⟨s2, hs2, heq2⟩ := L.toMod.exists_regAt w
    obtain ⟨W1, hxW1, B1, a1, ha1, hB1val, hB1raw⟩ := exists_formsOnQ_zero_of_regAt hu₀ hs1
    obtain ⟨W2, hxW2, B2, a2, ha2, hB2val, hB2raw⟩ := exists_formsOnQ_zero_of_regAt hu₀ hs2
    have hv_eq : dolbAugStalkFun L x v = ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW1⟩).f 0 B1 :=
      dolbAugStalkFun_spec L x v W1 hxW1 B1 u₀ s1 a1 hu₀ hs1 heq1 ha1 (by
        filter_upwards [tendsto_pt.eventually (W1.isOpen.eventually_mem hxW1)] with t ht
        exact hB1raw t ht) (by
        filter_upwards [W1.isOpen.eventually_mem hxW1] with y hy
        exact (hB1val y hy).2.2.1)
    have hw_eq : dolbAugStalkFun L x w = ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW2⟩).f 0 B2 :=
      dolbAugStalkFun_spec L x w W2 hxW2 B2 u₀ s2 a2 hu₀ hs2 heq2 ha2 (by
        filter_upwards [tendsto_pt.eventually (W2.isOpen.eventually_mem hxW2)] with t ht
        exact hB2raw t ht) (by
        filter_upwards [W2.isOpen.eventually_mem hxW2] with y hy
        exact (hB2val y hy).2.2.1)
    have h12 : (TopSite Y).ptOver (W1 ⊓ W2) x := ⟨⟨hxW1, hxW2⟩⟩
    have hle1 : W1 ⊓ W2 ≤ W1 := inf_le_left
    have hle2 : W1 ⊓ W2 ≤ W2 := inf_le_right
    have hvw_eq : dolbAugStalkFun L x (v + w) =
        ((TopSite Y).cxGerm (dolbPre (frames L)) h12).f 0
          (restrOnQ (frames L) 0 hle1 B1 + restrOnQ (frames L) 0 hle2 B2) := by
      refine dolbAugStalkFun_spec L x (v + w) (W1 ⊓ W2) ⟨hxW1, hxW2⟩ _ u₀ (s1 + s2) (a1 + a2)
        hu₀ (hs1.add hs2) (by rw [Pi.add_apply, heq1, heq2]) (ha1.add ha2) ?_ ?_
      · have hm1 : Models x (restrOnQ (frames L) 0 hle1 B1).1 (vals u₀.val) a1 := by
          filter_upwards [tendsto_pt.eventually (W1.isOpen.eventually_mem hxW1),
            tendsto_pt.eventually ((W1 ⊓ W2).isOpen.eventually_mem ⟨hxW1, hxW2⟩)] with t ht1 ht12
          have ht12' : t.pt ∈ W1 ⊓ W2 := ht12
          change (if t.pt ∈ W1 ⊓ W2 then B1.1 t else 0) = _
          rw [ite_eq_left ht12', hB1raw t ht1]
        have hm2 : Models x (restrOnQ (frames L) 0 hle2 B2).1 (vals u₀.val) a2 := by
          filter_upwards [tendsto_pt.eventually (W2.isOpen.eventually_mem hxW2),
            tendsto_pt.eventually ((W1 ⊓ W2).isOpen.eventually_mem ⟨hxW1, hxW2⟩)] with t ht2 ht12
          have ht12' : t.pt ∈ W1 ⊓ W2 := ht12
          change (if t.pt ∈ W1 ⊓ W2 then B2.1 t else 0) = _
          rw [ite_eq_left ht12', hB2raw t ht2]
        exact hm1.add hm2
      · filter_upwards [W1.isOpen.eventually_mem hxW1, W2.isOpen.eventually_mem hxW2]
          with y hy1 hy2
        rw [Form.value_add a1 a2 y, (hB1val y hy1).2.2.1, (hB2val y hy2).2.2.1]
        have hadd : vals (s1 + s2) y = vals s1 y + vals s2 y := by
          simp only [vals, Pi.add_apply, map_add]
        rw [hadd, add_div]
    change dolbAugStalkFun L x (v + w) = dolbAugStalkFun L x v + dolbAugStalkFun L x w
    have hgerm1 : ((TopSite Y).cxGerm (dolbPre (frames L)) h12).f 0 (restrOnQ (frames L) 0 hle1 B1) =
        ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW1⟩).f 0 B1 :=
      (TopSite Y).cxGerm_map (dolbPre (frames L)) (⟨⟨hle1⟩⟩ : W1 ⊓ W2 ⟶ W1) h12 0 B1
    have hgerm2 : ((TopSite Y).cxGerm (dolbPre (frames L)) h12).f 0 (restrOnQ (frames L) 0 hle2 B2) =
        ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW2⟩).f 0 B2 :=
      (TopSite Y).cxGerm_map (dolbPre (frames L)) (⟨⟨hle2⟩⟩ : W1 ⊓ W2 ⟶ W2) h12 0 B2
    have hm : ((TopSite Y).cxGerm (dolbPre (frames L)) h12).f 0
        ((restrOnQ (frames L) 0 hle1 B1 : formsOnQ (frames L) (W1 ⊓ W2) 0) +
         (restrOnQ (frames L) 0 hle2 B2 : formsOnQ (frames L) (W1 ⊓ W2) 0)) =
        ((TopSite Y).cxGerm (dolbPre (frames L)) h12).f 0 (restrOnQ (frames L) 0 hle1 B1) +
        ((TopSite Y).cxGerm (dolbPre (frames L)) h12).f 0 (restrOnQ (frames L) 0 hle2 B2) :=
      map_add (((TopSite Y).cxGerm (dolbPre (frames L)) h12).f 0) _ _
    rw [hv_eq, hw_eq, hvw_eq]
    exact hm.trans (congrArg₂ (· + ·) hgerm1 hgerm2))

lemma dolbAugStalk_spec (L : HolLine Y) (x : Y) (v : L.toMod.ab.stalk x)
    (W : Opens Y) (hxW : x ∈ W) (B : formsOnQ (frames L) W 0) (u : (HolSheaf Y).Rawˣ)
    (s : (HolSheaf Y).Raw) (a : Form Y) (hu : L.RegAt x u) (hs : L.RegAt x s) (hsv : s x = v)
    (ha : a.HasDeg 0) (hmod : Models x B.1 (vals u.val) a)
    (hval : ∀ᶠ y in 𝓝 x, a.value y = vals s y / vals u.val y) :
    dolbAugStalk L x v = ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW⟩).f 0 B :=
  dolbAugStalkFun_spec L x v W hxW B u s a hu hs hsv ha hmod hval

lemma dolbAugStalk_cycle (L : HolLine Y) (x : Y) (v : L.toMod.ab.stalk x) :
    ((DolbCx (frames L)).stalk x).Cycle (dolbAugStalk L x v) := by
  obtain ⟨u₀, hu₀⟩ := L.exists_frame x
  obtain ⟨s, hs, heq⟩ := L.toMod.exists_regAt v
  obtain ⟨W, hxW, B, a, ha, hBval, hBraw⟩ := exists_formsOnQ_zero_of_regAt hu₀ hs
  have hv_eq : dolbAugStalk L x v = ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW⟩).f 0 B :=
    dolbAugStalk_spec L x v W hxW B u₀ s a hu₀ hs heq ha (by
      filter_upwards [tendsto_pt.eventually (W.isOpen.eventually_mem hxW)] with t ht
      exact hBraw t ht) (by
      filter_upwards [W.isOpen.eventually_mem hxW] with z hz
      exact (hBval z hz).2.2.1)
  rw [hv_eq, Cx.cycle_iff (rfl : (0 : ℤ) + 1 = 1)]
  have hdB : dbOnQ (frames L) W 0 B = 0 := by
    apply Subtype.ext; funext t
    change dbRaw (frames L) W 0 B t = 0
    by_cases ht : t.pt ∈ W
    · have hmod : Models t.pt B.1 (vals u₀.val) a := by
        filter_upwards [tendsto_pt.eventually (W.isOpen.eventually_mem ht)] with r hr
        exact hBraw r hr
      rw [dbRaw_eq (frames L) W 0 B ht ⟨u₀, (hBval t.pt ht).1, rfl⟩ hmod]
      have hdb_a : t.read (dbar a) = 0 := by
        rw [← map_zero t.read, Spot.reads_eq]
        exact (hBval t.pt ht).2.2.2
      rw [hdb_a, smul_zero]
    · exact dbRaw_notMem (frames L) W 0 B ht
  change ((DolbCx (frames L)).stalk x).d (rfl : (0 : ℤ) + 1 = 1)
      (((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW⟩).f 0 B) = 0
  have hcomm := ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW⟩).comm (rfl : (0 : ℤ) + 1 = 1) B
  rw [hcomm]
  change ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW⟩).f 1 (dbOnQ (frames L) W 0 B) = 0
  rw [hdB]
  exact map_zero _

lemma dolb_good_of_eq {F : Frames Y} {q : ℤ} {V : Opens Y}
    (f g : (TopSite Y).Fam (fun p => ((DolbCx F).stalk p).E q) V)
    (heq : ∀ p z, f p z = g p z) (hg : ((DolbCx F).sheets q).Good g) :
    ((DolbCx F).sheets q).Good f :=
  (funext fun p => funext fun z => heq p z) ▸ hg

lemma dolbAug_map_zero (L : HolLine Y) (U : (TopSite Y).Obj)
    (s : (TopSite Y).Fam (fun p => ((L.toMod.ab.single 0).stalk p).E 0) U)
    (hs : ((L.toMod.ab.single 0).sheets 0).Good s) :
    ((DolbCx (frames L)).sheets 0).Good
      (fun q z => (Cx.single.desc (dolbAugStalk L q) (dolbAugStalk_cycle L q)).f 0 (s q z)) := by
  change ((DolbCx (frames L)).sheets 0).Good (fun q z => dolbAugStalk L q (Cx.single.val (s q z)))
  have hsh : L.sheets = L.sheets.sheetGerms.sheets :=
    (Sheets.eq_of_regAt fun _ _ => SheetGerms.regAt_sheets _).symm
  have hs0 : L.sheets.sheetGerms.sheets.Good (U := U) (fun q z => Cx.single.val (s q z)) :=
    hsh ▸ (AbSh.single.val 0 L.toMod.ab 0).map hs
  apply ((DolbCx (frames L)).sheets 0).locality
  intro x hx
  obtain ⟨t, _, heq_x⟩ := hs0 x hx.down
  obtain ⟨V, hxV, hV⟩ := TopSite.exists_open_forall heq_x
  let V' : Opens Y := V ⊓ U
  have hxV' : x ∈ V' := ⟨hxV, hx.down⟩
  let jV : V' ⟶ U := ⟨⟨inf_le_right⟩⟩
  have hgood_V : L.sheets.sheetGerms.sheets.Good (U := V')
      (fun q z => Cx.single.val (s q ((TopSite Y).map jV q z))) :=
    hsh ▸ (AbSh.single.val 0 L.toMod.ab 0).map (((L.toMod.ab.single 0).sheets 0).res jV hs)
  refine ⟨V', ⟨hxV'⟩, jV, rfl, ?_⟩
  apply ((DolbCx (frames L)).sheets 0).locality
  intro q hq
  obtain ⟨sq, hsq_q, heq_q⟩ := hgood_V q hq.down
  have hsq_q' : L.RegAt q (fun y => sq y) := by
    change L.sheets.RegAt q (fun y => sq y)
    rw [hsh]
    exact (SheetGerms.regAt_sheets (g := L.sheets.sheetGerms)).mpr hsq_q
  let uq := (L.exists_frame q).choose
  have huq : L.RegAt q uq := (L.exists_frame q).choose_spec
  obtain ⟨Wq, hxq, Bq, aq, haq, hBqval, hBqraw⟩ :=
    exists_formsOnQ_zero_of_regAt (L := L) (x := q) (u₀ := uq) (s := fun y => sq y) huq hsq_q'
  obtain ⟨Wq₁, hxq₁, hWq₁⟩ := TopSite.exists_open_forall heq_q
  let Wq₀ : Opens Y := Wq ⊓ V'
  have hq₀ : q ∈ Wq₀ := ⟨hxq, hq.down⟩
  have hWq₀Wq : Wq₀ ≤ Wq := inf_le_left
  have hWq₀V' : Wq₀ ≤ V' := inf_le_right
  let Bq₀ : formsOnQ (frames L) Wq₀ 0 := restrOnQ (frames L) 0 hWq₀Wq Bq
  let Wq' : Opens Y := Wq₀ ⊓ Wq₁
  have hq' : q ∈ Wq' := ⟨hq₀, hxq₁⟩
  have hWq'Wq₀ : Wq' ≤ Wq₀ := inf_le_left
  have hWq'V' : Wq' ≤ V' := hWq'Wq₀.trans hWq₀V'
  let jWq : Wq' ⟶ V' := ⟨⟨hWq'V'⟩⟩
  let jWq₀ : Wq' ⟶ Wq₀ := ⟨⟨hWq'Wq₀⟩⟩
  let f : (TopSite Y).Fam (fun p => ((DolbCx (frames L)).stalk p).E 0) Wq' :=
    fun z hz => dolbAugStalk L z (Cx.single.val (s z ((TopSite Y).map jV z ((TopSite Y).map jWq z hz))))
  let g : (TopSite Y).Fam (fun p => ((DolbCx (frames L)).stalk p).E 0) Wq' :=
    fun z hz => ((TopSite Y).cxGerm (dolbPre (frames L)) ((TopSite Y).map jWq₀ z hz)).f 0 Bq₀
  have hfg : f = g := by
    funext z hz
    have hzWq₀ : z ∈ Wq₀ := hz.down.1
    have hzWq : z ∈ Wq := hzWq₀.1
    have hzWq₁ : z ∈ Wq₁ := hz.down.2
    have hzV' : (TopSite Y).ptOver V' z := (TopSite Y).map jWq z hz
    have hsqz : sq z = Cx.single.val (s z ((TopSite Y).map jV z hzV')) :=
      hWq₁ z hzWq₁ hzV'
    have huz : L.RegAt z uq := (hBqval z hzWq).1
    have hmod_z : Models z (restrOnQ (frames L) 0 hWq'Wq₀ Bq₀).1 (vals uq.val) aq := by
      have hmod0 : Models z Bq₀.1 (vals uq.val) aq := by
        filter_upwards [tendsto_pt.eventually (Wq.isOpen.eventually_mem hzWq),
          tendsto_pt.eventually (Wq₀.isOpen.eventually_mem hzWq₀)] with r hrWq hrWq₀
        have hrWq₀' : r.pt ∈ Wq₀ := hrWq₀
        change (if r.pt ∈ Wq₀ then Bq.1 r else 0) = _
        rw [ite_eq_left hrWq₀', hBqraw r hrWq]
      filter_upwards [hmod0, tendsto_pt.eventually (Wq'.isOpen.eventually_mem hz.down)] with r hru hrWq'
      have hrWq'' : r.pt ∈ Wq' := hrWq'
      change (if r.pt ∈ Wq' then Bq₀.1 r else 0) = _
      rw [ite_eq_left hrWq'', hru]
    have hval_z : ∀ᶠ w in 𝓝 z, aq.value w = vals (fun y => sq y) w / vals uq.val w := by
      filter_upwards [Wq.isOpen.eventually_mem hzWq] with w hw
      exact (hBqval w hw).2.2.1
    have hspec := dolbAugStalk_spec L z
      (Cx.single.val (n := 0) (A := L.toMod.ab.stalk z) (s z ((TopSite Y).map jV z hzV')))
      Wq' hz.down (restrOnQ (frames L) 0 hWq'Wq₀ Bq₀) uq
      (fun y => sq y) aq huz (hBqval z hzWq).2.1 hsqz haq hmod_z hval_z
    change dolbAugStalk L z (Cx.single.val (n := 0) (A := L.toMod.ab.stalk z)
      (s z ((TopSite Y).map jV z hzV'))) = _
    rw [hspec]
    exact (TopSite Y).cxGerm_map (dolbPre (frames L)) jWq₀ hz 0 Bq₀
  have hg : ((DolbCx (frames L)).sheets 0).Good g :=
    ((TopSite Y).cxGerm_good (dolbPre (frames L)) 0 Bq₀).res jWq₀
  rw [← hfg] at hg
  exact ⟨Wq', ⟨hq'⟩, jWq, rfl, hg⟩

/-- Canonical augmentation `(L.toMod.ab.single 0) ⟶ DolbCx (frames L)`. -/
def dolbAug (L : HolLine Y) :
    (L.toMod.ab.single 0).Hom (DolbCx (frames L)) where
  app x := Cx.single.desc (dolbAugStalk L x) (dolbAugStalk_cycle L x)
  map i U s hs := by
    by_cases hi : i = 0
    · subst hi
      exact dolbAug_map_zero L U s hs
    · have hzero_app : ∀ y, (Cx.single.desc (dolbAugStalk L y) (dolbAugStalk_cycle L y)).f i = 0 :=
        fun y => by simp [Cx.single.desc, hi]
      apply ((DolbCx (frames L)).sheets i).locality
      intro x hx
      obtain ⟨V, y, j, rfl, _, _, _⟩ :=
        ((L.toMod.ab.single 0).sheets i).exists_good_over hx (s x hx)
      let f : (TopSite Y).Fam (fun p => ((DolbCx (frames L)).stalk p).E i) V :=
        fun q z => (Cx.single.desc (dolbAugStalk L q) (dolbAugStalk_cycle L q)).f i
          (s q ((TopSite Y).map j q z))
      let g : (TopSite Y).Fam (fun p => ((DolbCx (frames L)).stalk p).E i) V := 0
      have hfg : f = g := funext fun q => funext fun z => by
        change (Cx.single.desc (dolbAugStalk L q) (dolbAugStalk_cycle L q)).f i
          (s q ((TopSite Y).map j q z)) = 0
        rw [hzero_app q, AddMonoidHom.zero_apply]
      have hg : ((DolbCx (frames L)).sheets i).Good g :=
        ((DolbCx (frames L)).sheets i).good_zero V
      rw [← hfg] at hg
      exact ⟨V, y, j, rfl, hg⟩

lemma eventually_eqAt_zero_of_dbar_eq_zero {F : Frames Y} {W₀ : Opens Y} {i : ℤ}
    {A : formsOnQ F W₀ i} (hdb0 : dbOnQ F W₀ i A = 0) {x : Y} (hxW₀ : x ∈ W₀)
    {f : Y → ℂ} {a : Form Y} (hf : F.frame f x) (ha : Models x A.1 f a) :
    ∀ᶠ y in 𝓝 x, (dbar a).EqAt (0 : Form Y ⊤) y := by
  have hev : ∀ᶠ t in around x, t.read (dbar a) = t.read (0 : Form Y ⊤) := by
    filter_upwards [tendsto_pt.eventually (F.persist hf),
      tendsto_pt.eventually (W₀.isOpen.eventually_mem hxW₀),
      tendsto_pt.eventually ha.persist] with t hft htW₀ hat
    have htW₀' : t.pt ∈ W₀ := htW₀
    have hval := dbRaw_eq F W₀ i A htW₀' hft hat
    have h0 : (dbOnQ F W₀ i A).1 t = 0 := congrFun (congrArg Subtype.val hdb0) t
    change dbRaw F W₀ i A t = 0 at h0
    rw [h0] at hval
    rw [(smul_eq_zero.mp hval.symm).resolve_left (F.ne_zero hft), map_zero]
  filter_upwards [around_iff.mp hev] with y hy
  obtain ⟨s, rfl⟩ := Spot.exists_pt y
  have h0 : (dbar a).eval s.e.symm s.y = 0 := by
    have h1 : s.read (dbar a) = 0 := by
      have := hy s rfl
      simpa [Spot.read] using this
    exact h1
  intro m p z hpz hp
  have hpz_src : p z ∈ s.e.source := by
    rw [hpz]; exact s.e.map_target s.hy
  have heq_y : s.e (p z) = s.y := by rw [hpz]; exact s.e.right_inv s.hy
  rw [eval_of_chart (dbar a) s.e hpz_src hp, heq_y, h0, map_zero]
  exact (eval_zero p z).symm

omit [CManifold Y] [T2Space Y] in
lemma around_models_to_open {x : Y} {A : Raw Y} {f : Y → ℂ} {a : Form Y}
    (h : Models x A f a) :
    ∃ W : Opens Y, (∀ y ∈ W, Models y A f a) ∧ x ∈ W :=
  around_open (eventually_around h)

lemma cxGerm_d_eq (F : Frames Y) {U : Opens Y} {x : Y} (hxU : x ∈ U) {i j : ℤ} (h : i + 1 = j)
    (A : formsOnQ F U i) :
    ((DolbCx F).stalk x).d h (((TopSite Y).cxGerm (dolbPre F) ⟨hxU⟩).f i A) =
      ((TopSite Y).cxGerm (dolbPre F) ⟨hxU⟩).f j (dbHomD F U h A) :=
  ((TopSite Y).cxGerm (dolbPre F) ⟨hxU⟩).comm h A

lemma local_dbar_on_open {F : Frames Y} {W₀ : Opens Y} {i : ℤ} (hi : 0 < i)
    (A : formsOnQ F W₀ i) (hdb0 : dbOnQ F W₀ i A = 0) {x : Y} (hxW₀ : x ∈ W₀) :
    ∃ (W : Opens Y) (_ : x ∈ W) (hW : W ≤ W₀) (B : formsOnQ F W (i - 1)),
      dbHomD F W (sub_add_cancel i 1) B = restrOnQ F i hW A := by
  obtain ⟨s, hs⟩ := Spot.exists_pt x
  obtain ⟨f, a, hf_s, ha_mod_s, ha_type⟩ := A.2.2.2 s (hs.symm ▸ hxW₀)
  have hf : F.frame f x := hs ▸ hf_s
  have ha_mod : Models x A.1 f a := hs ▸ ha_mod_s
  have hdb_ev : ∀ᶠ y in 𝓝 x, (dbar a).EqAt (0 : Form Y ⊤) y :=
    eventually_eqAt_zero_of_dbar_eq_zero hdb0 hxW₀ hf ha_mod
  obtain ⟨W₁₀, hW₁₀, hxW₁₀⟩ := around_open hdb_ev
  let W₁ : Opens Y := W₀ ⊓ W₁₀
  have hxW₁ : x ∈ W₁ := ⟨hxW₀, hxW₁₀⟩
  have hd_restr : dbar (restr (le_top : W₁ ≤ ⊤) a) = 0 := by
    apply Form.ext_of_eqAt
    intro y hy
    rw [dbar_restr]
    intro m p z hpz hp
    rw [eval_restr ⟨hp, hpz.symm ▸ hy⟩, hW₁₀ hy.2 hpz hp, eval_zero (U := (⊤ : Opens Y)), eval_zero (U := W₁)]
  obtain ⟨W₂, hW₂W₁, hxW₂, β, hβ_type, hβ_dbar⟩ :=
    Form.local_dbar (by simpa using ha_type.restr (le_top : W₁ ≤ ⊤)) hd_restr hi hxW₁
  obtain ⟨n, e, hex⟩ := CManifold.exists_dim x
  let W₃ : Opens Y := W₂ ⊓ e.openSource
  have hxW₃ : x ∈ W₃ := ⟨hxW₂, hex⟩
  obtain ⟨W₄, hxW₄, hW₄W₃, b_cut, hb_sm, hb_ts, hb1, hb0⟩ := exists_bump_cutoff hxW₃
  have hb_tsW₂ : tsupport b_cut ⊆ (W₂ : Set Y) := hb_ts.trans inf_le_left
  have hb_c_sm : SmoothOn (fun y => (b_cut y : ℂ)) (⊤ : Opens Y) := fun y _ => (hb_sm y).ofReal
  have hb_c_not : ∀ y, y ∉ tsupport b_cut → ∀ᶠ z in 𝓝 y, (b_cut z : ℂ) = 0 := fun y hy => by
    filter_upwards [hb0 y hy] with z hz; simp [hz]
  let b : Form Y := Form.ofEval (fun _ p t => (b_cut (p t) : ℂ) • β.eval p t)
    { smooth := fun {m p t} hp => by
        have hsm_b : ContDiffAt ℝ ∞ (fun z => (b_cut (p z) : ℂ)) t :=
          ((hb_c_sm trivial).comp hp.1).contDiffAt
        by_cases hW₂t : p t ∈ W₂
        · exact hsm_b.smul (β.contDiffAt_eval ⟨hp.1, hW₂t⟩)
        · have hnot : p t ∉ tsupport b_cut := fun hm => hW₂t (hb_tsW₂ hm)
          have h0 : (fun z => (b_cut (p z) : ℂ) • β.eval p z) =ᶠ[𝓝 t] 0 := by
            filter_upwards [hp.1.continuousAt.eventually (hb_c_not (p t) hnot)] with z hz
            rw [hz, zero_smul]; rfl
          exact (contDiffAt_const (c := (0 : Ext (Cn m)))).congr_of_eventuallyEq h0
      congr := fun {m p₁ p₂ t} _ he => by
        rw [he.self_of_nhds, β.eval_congr he]
      comp := fun {m k q g s} hp hg => by
        by_cases ht : q (g s) ∈ W₂
        · have hqW₂ : Tests W₂ q (g s) := ⟨hp.1, ht⟩
          rw [β.eval_comp hqW₂ hg, map_smul]
          rfl
        · have hnot : q (g s) ∉ tsupport b_cut := fun hm => ht (hb_tsW₂ hm)
          have hzero : (b_cut (q (g s)) : ℂ) • β.eval q (g s) = 0 := by
            rw [(hb_c_not (q (g s)) hnot).self_of_nhds, zero_smul]
          have hzero' : (b_cut ((q ∘ g) s) : ℂ) • β.eval (q ∘ g) s = 0 := by
            rw [show (q ∘ g) s = q (g s) from rfl, show (q ∘ g) = fun z => q (g z) from rfl,
              eval_invalid β (U := W₂) (p := fun z => q (g z)) (t := s) (fun h => ht h.mem),
              smul_zero]
          rw [hzero, map_zero]
          exact hzero' }
  have hb_eval : ∀ {m : ℕ} (p : Cn m → Y) (t : Cn m), Tests (⊤ : Opens Y) p t →
      b.eval p t = (b_cut (p t) : ℂ) • β.eval p t := by
    intro m p t hp
    dsimp only [b]
    exact Form.eval_ofEval _ _ hp
  have hb_deg : b.HasDeg (0 + (i - 1)) := by
    apply Form.ext
    intro m p t hp
    rw [Form.eval_scale 2 b p t, Form.eval_smul, hb_eval p t hp, map_smul]
    by_cases hW₂t : p t ∈ W₂
    · have hβd : (Ext.scale 2) (β.eval p t) = ((2 : ℂ) ^ (0 + (i - 1))) • β.eval p t :=
        hβ_type.deg.eval p t
      rw [hβd, smul_comm]
    · rw [eval_invalid β (fun h => hW₂t h.mem), map_zero, smul_zero, smul_zero]
  have hb_hdeg : b.HasHDeg 0 := by
    apply Form.ext_hol
    intro m p t hq hp
    rw [Form.eval_twist 2 1 b hq, Form.eval_smul, hb_eval p t hp, map_smul]
    by_cases hW₂t : p t ∈ W₂
    · have hβh : (Ext.twist 2 1) (β.eval p t) = ((2 : ℂ) ^ (0 : ℤ)) • β.eval p t :=
        (hβ_type.eval hq).hdeg
      rw [hβh, smul_comm]
    · rw [eval_invalid β (fun h => hW₂t h.mem), map_zero, smul_zero, smul_zero]
  have hb_type : b.HasType 0 (i - 1) := ⟨hb_deg, hb_hdeg⟩
  have hdb_b : ∀ y ∈ W₄, (dbar b).EqAt a y := by
    intro y hyW₄
    have hyW₃ : y ∈ W₃ := hW₄W₃ hyW₄
    have hyW₂ : y ∈ W₂ := hyW₃.1
    have hySrc : y ∈ e.source := hyW₃.2
    have hχ_ev : (fun z => (b_cut (e.symm z) : ℂ)) =ᶠ[𝓝 (e y)] (fun _ => 1) := by
      filter_upwards [(e.symm.continuousAt (e.map_source hySrc)).eventually
        (W₄.isOpen.eventually_mem (by rw [e.left_inv hySrc]; exact hyW₄))] with z hz
      rw [hb1 (e.symm z) hz, Complex.ofReal_one]
    have hev_b : b.eval e.symm =ᶠ[𝓝 (e y)] β.eval e.symm := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hySrc), hχ_ev] with z hz hz1
      rw [hb_eval e.symm z (Tests.top (e.symm_regAt hz).smoothAt)]
      rw [hz1, one_smul]
    have hdb_eq : Ext.dbar (b.eval e.symm) (e y) = Ext.dbar (β.eval e.symm) (e y) := by
      let bas := complexFinBasis (Cn n)
      rw [Ext.dbar_eq bas (b.eval e.symm) (e y), Ext.dbar_eq bas (β.eval e.symm) (e y)]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [hev_b.fderiv_eq]
    have hdb_g : Ext.dbar (β.eval e.symm) (e y) = a.eval e.symm (e y) := by
      have ht2 : Tests W₂ e.symm (e y) :=
        e.tests_imageOpen (e.mapsTo_imageOpen hySrc hyW₂)
      have h1 := eval_dbar β (e.symm_regAt (e.map_source hySrc)) ht2
      have h2 : (dbar β).eval e.symm (e y) = a.eval e.symm (e y) := by
        rw [hβ_dbar, eval_restr ht2,
          eval_restr (e.tests_imageOpen (e.mapsTo_imageOpen hySrc (hW₂W₁ hyW₂)))]
      exact h1.symm.trans h2
    intro m p t hpt hp
    have hpt_src : p t ∈ e.source := hpt.symm ▸ hySrc
    have htest_symm : Tests (⊤ : Opens Y) e.symm (e y) :=
      Tests.top (e.symm_regAt (e.map_source hySrc)).smoothAt
    rw [eval_of_chart (dbar b) e hpt_src hp, eval_of_chart a e hpt_src hp, hpt,
      eval_dbar b (e.symm_regAt (e.map_source hySrc)) htest_symm,
      hdb_eq, hdb_g]
  obtain ⟨Wm, hAm, hxWm⟩ := around_models_to_open ha_mod
  obtain ⟨Wf, hWf, hxWf⟩ := around_open (F.persist hf)
  let W₅ : Opens Y := W₄ ⊓ Wm ⊓ Wf
  have hxW₅ : x ∈ W₅ := ⟨⟨hxW₄, hxWm⟩, hxWf⟩
  have hW₅W₄ : W₅ ≤ W₄ := fun _ hy => hy.1.1
  have hW₅W₀ : W₅ ≤ W₀ := fun y hy => (hW₂W₁ (hW₄W₃ (hW₅W₄ hy)).1).1
  have hfW₅ : ∀ y ∈ W₅, F.frame f y := fun _ hy => hWf hy.2
  obtain ⟨B, hBraw⟩ := mk_formsOnQ_of_frame (W := W₅) hfW₅ hb_type
  refine ⟨W₅, hxW₅, hW₅W₀, B, ?_⟩
  have hcast : ∀ {j k : ℤ} (hjk : j + 1 = k) (C : formsOnQ F W₅ j) (D : formsOnQ F W₅ k),
      (∀ t : Spot Y, (dbOnQ F W₅ j C).1 t = D.1 t) → dbHomD F W₅ hjk C = D := by
    rintro j _ rfl C D h
    change dbOnQ F W₅ j C = D
    exact Subtype.ext (funext h)
  apply hcast (sub_add_cancel i 1) B (restrOnQ F i hW₅W₀ A)
  intro t
  change dbRaw F W₅ (i - 1) B t = if t.pt ∈ W₅ then A.1 t else 0
  by_cases ht : t.pt ∈ W₅
  · have hmodB : Models t.pt B.1 f b := by
      filter_upwards [tendsto_pt.eventually (W₅.isOpen.eventually_mem ht)] with r hr
      exact hBraw r hr
    have hmodA : Models t.pt A.1 f a := hAm t.pt ht.1.2
    rw [ite_eq_left ht, dbRaw_eq F W₅ (i - 1) B ht (hfW₅ t.pt ht) hmodB, around_self hmodA]
    exact congrArg (f t.pt • ·) ((Spot.reads_eq t).mpr (hdb_b t.pt (hW₅W₄ ht)))
  · rw [ite_eq_right ht, dbRaw_notMem F W₅ (i - 1) B ht]

lemma cx_qiso_of_resolution {A : Type*} [AddCommGroup A] {k : ℤ} {X : Cx}
    (f : Cx.single k A ⟶ₖ X) (h : X.IsGE k)
    (inj : Function.Injective (f.f k))
    (ker : ∀ x, X.Cycle x → ∃ a, f.f k a = x)
    (ex : ∀ i, i ≠ k → ∀ x : X.E i, X.Cycle x → X.Bdry x) :
    f.Qiso := by
  intro i
  by_cases e : i = k
  · subst i
    constructor
    · rw [f.H_inj_iff]
      rintro x _ ⟨y, hy⟩
      have := h (k - 1) (by omega)
      rw [Subsingleton.elim y 0, map_zero] at hy
      rw [inj (hy.symm.trans (map_zero _).symm)]
      exact Cx.bdry_zero
    · rw [f.H_surj_iff]
      intro x hx
      obtain ⟨a, rfl⟩ := ker x hx
      exact ⟨a, Cx.single.cycle a, by simp⟩
  · have := Cx.single.subsingleton (A := A) e
    have := Cx.exact_iff.mpr (ex i e)
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩

lemma dolbAug_qiso (L : HolLine Y) : (dolbAug L).Qiso := by
  intro x
  let f := (dolbAug L).app x
  refine cx_qiso_of_resolution f (dolb_isGE (frames L) x) ?_ ?_ ?_
  · intro a b hab
    have ha : f.f 0 a = dolbAugStalk L x (Cx.single.val a) := by
      change (Cx.single.desc (dolbAugStalk L x) (dolbAugStalk_cycle L x)).f 0 a = _
      rw [Cx.single.desc_f, AddMonoidHom.comp_apply]
    have hb : f.f 0 b = dolbAugStalk L x (Cx.single.val b) := by
      change (Cx.single.desc (dolbAugStalk L x) (dolbAugStalk_cycle L x)).f 0 b = _
      rw [Cx.single.desc_f, AddMonoidHom.comp_apply]
    rw [ha, hb] at hab
    have hst : dolbAugStalk L x (Cx.single.val a - Cx.single.val b) = 0 := by
      rw [map_sub, hab, sub_self]
    let v : HolOs x := Cx.single.val a - Cx.single.val b
    obtain ⟨u₀, hu₀⟩ := L.exists_frame x
    obtain ⟨s, hsx, heq⟩ := L.toMod.exists_regAt v
    obtain ⟨W, hxW, B, α, hα, hBval, hBraw⟩ := exists_formsOnQ_zero_of_regAt hu₀ hsx
    have hv_eq : dolbAugStalk L x v =
        ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW⟩).f 0 B :=
      dolbAugStalk_spec L x v W hxW B u₀ s α hu₀ hsx heq hα (by
        filter_upwards [tendsto_pt.eventually (W.isOpen.eventually_mem hxW)] with t ht
        exact hBraw t ht) (by
        filter_upwards [W.isOpen.eventually_mem hxW] with z hz
        exact (hBval z hz).2.2.1)
    rw [hv_eq] at hst
    obtain ⟨W', hxW', _, _, hAB⟩ :=
      (dolb_cxGerm_eq_iff (frames L) hxW hxW 0 B 0).mp (hst.trans (map_zero _).symm)
    have hev0 : ∀ᶠ z in 𝓝 x, α.value z = 0 := by
      have hev_ar : ∀ᶠ t in around x, t.read α = t.read (0 : Form Y ⊤) := by
        filter_upwards [tendsto_pt.eventually (W.isOpen.eventually_mem hxW),
          tendsto_pt.eventually (W'.isOpen.eventually_mem hxW')] with t htW htW'
        have htW'' : t.pt ∈ W' := htW'
        have h0 : B.1 t = 0 := by
          have h1 := congrArg (fun C : formsOnQ (frames L) W' 0 => C.1 t) hAB
          change (if t.pt ∈ W' then B.1 t else 0) = (if t.pt ∈ W' then 0 else 0) at h1
          rwa [ite_eq_left htW'', ite_eq_left htW''] at h1
        rw [hBraw t htW] at h0
        have hrt : t.read α = 0 := (smul_eq_zero.mp h0).resolve_left (vals_ne u₀ t.pt)
        rw [hrt, map_zero]
      filter_upwards [around_read.mp hev_ar] with z hz
      exact value_eq_zero_of_zeroAt hα hz
    have hs_ev0 : vals s =ᶠ[𝓝 x] 0 := by
      filter_upwards [W.isOpen.eventually_mem hxW, hev0] with z hz1 hz2
      have h1 := (hBval z hz1).2.2.1
      rw [hz2] at h1
      exact (div_eq_zero_iff.mp h1.symm).resolve_right (vals_ne u₀ z)
    have hzero_vals : (0 : Y → ℂ) =ᶠ[𝓝 x] vals (0 : (HolSheaf Y).Raw) :=
      Eventually.of_forall fun z => by simp [vals]
    have hs0 : s x = 0 := unique_vals hsx (L.regAt_zero x) (hs_ev0.trans hzero_vals)
    have hv0 : v = 0 := heq.symm.trans hs0
    exact sub_eq_zero.mp (Cx.single.ext hv0)
  · intro c hc
    obtain ⟨U, ⟨hxU⟩, A, rfl⟩ := (TopSite Y).cxGerm_surj (dolbPre (frames L)) 0 c
    have hdb : ((DolbCx (frames L)).stalk x).d (rfl : (0 : ℤ) + 1 = 1)
        (((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxU⟩).f 0 A) = 0 := hc.d_zero rfl
    have hd_eq : ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxU⟩).f 1 (dbOnQ (frames L) U 0 A) = 0 :=
      (cxGerm_d_eq (frames L) hxU (rfl : (0 : ℤ) + 1 = 1) A).symm.trans hdb
    obtain ⟨W₀, hxW₀, j₀, _, hA0⟩ := ((TopSite Y).cxGerm_eq (dolbPre (frames L)) ⟨hxU⟩ 1 _ 0).mp
      (hd_eq.trans (map_zero _).symm)
    have hW₀U : W₀ ≤ U := j₀.down.down
    have hdb0 : dbOnQ (frames L) W₀ 0 (restrOnQ (frames L) 0 hW₀U A) = 0 := by
      have h1 := dbHomD_restrOnQ (frames L) hW₀U (rfl : (0 : ℤ) + 1 = 1) A
      change dbOnQ (frames L) W₀ 0 (restrOnQ (frames L) 0 hW₀U A) =
        restrOnQ (frames L) 1 hW₀U (dbOnQ (frames L) U 0 A) at h1
      have hA0' : restrOnQ (frames L) 1 hW₀U (dbOnQ (frames L) U 0 A) = 0 :=
        hA0.trans (map_zero _)
      rw [h1, hA0']
    have hxW₀' : x ∈ W₀ := hxW₀.down
    obtain ⟨s, hs⟩ := Spot.exists_pt x
    obtain ⟨f, a, hf_s, ha_mod_s, ha_type⟩ :=
      (restrOnQ (frames L) 0 hW₀U A).2.2.2 s (hs.symm ▸ hxW₀')
    have hf : (frames L).frame f x := hs ▸ hf_s
    have ha_mod : Models x (restrOnQ (frames L) 0 hW₀U A).1 f a := hs ▸ ha_mod_s
    have hdb_ev : ∀ᶠ y in 𝓝 x, (dbar a).EqAt (0 : Form Y ⊤) y :=
      eventually_eqAt_zero_of_dbar_eq_zero hdb0 hxW₀' hf ha_mod
    obtain ⟨W₁₀, hW₁₀, hxW₁₀⟩ := around_open hdb_ev
    obtain ⟨u₀, hu₀⟩ := L.exists_frame x
    obtain ⟨v, dv, hveq, hdv⟩ := extend_hol ((frames L).ratio hf ⟨u₀, hu₀, rfl⟩)
    obtain ⟨Wdv, hdvW, hxdv⟩ := around_open hdv
    obtain ⟨Wu, hxWu, huWu⟩ := TopSite.exists_open_forall hu₀.eventually
    let W₁ : Opens Y := W₀ ⊓ W₁₀ ⊓ Wdv ⊓ Wu
    have hxW₁ : x ∈ W₁ := ⟨⟨⟨hxW₀', hxW₁₀⟩, hxdv⟩, hxWu⟩
    have hW₁W₀ : W₁ ≤ W₀ := fun _ hy => hy.1.1.1
    have hW₁W₁₀ : W₁ ≤ W₁₀ := fun _ hy => hy.1.1.2
    have hW₁Wdv : W₁ ≤ Wdv := fun _ hy => hy.1.2
    have hW₁Wu : W₁ ≤ Wu := fun _ hy => hy.2
    have hd_restr : dbar (restr (le_top : W₁ ≤ ⊤) a) = 0 := by
      apply Form.ext_of_eqAt
      intro y hy
      rw [dbar_restr]
      intro m p z hpz hp
      rw [eval_restr ⟨hp, hpz.symm ▸ hy⟩, hW₁₀ hy.1.1.2 hpz hp, eval_zero (U := (⊤ : Opens Y)), eval_zero (U := W₁)]
    have hhol_val : HolOn (restr (le_top : W₁ ≤ ⊤) a).value W₁ :=
      Form.HasDeg.dbar_eq_zero_iff (by simpa using ha_type.deg.restr le_top) |>.mp hd_restr
    have hhol_a : HolAt a.value x := (hhol_val hxW₁).congr (by
      filter_upwards [W₁.isOpen.eventually_mem hxW₁] with y hy
      exact value_restr _ _ hy)
    have hdbv_restr : dbar (restr (le_top : W₁ ≤ ⊤) v) = 0 := by
      rw [dbar_restr]
      apply Form.ext_of_eqAt; intro y hy m p z hpz hp
      rw [eval_restr ⟨hp, hpz.symm ▸ hy⟩, hdvW (hW₁Wdv hy) hpz hp,
        eval_zero (U := W₁), eval_zero (U := (⊤ : Opens Y))]
    have hv_hol_x : HolAt v.value x :=
      (((Form.HasDeg.dbar_eq_zero_iff (dv.restr le_top)).mp hdbv_restr) hxW₁).congr (by
        filter_upwards [W₁.isOpen.eventually_mem hxW₁] with z hz
        exact value_restr le_top v hz)
    have hhol_a_x : HolAt a.value x := (hhol_val hxW₁).congr (by
      filter_upwards [W₁.isOpen.eventually_mem hxW₁] with y hy
      exact value_restr le_top a hy)
    have hg_hol_x : HolAt (fun y => v.value y * a.value y) x := hv_hol_x.mul hhol_a_x
    let sec : (HolSheaf Y).Raw := HolSheaf.germ (fun y => v.value y * a.value y) * u₀.val
    have hsec_reg : L.RegAt x sec := hu₀.left_mul (HolSheaf.regAt_germ hg_hol_x)
    let germ_g : (Cx.single (0 : ℤ) (L.toMod.ab.stalk x)).E 0 := Cx.single.mk 0 (sec x)
    refine ⟨germ_g, ?_⟩
    change (Cx.single.desc (dolbAugStalk L x) (dolbAugStalk_cycle L x)).f 0 germ_g = _
    rw [Cx.single.desc_f, AddMonoidHom.comp_apply, Cx.single.val_mk]
    have hcg : ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxU⟩).f 0 A =
        ((TopSite Y).cxGerm (dolbPre (frames L)) hxW₀).f 0 (restrOnQ (frames L) 0 hW₀U A) :=
      ((TopSite Y).cxGerm_map (dolbPre (frames L)) j₀ hxW₀ 0 A).symm
    rw [hcg]
    have ha_deg : a.HasDeg 0 := by simpa using ha_type.deg
    have hva_deg : (v * a).HasDeg 0 := by simpa using (dv.type_zero.mul ha_deg.type_zero).deg
    refine dolbAugStalk_spec L x (sec x) W₀ hxW₀' (restrOnQ (frames L) 0 hW₀U A) u₀ sec (v * a)
      hu₀ hsec_reg rfl hva_deg ?_ ?_
    · have hsw : Models x (restrOnQ (frames L) 0 hW₀U A).1 (vals u₀.val) (v * a) :=
        ha_mod.switch (g := vals u₀.val) dv (by
          filter_upwards [hveq, (frames L).ne ⟨u₀, hu₀, rfl⟩] with z hz hne
          rw [hz, Pi.div_apply, mul_div_cancel₀ _ hne])
      filter_upwards [hsw, tendsto_pt.eventually (W₀.isOpen.eventually_mem hxW₀')] with t ht htW₀
      have htW₀' : t.pt ∈ W₀ := htW₀
      have ht' : (if t.pt ∈ W₀ then A.1 t else 0) = vals u₀.val t.pt • t.read (v * a) := ht
      rw [ite_eq_left htW₀'] at ht'
      change (if t.pt ∈ W₀ then A.1 t else 0) = vals u₀.val t.pt • t.read (v * a)
      rw [ite_eq_left htW₀']
      exact ht'
    · filter_upwards [hg_hol_x.eventually] with y hyg
      rw [value_mul_deg_zero dv ha_deg]
      have hval_g : vals sec y = v.value y * a.value y * vals u₀.val y := by
        change HolRing.value (HolSheaf.germ (fun z => v.value z * a.value z) y * u₀.val y) = _
        rw [map_mul, show HolRing.value (HolSheaf.germ (fun z => v.value z * a.value z) y) =
          v.value y * a.value y from value_holGerm hyg]
        rfl
      change v.value y * a.value y = vals sec y / vals u₀.val y
      rw [hval_g, mul_div_cancel_right₀ _ (vals_ne u₀ y)]
  · intro i hi c hc
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have : Subsingleton (((DolbCx (frames L)).stalk x).E i) := dolb_isGE (frames L) x i hlt
      rw [Subsingleton.elim c 0]
      exact Cx.bdry_zero
    · obtain ⟨U, ⟨hxU⟩, A, rfl⟩ := (TopSite Y).cxGerm_surj (dolbPre (frames L)) i c
      have hd_eq : ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxU⟩).f (i + 1)
          (dbOnQ (frames L) U i A) = 0 :=
        (cxGerm_d_eq (frames L) hxU (rfl : i + 1 = i + 1) A).symm.trans (hc.d_zero rfl)
      obtain ⟨W₀, hxW₀, j₀, _, hA0⟩ :=
        ((TopSite Y).cxGerm_eq (dolbPre (frames L)) ⟨hxU⟩ (i + 1) _ 0).mp
          (hd_eq.trans (map_zero _).symm)
      have hW₀U : W₀ ≤ U := j₀.down.down
      have hdb0 : dbOnQ (frames L) W₀ i (restrOnQ (frames L) i hW₀U A) = 0 := by
        have h1 := dbHomD_restrOnQ (frames L) hW₀U (rfl : i + 1 = i + 1) A
        change dbOnQ (frames L) W₀ i (restrOnQ (frames L) i hW₀U A) =
          restrOnQ (frames L) (i + 1) hW₀U (dbOnQ (frames L) U i A) at h1
        have hA0' : restrOnQ (frames L) (i + 1) hW₀U (dbOnQ (frames L) U i A) = 0 :=
          hA0.trans (map_zero _)
        rw [h1, hA0']
      have hxW₀' : x ∈ W₀ := hxW₀.down
      obtain ⟨W₂, hxW₂, hW₂W₀, B, hBA⟩ := local_dbar_on_open hgt
        (restrOnQ (frames L) i hW₀U A) hdb0 hxW₀'
      rw [Cx.bdry_iff (sub_add_cancel i 1)]
      refine ⟨((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW₂⟩).f (i - 1) B, ?_⟩
      rw [cxGerm_d_eq (frames L) hxW₂ (sub_add_cancel i 1) B, hBA]
      have h1 : ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxW₂⟩).f i
          (restrOnQ (frames L) i hW₂W₀ (restrOnQ (frames L) i hW₀U A)) =
          ((TopSite Y).cxGerm (dolbPre (frames L)) hxW₀).f i (restrOnQ (frames L) i hW₀U A) :=
        (TopSite Y).cxGerm_map (dolbPre (frames L)) (⟨⟨hW₂W₀⟩⟩ : W₂ ⟶ W₀) ⟨hxW₂⟩ i _
      have h2 : ((TopSite Y).cxGerm (dolbPre (frames L)) hxW₀).f i
          (restrOnQ (frames L) i hW₀U A) =
          ((TopSite Y).cxGerm (dolbPre (frames L)) ⟨hxU⟩).f i A :=
        (TopSite Y).cxGerm_map (dolbPre (frames L)) j₀ hxW₀ i A
      exact h1.trans h2

/-- If every global `∂̄`-closed `(0, 1)` form with values in `frames L` is `∂̄`-exact, then
`L.toMod.ab.H 1 = 0`. -/
theorem subsingleton_H_one_of_dolb [ParacompactSpace Y] (L : HolLine Y)
    (hex : ∀ α : formsOnQ (frames L) ⊤ 1, dbOnQ (frames L) ⊤ 1 α = 0 →
      ∃ γ : formsOnQ (frames L) ⊤ 0, dbOnQ (frames L) ⊤ 0 γ = α) :
    Subsingleton (L.toMod.ab.H 1) := by
  have hsub_pre : Subsingleton (((dolbPre (frames L)).obj (op (⊤ : Opens Y))).H 1) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Cx.cl_surj a
    obtain ⟨b, hb, rfl⟩ := Cx.cl_surj b
    rw [Cx.cl_eq_cl ha hb]
    have hab_cyc : ((dolbPre (frames L)).obj (op (⊤ : Opens Y))).Cycle (a - b) := ha.sub hb
    have hdb0 : dbOnQ (frames L) ⊤ 1 (a - b) = 0 :=
      (Cx.cycle_iff (rfl : (1 : ℤ) + 1 = 1 + 1) (a - b)).mp hab_cyc
    obtain ⟨γ, hγ⟩ := hex (a - b) hdb0
    exact ⟨γ, hγ⟩
  have hq_sec : (dolbToSec (frames L) ⊤).Qiso := dolbToSec_qiso (frames L) ⊤
  have hbij_sec : Bijective ((dolbToSec (frames L) ⊤).H 1) := hq_sec 1
  have hsub_yon : Subsingleton (((DolbCx (frames L)).sectionCx ((TopSite Y).yon ⊤)).H 1) :=
    (AddEquiv.ofBijective ((dolbToSec (frames L) ⊤).H 1) hbij_sec).toEquiv.symm.subsingleton
  let e_top : (Sh.const (TopSite Y) Unit).Hom ((TopSite Y).yon ⊤) :=
    { app := fun _ _ => ⟨trivial⟩
      map := Sheets.map_from_const fun _ => fun U => (TopSite Y).chart_good (⟨⟨le_top⟩⟩ : U ⟶ ⊤) }
  let e_inv : ((TopSite Y).yon ⊤).Hom (Sh.const (TopSite Y) Unit) :=
    { app := fun _ _ => ()
      map := fun _ _ _ => Sheets.global_const (TopSite Y) () _ }
  let res_top : (DolbCx (frames L)).sectionCx ((TopSite Y).yon ⊤) ⟶ₖ
      (DolbCx (frames L)).sectionCx (Sh.const (TopSite Y) Unit) :=
    (CxSh.Arrow.id (DolbCx (frames L))).onSection (Sh.Piece.ofHom e_top)
  let res_inv : (DolbCx (frames L)).sectionCx (Sh.const (TopSite Y) Unit) ⟶ₖ
      (DolbCx (frames L)).sectionCx ((TopSite Y).yon ⊤) :=
    (CxSh.Arrow.id (DolbCx (frames L))).onSection (Sh.Piece.ofHom e_inv)
  have hcomp_inv : res_top.comp res_inv = Cx.Hom.id _ := by
    ext q s
    apply CxSh.section_ext
    intro x hx
    rfl
  have hcomp_top : res_inv.comp res_top = Cx.Hom.id _ := by
    ext q s
    apply CxSh.section_ext
    intro x hx
    have hsub_y : ∀ u v : ((TopSite Y).yon ⊤).carrier x, u = v := fun ⟨_⟩ ⟨_⟩ => rfl
    exact congrArg (fun u => ((DolbCx (frames L)).sectionEval ((TopSite Y).yon ⊤) x u).f q s)
      (hsub_y _ hx)
  have hbij_top : Bijective (res_top.H 1) := by
    constructor
    · intro a b hab
      have h1 := congrArg (res_inv.H 1) hab
      have hl : (res_inv.H 1).comp (res_top.H 1) = AddMonoidHom.id _ := by
        rw [← Cx.Hom.comp_H, hcomp_top, Cx.Hom.id_H]
      have ha : ((res_inv.H 1).comp (res_top.H 1)) a = a := congrFun (congrArg DFunLike.coe hl) a
      have hb : ((res_inv.H 1).comp (res_top.H 1)) b = b := congrFun (congrArg DFunLike.coe hl) b
      rw [← ha, ← hb]; exact h1
    · intro b
      refine ⟨res_inv.H 1 b, ?_⟩
      have hr : (res_top.H 1).comp (res_inv.H 1) = AddMonoidHom.id _ := by
        rw [← Cx.Hom.comp_H, hcomp_inv, Cx.Hom.id_H]
      exact congrFun (congrArg DFunLike.coe hr) b
  have hsub_const : Subsingleton (((DolbCx (frames L)).sectionCx (Sh.const (TopSite Y) Unit)).H 1) :=
    ⟨fun a b => by
      obtain ⟨a', rfl⟩ := hbij_top.2 a
      obtain ⟨b', rfl⟩ := hbij_top.2 b
      exact congrArg (res_top.H 1) (hsub_yon.elim a' b')⟩
  have hq_into : (DolbCx (frames L)).intoRsections.Qiso :=
    (dolb_soft (frames L)).qiso_intoRsections (dolb_boundedBelow (frames L))
  have hbij_into : Bijective ((DolbCx (frames L)).intoRsections.H 1) := hq_into 1
  have hsub_R : Subsingleton (((DolbCx (frames L)).Rsections).H 1) :=
    ⟨fun a b => by
      obtain ⟨a', rfl⟩ := hbij_into.2 a
      obtain ⟨b', rfl⟩ := hbij_into.2 b
      exact congrArg ((DolbCx (frames L)).intoRsections.H 1) (hsub_const.elim a' b')⟩
  have hq_rg : (dolbAug L).rg.Qiso := (dolbAug_qiso L).rg
  have hbij_rg : Bijective ((dolbAug L).rg.H 1) := hq_rg 1
  have hsub_sing : Subsingleton (((L.toMod.ab.single 0).Rsections).H 1) :=
    ⟨fun a b => hbij_rg.1 (hsub_R.elim ((dolbAug L).rg.H 1 a) ((dolbAug L).rg.H 1 b))⟩
  let e_shift : (((L.toMod.ab.single 0).Rsections).H 1) ≃+ (L.toMod.ab.H 1) :=
    L.toMod.ab.shiftEquiv (add_zero 1)
  exact ⟨fun a b => e_shift.symm.injective (hsub_sing.elim (e_shift.symm a) (e_shift.symm b))⟩

end DolbCx

/-! ### Part 3: Negative-curvature Kodaira–Nakano vanishing for `(0, 1)`-forms on complex surfaces -/

section NegKodaira

open Complex (I)
open scoped ComplexOrder ComplexConjugate

/-- Negative-curvature Kodaira setting: a holomorphic frame bundle `L` whose curvature is `-ω.form`
for a Kähler form `ω`. -/
structure NegSetting {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [T2Space Y] (L : Frames Y) where
  ω : KForm Y
  φ : Y → ℝ
  metric : L.Represents φ (-ω.form)

/-- A holomorphic line bundle `B` and its inverse `1 / B`. -/
lemma frames_inv_eq_zpow {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [T2Space Y]
    (B : HolLine Y) : frames (1 / B) = (frames B).zpow (-1) := by
  have hf : (frames (1 / B)).frame = ((frames B).zpow (-1)).frame := by
    funext f x
    refine propext ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      rw [one_div] at hu
      refine ⟨vals (u⁻¹).val, ⟨u⁻¹, ?_, rfl⟩, ?_⟩
      · have h := LineBundle.RegAt.inv hu
        rwa [inv_inv] at h
      · funext y
        rw [vals_inv, Pi.inv_apply, zpow_neg_one, inv_inv]
    · rintro ⟨g, ⟨u, hu, rfl⟩, rfl⟩
      rw [one_div]
      refine ⟨u⁻¹, LineBundle.RegAt.inv hu, ?_⟩
      funext y
      rw [vals_inv, Pi.inv_apply, zpow_neg_one]
  cases h1 : frames (1 / B)
  cases h2 : (frames B).zpow (-1)
  simp only [h1, h2] at hf
  congr

/-- A positive `Setting (frames B)` immediately induces a `NegSetting (frames (1 / B))`. -/
lemma negSetting_of_setting {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [T2Space Y]
    {B : HolLine Y} (t : Setting (frames B)) : Nonempty (NegSetting (frames (1 / B))) := by
  have hm : (frames B).HasMetric t.ω.form := ⟨t.φ, t.metric⟩
  have hm1 : ((frames B).zpow (-1)).HasMetric ((-1 : ℤ) • t.ω.form) := hm.zpow (-1)
  rw [neg_one_zsmul] at hm1
  obtain ⟨φ, hφ⟩ := hm1
  rw [← frames_inv_eq_zpow B] at hφ
  exact ⟨⟨t.ω, φ, hφ⟩⟩

section NegAdjoint

variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [T2Space Y]
variable {L : Frames Y}

omit [T2Space Y] in
/-- Transport operators on `L.forms` modeled in a twisted frame `F f`. -/
private lemma negTransport (L : Frames Y) (F : (Y → ℂ) → Y → ℂ)
    (test : ∀ A, A ∈ L.forms ↔ ∀ x f, L.frame f x → ∃ a, Models x A (F f) a)
    (D : Module.End ℂ (Form Y)) (locality : ∀ x (a b : Form Y),
      (∀ᶠ y in 𝓝 x, a.EqAt b y) → ∀ᶠ y in 𝓝 x, (D a).EqAt (D b) y)
    (nz : ∀ x f, L.frame f x → ∀ᶠ y in 𝓝 x, F f y ≠ 0)
    (ratio : ∀ x f g, L.frame f x → L.frame g x →
      ∃ u : Form Y, u.HasDeg 0 ∧
      (∀ᶠ y in 𝓝 x, F g y * u.value y = F f y) ∧
      ∀ a, (D (u*a)).EqAt (u * D a) x) :
    ∃ d : Module.End ℂ L.forms,
      ∀ A x f a, L.frame f x → Models x A.1 (F f) a → Models x (d A).1 (F f) (D a) := by
  have m (A : L.forms) := (test _).mp A.2
  have ex (A : L.forms) : ∃ B : L.forms,
      ∀ x f a, L.frame f x → Models x A.1 (F f) a → Models x B.1 (F f) (D a) := by
    choose g hg using L.cover
    choose b hb using fun x => m A x _ (hg x)
    let B : Raw Y := fun s => F (g s.pt) s.pt • s.read (D (b s.pt))
    have h x f a (hf : L.frame f x) (ha : Models x A.1 (F f) a) :
        Models x B (F f) (D a) := by
      filter_upwards [tendsto_pt.eventually (L.persist hf), tendsto_pt.eventually ha.persist]
        with s fs hs
      obtain ⟨u, du, eq, r⟩ := ratio _ _ _ fs (hg _)
      have e := locality _ _ _ ((hb _).unique (hs.switch du eq) (nz _ _ (hg _)))
      dsimp only [B]
      rw [s.reads_eq.mpr (e.self_of_nhds.trans (r _)), s.read_mul_zero du,
        smul_smul, eq.self_of_nhds]
    refine ⟨⟨B, (test _).mpr ?_⟩, h⟩
    intro x f hf
    obtain ⟨_, ha⟩ := m A x f hf
    exact ⟨_, h _ _ _ hf ha⟩
  choose d hd using ex
  refine ⟨{ toFun := d, map_add' := ?_, map_smul' := ?_ }, hd⟩
  · intro A B
    refine Subtype.ext (Models.ext fun x => ?_)
    obtain ⟨_, hf⟩ := L.cover x
    obtain ⟨_, ha⟩ := m A x _ hf
    obtain ⟨_, hb⟩ := m B x _ hf
    exact ⟨_, _, hd (A + B) _ _ _ hf (ha.add hb), by
      rw [map_add]; exact (hd A _ _ _ hf ha).add (hd B _ _ _ hf hb)⟩
  · intro c A
    refine Subtype.ext (Models.ext fun x => ?_)
    obtain ⟨_, hf⟩ := L.cover x
    obtain ⟨_, ha⟩ := m A x _ hf
    exact ⟨_, _, hd _ _ _ _ hf (ha.smul c), by
      rw [map_smul]; exact (hd A _ _ _ hf ha).smul c⟩

namespace NegSetting

variable (t : NegSetting L)

def weight (x : Y) : ℂ := Complex.exp ((-t.φ x : ℝ) : ℂ)

def anti (f : Y → ℂ) (x : Y) := (t.weight x * conj (f x))⁻¹

lemma anti_ne (hf : L.frame f x) : t.anti f x ≠ 0 :=
  inv_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ((map_ne_zero _).mpr (L.ne_zero hf)))

lemma potential (hf : L.frame f x) :
    ∃ u : Form Y, u.HasDeg 0 ∧
      (∀ᶠ y in 𝓝 x, t.anti f y * (expForm (-u)).value y = f y) ∧
      (∀ᶠ y in 𝓝 x, (ddbar u).EqAt (-t.ω.form) y) := by
  obtain ⟨U, v, hx, d, e, c⟩ := t.metric _ _ hf
  obtain ⟨u, du, eq⟩ := extend_scalar (v.smoothOn_value hx)
  refine ⟨u, du, ?_, ?_⟩
  · filter_upwards [eq, U.isOpen.eventually_mem hx, L.ne hf] with y ev hy ne
    rw [value_expForm _ (show y ∈ (⊤ : Opens Y) from trivial), value_neg, ev, e y hy,
      Complex.ofReal_sub, neg_sub, sub_eq_add_neg, Complex.exp_add,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp (Real.log (‖f y‖ ^ 2)),
      Real.exp_log (by positivity), ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    change _ * (_ * t.weight y) = _
    rw [mul_assoc, mul_comm (conj _), mul_comm (f y), anti, weight,
      inv_mul_cancel_left₀ (mul_ne_zero (Complex.exp_ne_zero _) ((map_ne_zero _).mpr ne))]
  · obtain ⟨V, hV, hx'⟩ := around_open ((U.isOpen.eventually_mem hx).and eq)
    have l : V ≤ U := fun _ h => (hV h).1
    have r : restr le_top u = restr l v :=
      (du.restr _).ext (d.restr _) fun y hy => by
        rw [value_restr _ _ hy, value_restr _ _ hy, (hV hy).2]
    filter_upwards [V.isOpen.eventually_mem hx'] with y hy
    refine (restr_eq_restr le_top le_top).mp ?_ y hy
    rw [← ddbar_restr, r, ddbar_restr, c, restr_restr]

lemma model_anti (A : L.forms) (hf : L.frame f x) : ∃ a, Models x A.1 (t.anti f) a := by
  obtain ⟨_, h⟩ := model A hf
  obtain ⟨_, _, e, _⟩ := t.potential hf
  exact ⟨_, h.switch (deg_expForm _) e⟩

lemma exists_dn :
    ∃ d : Module.End ℂ L.forms,
      ∀ A x f a, L.frame f x → Models x A.1 (t.anti f) a →
        Models x (d A).1 (t.anti f) (del a) := by
  apply negTransport
  · intro A
    constructor
    · intro h _ _ hf; exact t.model_anti ⟨_, h⟩ hf
    · intro h x f hf
      obtain ⟨_, ha⟩ := h x f hf
      obtain ⟨u, _, e, _⟩ := t.potential hf
      refine ⟨_, ha.switch (deg_expForm u) ?_⟩
      filter_upwards [e] with y eq
      have hy : y ∈ (⊤ : Opens Y) := trivial
      rw [← eq, mul_assoc, value_expForm _ hy, value_expForm _ hy, ← Complex.exp_add,
        value_neg, neg_add_cancel, Complex.exp_zero, mul_one]
  · exact fun _ _ _ h => h.eventually_nhds.mono fun _ g => eqAt_del g trivial trivial
  · exact fun _ _ hf => (L.persist hf).mono fun _ => t.anti_ne
  intro x f g hf hg
  obtain ⟨u, d, e, h⟩ := extend_hol (L.ratio hg hf)
  refine ⟨bar u, d.bar, ?_, ?_⟩
  · filter_upwards [e, L.ne hg] with y eq ne
    rw [anti, anti, value_bar, eq, Pi.div_apply, map_div₀, mul_inv, mul_inv,
      mul_assoc, div_eq_mul_inv, inv_mul_cancel_left₀ ((map_ne_zero _).mpr ne)]
  · intro a
    have k := (dbar_mul_at d h.self_of_nhds (bar a)).bar
    rwa [← del_bar, map_mul, bar_bar, map_mul bar, ← del_bar, bar_bar] at k

def dn : Module.End ℂ L.forms := t.exists_dn.choose

def raise : Module.End ℂ L.forms :=
  pointwise (fun s => LinearMap.mulLeft ℂ (s.read t.ω.form)) t.ω.L
    (fun s a => by rw [KForm.L_apply, s.read_mul]; rfl)

def Λ : Module.End ℂ L.forms :=
  pointwise (fun s => lower (s.read t.ω.form)) t.ω.Λ
    (fun s => t.ω.eval_Λ s.e s.hy)

def H : Module.End ℂ L.forms :=
  pointwise (fun _ => extWeight) t.ω.H (fun s => t.ω.eval_H s.e s.hy)

variable {t}

lemma negModel_dn {A : L.forms} (ha : Models x A.1 (t.anti f) a) (hf : L.frame f x) :
    Models x (t.dn A).1 (t.anti f) (del a) :=
  t.exists_dn.choose_spec _ _ _ _ hf ha

lemma negModel_dn_connection {A : L.forms} (ha : Models x A.1 f a) (hf : L.frame f x)
    {u : Form Y} (d : u.HasDeg 0) (e : ∀ᶠ y in 𝓝 x, t.anti f y * (expForm (-u)).value y = f y) :
    Models x (t.dn A).1 f (del a - del u * a) := by
  have h := negModel_dn (ha.switch (deg_expForm _) e) hf
  have eq : del (expForm (-u) * a) = expForm (-u) * (del a - del u * a) := by
    rw [del_mul, (deg_expForm _).sign_eq, zpow_zero, one_smul, del_expForm d.neg,
      map_neg, mul_assoc, ← mul_add, neg_mul, neg_add_eq_sub]
  rw [eq] at h
  filter_upwards [h, tendsto_pt.eventually e] with s hv ev
  rw [hv, s.read_mul_zero (deg_expForm _), smul_smul, ev]

lemma negModel_H {A : L.forms} (ha : Models x A.1 f a) :
    Models x (t.H A).1 f (t.ω.H a) := ha.pointwise

lemma negModel_Λ {A : L.forms} (ha : Models x A.1 f a) :
    Models x (t.Λ A).1 f (t.ω.Λ a) := ha.pointwise

lemma negModel_raise {A : L.forms} (ha : Models x A.1 f a) :
    Models x (t.raise A).1 f (t.ω.form * a) := by
  rw [← t.ω.L_apply]; exact ha.pointwise

variable (t)

lemma raise_Λ (A : L.forms) : t.raise (t.Λ A) - t.Λ (t.raise A) = t.H A :=
  Subtype.ext (funext fun s => (t.ω.positive s.e s.hy).comm (A.1 s))

lemma H_Λ (A : L.forms) : t.H (t.Λ A) - t.Λ (t.H A) = (-2 : ℂ) • t.Λ A :=
  Subtype.ext (funext fun s =>
    LinearMap.congr_fun (t.ω.positive s.e s.hy).triple.hf (A.1 s))

lemma curvature (A : L.forms) :
    I • (db L (t.dn A) + t.dn (db L A)) = -(2 * Real.pi : ℂ) • t.raise A := by
  refine Subtype.ext (Models.ext fun x => ?_)
  obtain ⟨f, hf⟩ := L.cover x
  obtain ⟨a, ha⟩ := model A hf
  obtain ⟨u, d, e, c⟩ := t.potential hf
  have h := (((negModel_dn_connection ha hf d e).db hf).add
    (negModel_dn_connection (ha.db hf) hf d e)).smul I
  refine ⟨_, _, h.congr ?_, (negModel_raise ha).smul _⟩
  have eq :
      I • (dbar (del a - del u * a) + (del (dbar a) - del u * dbar a)) =
      (2 * Real.pi : ℂ) • (ddbar u * a) := by
    rw [map_sub, dbar_mul, d.del.sign_eq, zero_add, zpow_one, neg_one_smul, neg_mul,
      dbar_del, dbar_del, neg_mul, ddbar, smul_mul_assoc, smul_smul,
      mul_div_cancel₀ _ (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    congr 1
    abel
  rw [eq]
  filter_upwards [c] with y hy
  have hy' : ((2 * Real.pi : ℂ) • (ddbar u * a)).EqAt ((2 * Real.pi : ℂ) • ((-t.ω.form) * a)) y :=
    (hy.mul (EqAt.refl ..)).smul _
  intro m p s hps hp
  have h1 := hy' hps hp
  rw [eval_smul, eval_smul, eval_mul, eval_mul, eval_neg, neg_mul, smul_neg] at h1
  rw [eval_smul, eval_smul, eval_mul, eval_mul, neg_smul]
  exact h1

/-! #### Inner product and adjoint identities for `NegSetting` -/

variable [CompactSpace Y]
variable {f g : Y → ℂ} {x : Y} {A B : L.forms} {a b : Form Y}

def rawPair (A B : L.forms) : Raw Y := fun s =>
  t.weight s.pt • (rev (Ext.bar (A.1 s)) * hstar (s.read t.ω.form) (B.1 s))

def Dual (t : NegSetting L) (x : Y) (f g : Y → ℂ) :=
  ∀ᶠ y in 𝓝 x, t.weight y * conj (f y) * g y = 1

omit [CompactSpace Y] in
lemma dual (hf : L.frame f x) : t.Dual x f (t.anti f) := by
  filter_upwards [L.ne hf] with y ne
  exact mul_inv_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) ((map_ne_zero _).mpr ne))

omit [CompactSpace Y] in
lemma dual_symm {t : NegSetting L} (h : t.Dual x f g) : t.Dual x g f := by
  filter_upwards [h] with y e
  have v := congrArg (starRingEnd ℂ) e
  rw [map_mul, map_mul, weight, ← Complex.exp_conj, Complex.conj_ofReal,
    starRingEnd_self_apply, map_one] at v
  rwa [mul_right_comm]

lemma dual_raw {t : NegSetting L} (h : t.Dual x f g)
    (ha : Models x A.1 f a) (hb : Models x B.1 g b) :
    ∀ᶠ s in around x, t.rawPair A B s = s.read (wedgeNorm t.ω a b) := by
  filter_upwards [ha, hb, tendsto_pt.eventually h] with s ea eb e
  rw [rawPair, ea, eb, Ext.bar_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm,
    ← smul_assoc, smul_eq_mul, smul_smul, e, one_smul]
  change _ = (wedgeNorm t.ω a b).eval _ _
  rw [wedgeNorm, eval_mul, eval_reverseForm s.e s.hy, eval_bar, t.ω.eval_S s.e s.hy]
  rfl

lemma pair_ex (A B : L.forms) : ∃ a : Form Y, ∀ s, s.read a = t.rawPair A B s := by
  refine realizable (A := t.rawPair A B) (fun x => ?_)
  obtain ⟨_, hf⟩ := L.cover x
  obtain ⟨_, ha⟩ := model A hf
  obtain ⟨_, hb⟩ := t.model_anti B hf
  exact ⟨_, dual_raw (t.dual hf) ha hb⟩

def pair (A B : L.forms) : Form Y := (t.pair_ex A B).choose

lemma read_pair (s : Spot Y) (A B : L.forms) :
    s.read (t.pair A B) = t.weight s.pt •
      (rev (Ext.bar (A.1 s)) * hstar (s.read t.ω.form) (B.1 s)) :=
  (t.pair_ex A B).choose_spec _

variable {t}

lemma dual_pair (h : t.Dual x f g) (ha : Models x A.1 f a) (hb : Models x B.1 g b) :
    ∀ᶠ y in 𝓝 x, (t.pair A B).EqAt (wedgeNorm t.ω a b) y := by
  rw [← around_read]
  filter_upwards [dual_raw h ha hb] with s e
  exact (t.read_pair ..).trans e

lemma dual_flux (h : t.Dual x f g) (ha : Models x A.1 f a) (hb : Models x B.1 g b) :
    ∀ᶠ y in 𝓝 x, (t.pair (parity L A) B).EqAt (PeriodRelations.Kodaira.flux t.ω a b) y := by
  have revsign (v : Form Y) : sign (reverseForm v) = reverseForm (sign v) := by
    induction v using degree_induction with
    | add => simp_all only [map_add]
    | hom _ _ h =>
      rw [h.sign_eq, map_smul, reverseForm_eq h, map_smul, h.sign_eq, smul_comm]
  rw [PeriodRelations.Kodaira.flux, revsign, ← bar_sign]
  exact dual_pair h ha.parity hb

variable (t)

def ip (A B : L.forms) := manifoldIntegral (t.pair A B)

lemma ip_add (A B C : L.forms) : t.ip (A + B) C = t.ip A C + t.ip B C := by
  rw [ip, ip, ip, ← map_add]
  exact congrArg _ (Spot.ext fun s => by
    rw [map_add, read_pair, read_pair, read_pair, Submodule.coe_add, Pi.add_apply, map_add,
      map_add, add_mul, smul_add])

lemma ip_add' (A B C : L.forms) : t.ip C (A + B) = t.ip C A + t.ip C B := by
  rw [ip, ip, ip, ← map_add]
  exact congrArg _ (Spot.ext fun s => by
    rw [map_add, read_pair, read_pair, read_pair, Submodule.coe_add, Pi.add_apply, map_add,
      mul_add, smul_add])

lemma ip_smul (A B : L.forms) (c : ℂ) : t.ip (c • A) B = conj c • t.ip A B := by
  rw [ip, ip, ← map_smul]
  exact congrArg _ (Spot.ext fun s => by
    rw [map_smul, read_pair, read_pair, Submodule.coe_smul_of_tower, Pi.smul_apply,
      Ext.bar_smul, map_smul, smul_mul_assoc, smul_comm])

lemma ip_smul' (A B : L.forms) (c : ℂ) : t.ip A (c • B) = c • t.ip A B := by
  rw [ip, ip, ← map_smul]
  exact congrArg _ (Spot.ext fun s => by
    rw [map_smul, read_pair, read_pair, Submodule.coe_smul_of_tower, Pi.smul_apply,
      map_smul, mul_smul_comm, smul_comm])

lemma ip_sub (A B C : L.forms) : t.ip C (A - B) = t.ip C A - t.ip C B := by
  have h (D : L.forms) : t.ip C (-D) = -t.ip C D := by
    rw [← neg_one_smul ℂ D, ip_smul', neg_one_smul]
  rw [sub_eq_add_neg, ip_add', h, ← sub_eq_add_neg]

omit [CompactSpace Y] in
lemma weight_pos : 0 < t.weight x := by
  rw [weight, ← Complex.ofReal_exp]
  exact ⟨Real.exp_pos _, rfl⟩

omit [CManifold Y] [T2Space Y] [CompactSpace Y] in
lemma zero_transfer {s r : Spot Y} (e : s.pt = r.pt) (h : A.1 s = 0) : A.1 r = 0 := by
  obtain ⟨f, hf⟩ := L.cover s.pt
  obtain ⟨a, ha⟩ := model A hf
  have hs : s.read a = s.read (0 : Form Y) := by
    rw [map_zero]
    exact (smul_eq_zero.mp (ha.read.symm.trans h)).resolve_left (L.ne_zero hf)
  rw [s.reads_eq, e, ← r.reads_eq] at hs
  rw [e] at ha
  rw [ha.read, hs, map_zero, smul_zero]

lemma ip_pos (hne : A ≠ 0) : 0 < t.ip A A := by
  obtain ⟨s, hs⟩ : ∃ s, A.1 s ≠ 0 := by
    by_contra! h; exact hne (Subtype.ext (funext h))
  have pos (r : Spot Y) {m : ℕ} (b : Module.Basis (Fin m) ℝ (Cn r.n))
      (hb : Paired b) (hr : A.1 r ≠ 0) :
      0 < Ext.eval b (r.read (t.pair A A)) := by
    rw [read_pair, map_smul, ← density_def]
    exact mul_pos t.weight_pos (t.ω.density_pos r.e r.hy _ hb hr)
  refine manifoldIntegral_pos _ ?_ s.pt ?_
  · intro n e m b hb y hy
    let r : Spot Y := ⟨n, e, y, hy⟩
    change 0 ≤ Ext.eval b (r.read (t.pair A A))
    by_cases h : A.1 r = 0
    · rw [read_pair, h, map_zero, map_zero, zero_mul, smul_zero, map_zero]
    exact (pos r b hb h).le
  · intro n e m b hb hx
    exact pos ⟨n, e, _, e.map_source hx⟩ b hb
      (fun h => hs (zero_transfer (s := ⟨n, e, _, e.map_source hx⟩) (r := s)
        (by exact e.left_inv hx) h))

lemma ip_nonneg (A : L.forms) : 0 ≤ t.ip A A := by
  by_cases h : A = 0
  · rw [h, ← zero_smul ℂ (0 : L.forms), ip_smul, map_zero, zero_smul]
  exact (t.ip_pos h).le

lemma ip_conj (A B : L.forms) : conj (t.ip A B) = t.ip B A := by
  have aim x y : (t.ip x y).im + (t.ip y x).im = 0 := by
    have self z : (t.ip z z).im = 0 := (t.ip_nonneg z).2.symm
    have h := self (x + y)
    rwa [ip_add, ip_add', ip_add', Complex.add_im, Complex.add_im, Complex.add_im,
      self, self, zero_add, add_zero] at h
  apply Complex.ext
  · simpa [ip_smul, ip_smul', add_neg_eq_zero] using aim A (I • B)
  · exact neg_eq_of_add_eq_zero_right (aim A B)

@[implicit_reducible] def core : InnerProductSpace.Core ℂ L.forms where
  inner := t.ip
  conj_inner_symm A B := t.ip_conj B A
  re_inner_nonneg A := (t.ip_nonneg A).1
  definite _ h := by_contra (fun ne => (t.ip_pos ne).ne' h)
  add_left := t.ip_add
  smul_left := t.ip_smul

abbrev normed : NormedAddCommGroup L.forms := t.core.toNormedAddCommGroup

abbrev ips : letI := t.normed; InnerProductSpace ℂ L.forms :=
  InnerProductSpace.ofCore t.core.toCore

def bs : Module.End ℂ L.forms := (-I) • (t.Λ * t.dn - t.dn * t.Λ)

def ns : Module.End ℂ L.forms := I • (t.Λ * db L - db L * t.Λ)

def dirac : Module.End ℂ L.forms := db L + t.bs

def lap : Module.End ℂ L.forms := t.dirac * t.dirac

variable {t}

omit [CompactSpace Y] in
lemma negModel_bs (ha : Models x A.1 (t.anti f) a) (hf : L.frame f x) :
    Models x (t.bs A).1 (t.anti f) (adj t.ω a) :=
  ((negModel_Λ (negModel_dn ha hf)).sub (negModel_dn (negModel_Λ ha) hf)).smul _

omit [CompactSpace Y] in
lemma negModel_ns (ha : Models x A.1 f a) (hf : L.frame f x) :
    Models x (t.ns A).1 f (adj' t.ω a) :=
  ((negModel_Λ (ha.db hf)).sub ((negModel_Λ ha).db hf)).smul _

lemma ip_db (A B : L.forms) : t.ip (db L A) B = t.ip A (t.bs B) := by
  rw [ip, ip, ← sub_eq_zero, ← map_sub]
  refine Eq.trans ?_ (stokes_parts (t.pair (parity L A) B)).1
  refine congrArg _ (ext_of_eqAt (fun x _ => ?_))
  obtain ⟨_, hf⟩ := L.cover x
  obtain ⟨_, ha⟩ := model A hf
  obtain ⟨_, hb⟩ := t.model_anti B hf
  have d := t.dual hf
  have k := eqAt_del (dual_flux d ha hb) trivial trivial
  rw [green] at k
  exact ((dual_pair d (ha.db hf) hb).self_of_nhds.sub
    (dual_pair d ha (negModel_bs hb hf)).self_of_nhds).trans k.symm

lemma ip_dn (A B : L.forms) : t.ip (t.dn A) B = t.ip A (t.ns B) := by
  rw [ip, ip, ← sub_eq_zero, ← map_sub]
  refine Eq.trans ?_ (stokes_parts (t.pair (parity L A) B)).2
  refine congrArg _ (ext_of_eqAt (fun x _ => ?_))
  obtain ⟨_, hf⟩ := L.cover x
  obtain ⟨_, ha⟩ := t.model_anti A hf
  obtain ⟨_, hb⟩ := model B hf
  have d := dual_symm (t.dual hf)
  have k := eqAt_dbar (dual_flux d ha hb) trivial trivial
  rw [green'] at k
  exact ((dual_pair d (negModel_dn ha hf) hb).self_of_nhds.sub
    (dual_pair d ha (negModel_ns hb hf)).self_of_nhds).trans k.symm

lemma ip_bs (A B : L.forms) : t.ip (t.bs A) B = t.ip A (db L B) := by
  rw [← ip_conj, ← ip_db, ip_conj]

lemma ip_ns (A B : L.forms) : t.ip (t.ns A) B = t.ip A (t.dn B) := by
  rw [← ip_conj, ← ip_dn, ip_conj]

lemma ip_dirac (A B : L.forms) : t.ip (t.dirac A) B = t.ip A (t.dirac B) := by
  simp only [dirac, LinearMap.add_apply, ip_add, ip_add', ip_db, ip_bs]
  exact add_comm _ _

lemma ip_zero (A : L.forms) : t.ip A 0 = 0 := by
  rw [← zero_smul ℂ (0 : L.forms), ip_smul', zero_smul]

lemma zero_ip (A : L.forms) : t.ip 0 A = 0 := by rw [← ip_conj, ip_zero, map_zero]

lemma vanish (h : t.ip A A = 0) : A = 0 :=
  by_contra fun ne => (t.ip_pos ne).ne' h

lemma bs_sq (A : L.forms) : t.bs (t.bs A) = 0 :=
  t.vanish (by rw [ip_bs, ip_bs, db_sq, ip_zero])

lemma lap_eq (A : L.forms) : t.lap A = db L (t.bs A) + t.bs (db L A) := by
  rw [lap, dirac, Module.End.mul_apply, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
    db_sq, bs_sq, zero_add, add_zero]

lemma ip_lap (A B : L.forms) : t.ip (t.lap A) B = t.ip A (t.lap B) := by
  rw [lap, Module.End.mul_apply, Module.End.mul_apply, ip_dirac, ip_dirac]

lemma lap_lap_ker (h : t.lap (t.lap A) = 0) : t.lap A = 0 :=
  t.vanish (by rw [ip_lap, h, ip_zero])

variable (t)

private lemma plain_H_del (a : Form Y) : t.ω.H (del a) = del (t.ω.H a) + del a := by
  have D b : t.ω.H (d b) = d (t.ω.H b) + d b :=
    sub_eq_iff_eq_add'.mp (LinearMap.congr_fun t.ω.weight_d b)
  rw [del_def, map_smul, map_sub, D, ← t.ω.twist_H, D, map_add,
    ← t.ω.twist_H, del_def]
  module

private lemma plain_H_db (a : Form Y) : t.ω.H (dbar a) = dbar (t.ω.H a) + dbar a := by
  have D b : t.ω.H (d b) = d (t.ω.H b) + d b :=
    sub_eq_iff_eq_add'.mp (LinearMap.congr_fun t.ω.weight_d b)
  rw [dbar_def, map_smul, map_add, D, ← t.ω.twist_H, D, map_add,
    ← t.ω.twist_H, dbar_def]
  module

lemma weight_db (A : L.forms) : t.H (db L A) = db L (t.H A) + db L A := by
  refine Subtype.ext (Models.ext fun x => ?_)
  obtain ⟨f, hf⟩ := L.cover x
  obtain ⟨a, ha⟩ := model A hf
  refine ⟨f, _, negModel_H (ha.db hf), ?_⟩
  rw [plain_H_db t a]
  exact ((negModel_H ha).db hf).add (ha.db hf)

lemma weight_dn (A : L.forms) : t.H (t.dn A) = t.dn (t.H A) + t.dn A := by
  refine Subtype.ext (Models.ext fun x => ?_)
  obtain ⟨f, hf⟩ := L.cover x
  obtain ⟨a, ha⟩ := t.model_anti A hf
  refine ⟨t.anti f, _, negModel_H (negModel_dn ha hf), ?_⟩
  rw [plain_H_del t a]
  exact (negModel_dn (negModel_H ha) hf).add (negModel_dn ha hf)

lemma weight_bs (A : L.forms) : t.H (t.bs A) = t.bs (t.H A) - t.bs A := by
  have e v := sub_eq_iff_eq_add.mp (t.H_Λ v)
  simp only [bs, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, map_smul, map_sub,
    weight_dn, e, map_add]
  module

lemma H_lap (A : L.forms) : t.H (t.lap A) = t.lap (t.H A) := by
  simp only [lap_eq, map_add, weight_db, weight_bs, map_sub]
  abel

/-- Negative-curvature Kodaira–Nakano identity. -/
lemma nakano (A : L.forms) :
    t.lap A = t.dn (t.ns A) + t.ns (t.dn A) - (2 * Real.pi : ℂ) • t.H A := by
  have hc (B : L.forms) : db L (t.dn B) + t.dn (db L B) = (2 * Real.pi * I : ℂ) • t.raise B := by
    have h := congrArg ((-I) • ·) (t.curvature B)
    simp only [smul_smul, neg_mul, neg_neg, Complex.I_mul_I, one_smul] at h
    have h2 : -(I * -(2 * Real.pi : ℂ)) = (2 * Real.pi * I : ℂ) := by ring
    rw [h2] at h; exact h
  rw [t.lap_eq A, ← t.raise_Λ A, smul_sub, ← map_smul t.Λ]
  have h1 : db L (t.dn (t.Λ A)) =
      (2 * Real.pi * I : ℂ) • t.raise (t.Λ A) - t.dn (db L (t.Λ A)) :=
    eq_sub_of_add_eq (hc (t.Λ A))
  have h2 : t.Λ (t.dn (db L A)) =
      (2 * Real.pi * I : ℂ) • t.Λ (t.raise A) - t.Λ (db L (t.dn A)) := by
    have hA : t.dn (db L A) = (2 * Real.pi * I : ℂ) • t.raise A - db L (t.dn A) :=
      eq_sub_of_add_eq' (hc A)
    rw [hA, map_sub, map_smul]
  simp only [bs, ns, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    map_smul, map_sub]
  rw [h1, h2]
  have hI1 (x : L.forms) : (-I) • ((2 * Real.pi * I : ℂ) • x) = (2 * Real.pi : ℂ) • x := by
    rw [smul_smul]; congr 1; ring_nf; simp
  simp only [smul_sub, hI1]
  module

end NegSetting

end NegAdjoint

section NegPDE

open scoped ContDiff
open Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [FiniteDimensional ℝ E]

private def negCv : (E →L[ℝ] ℝ) →ₗ[ℝ] Cov E where
  toFun ξ := Complex.ofRealCLM.comp ξ
  map_add' _ _ := ContinuousLinearMap.ext fun _ => Complex.ofReal_add ..
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => map_smul Complex.ofRealCLM _ _

variable (ξ : E →L[ℝ] ℝ)

private def negLP : (E →L[ℝ] ℝ) →ₗ[ℝ] Ext E :=
  ((Ext.ι ∘ₗ plus).restrictScalars ℝ) ∘ₗ negCv

private def negLM : (E →L[ℝ] ℝ) →ₗ[ℝ] Ext E :=
  ((Ext.ι ∘ₗ minus).restrictScalars ℝ) ∘ₗ negCv

private def negSig (w : Ext E) (ξ : E →L[ℝ] ℝ) : End ℂ (Ext E) where
  toFun a := I • (negLM ξ * a - (hstar w).symm (negLP ξ * hstar w a))
  map_add' _ _ := by simp [mul_add, add_sub_add_comm, smul_add]
  map_smul' _ _ := by simp; module

private lemma negSig_smul (w : Ext E) (r : ℝ) :
    negSig w (r • ξ) = (r : ℂ) • negSig w ξ := by
  apply LinearMap.ext; intro a
  have hr (v : Ext E) : r • v = (r : ℂ) • v := by simp
  simp only [negSig, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
    hr, smul_mul_assoc]
  module

omit [FiniteDimensional ℝ E] in
private lemma negConj_minus : Cov.bar (minus (negCv ξ)) = plus (negCv ξ) := by
  ext x; simp [plus_apply, minus_apply, negCv, map_ofNat, sub_eq_add_neg]

private lemma negSig_inj (w : Ext E) {m : ℕ} (b : Fin m → E)
    (pos : ∀ z, z ≠ 0 → 0 < density w b z z)
    (r : ℝ) (h : (ξ, r) ≠ 0) (a : Ext E)
    (eq : negSig w ξ a + (I * r) • a = 0) : a = 0 := by
  classical
  let M := LinearMap.mulLeft ℂ (Ext.ι (minus (negCv ξ)))
  let N := (hstar w).symm.toLinearMap ∘ₗ
    LinearMap.mulLeft ℂ (Ext.ι (plus (negCv ξ))) ∘ₗ (hstar w).toLinearMap
  have n y : hstar w (N y) = Ext.ι (plus (negCv ξ)) * hstar w y :=
    (hstar w).apply_symm_apply _
  have n2 : N (N a) = 0 := (hstar w).injective (by
    rw [n, n, ← mul_assoc, Ext.ι_sq, zero_mul, map_zero])
  have ad x y : density w b (M x) y = density w b x (N y) := by
    unfold M
    rw [density_def, density_def, LinearMap.mulLeft_apply, map_mul Ext.bar, Ext.bar_ι,
      rev_ι_mul, mul_assoc, negConj_minus ξ, n]
  change I • (M a - N a) + _ = 0 at eq
  rw [mul_smul, ← smul_add, sub_add_eq_add_sub] at eq
  have e : M a + (r : ℂ) • a = N a :=
    sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left Complex.I_ne_zero)
  have ort : density w b (M a) (N a) = 0 := by rw [ad, n2, map_zero]
  have dn := congrArg (fun x => density w b x (N a)) e
  rw [map_add, LinearMap.add_apply, ort, zero_add, LinearMap.map_smulₛₗ, Complex.conj_ofReal,
    LinearMap.smul_apply, ← ad] at dn
  have dm := congrArg (density w b (M a)) e
  rw [map_add, map_smul, dn, ort] at dm
  have nn z : 0 ≤ density w b z z :=
    if hz : z = 0 then by rw [hz, map_zero] else (pos z hz).le
  obtain ⟨dm, dn⟩ := (add_eq_zero_iff_of_nonneg (nn _) (nn _)).mp dm
  have xm : M a = 0 := by_contra fun ne => (pos _ ne).ne' dm
  have xn : N a = 0 := by_contra fun ne => (pos _ ne).ne' dn
  by_contra ha
  rw [xm, xn, zero_add] at e
  have r0 := Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp e).resolve_right ha)
  suffices z : minus (negCv ξ) = 0 by
    have p := plus_add_minus (negCv ξ)
    rw [← negConj_minus ξ, z, map_zero, add_zero] at p
    exact h (Prod.ext (ContinuousLinearMap.ext fun x => Complex.ofReal_eq_zero.mp
      (DFunLike.congr_fun p.symm x)) r0)
  apply ContinuousLinearMap.ext; intro x
  have mx : M (Ext.contract x a) = minus (negCv ξ) x • a := by
    have c := congrArg (Ext.contract x) xm
    rw [show M a = _ from LinearMap.mulLeft_apply .., Ext.contract_ι_mul, map_zero] at c
    exact (sub_eq_zero.mp c).symm
  have z := ad (Ext.contract x a) a
  rw [xn, map_zero, mx, LinearMap.map_smulₛₗ, LinearMap.smul_apply] at z
  exact (map_eq_zero _).mp ((smul_eq_zero.mp z).resolve_right (pos a ha).ne')

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma negSig_smooth {w : G → Ext E} {q : G → E →L[ℝ] ℝ} {U : Set G}
    (hw : ContDiffOn ℝ ∞ w U) (p : ∀ x ∈ U, Positive (w x))
    (hq : ContDiffOn ℝ ∞ q U) (a : Ext E) :
    ContDiffOn ℝ ∞ (fun x => negSig (w x) (q x) a) U :=
  (contDiffOn_const (c := I)).smul
    (((negLM.toContinuousLinearMap.contDiff.comp_contDiffOn hq).mul
      (contDiffOn_const (c := a))).sub
      (hstar_symm_smooth hw p ((negLP.toContinuousLinearMap.contDiff.comp_contDiffOn hq).mul
        (hstar_smooth hw p (contDiffOn_const (c := a))))))

variable {U : Set E} {w : E → Ext E} {r : E → ℂ}

private def negLocalD (w : E → Ext E) (r : E → ℂ) (a : E → Ext E) (x : E) :=
  Ext.dbar a x - (r x)⁻¹ • (hstar (w x)).symm
    (Ext.del (fun y => r y • hstar (w y) (a y)) x)

variable (ho : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) (p : ∀ x ∈ U, Positive (w x))
  (hr : ContDiffOn ℝ ∞ r U) (nr : ∀ x ∈ U, r x ≠ 0)

include ho hw p hr nr in
private lemma negLocalD_smooth {s : Set G} (hs : IsOpen s) (a : G → E → Ext E)
    (ha : ContDiffOn ℝ ∞ (fun z => a z.2 z.1) (U ×ˢ s)) :
    ContDiffOn ℝ ∞ (fun z => negLocalD w r (a z.2) z.1) (U ×ˢ s) := by
  have df (b : G → E → Ext E) (hb : ContDiffOn ℝ ∞ (fun z => b z.2 z.1) (U ×ˢ s)) :
      ContDiffOn ℝ ∞ (fun z => fderiv ℝ (b z.2) z.1) (U ×ˢ s) := by
    intro z hz
    refine (ContDiffAt.fderiv (f := fun p : E × G => b p.2) (n := ∞)
      ?_ contDiffAt_fst (by simp)).contDiffWithinAt
    exact (hb.contDiffAt ((ho.prod hs).mem_nhds hz)).comp (z, z.1)
      (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  have ws : ContDiffOn ℝ ∞ (fun z => w z.1) (U ×ˢ s) := hw.comp contDiffOn_fst fun _ h => h.1
  have ps : ∀ z ∈ U ×ˢ s, Positive (w z.1) := fun _ h => p _ h.1
  have rs : ContDiffOn ℝ ∞ (fun z => r z.1) (U ×ˢ s) := hr.comp contDiffOn_fst fun _ h => h.1
  simp only [negLocalD, Ext.del_symbol, Ext.dbar_symbol]
  apply ContDiffOn.sub
  · let bas := Module.finBasis ℝ E
    have heq : (fun z : E × G => Ext.symbol (minus (fderiv ℝ (a z.2) z.1))) =
        fun z : E × G => ∑ i, Ext.ι (Cov.dual bas i) * minus (fderiv ℝ (a z.2) z.1) (bas i) :=
      funext fun z => Ext.symbol_eq bas (minus (fderiv ℝ (a z.2) z.1))
    rw [heq]
    refine ContDiffOn.sum fun i _ => contDiffOn_const.mul ?_
    have hmin : (fun z : E × G => minus (fderiv ℝ (a z.2) z.1) (bas i)) =
        fun z : E × G => (2 : ℂ)⁻¹ • (fderiv ℝ (a z.2) z.1 (bas i) +
          I • fderiv ℝ (a z.2) z.1 (I • bas i)) := by
      funext z
      rw [minus_apply]
    rw [hmin]
    exact (((df a ha).clm_apply (contDiffOn_const (c := bas i))).add
      ((contDiffOn_const (c := I)).smul
        ((df a ha).clm_apply (contDiffOn_const (c := I • bas i))))).const_smul _
  refine (rs.inv (fun _ h => nr _ h.1)).smul (hstar_symm_smooth ws ps ?_)
  let bas := Module.finBasis ℝ E
  have heq : (fun z : E × G => Ext.symbol (plus (fderiv ℝ (fun y => r y • hstar (w y) (a z.2 y)) z.1))) =
      fun z : E × G => ∑ i, Ext.ι (Cov.dual bas i) *
        plus (fderiv ℝ (fun y => r y • hstar (w y) (a z.2 y)) z.1) (bas i) :=
    funext fun z => Ext.symbol_eq bas _
  rw [heq]
  refine ContDiffOn.sum fun i _ => contDiffOn_const.mul ?_
  have hpl : (fun z : E × G => plus (fderiv ℝ (fun y => r y • hstar (w y) (a z.2 y)) z.1) (bas i)) =
      fun z : E × G => (2 : ℂ)⁻¹ • (fderiv ℝ (fun y => r y • hstar (w y) (a z.2 y)) z.1 (bas i) -
        I • fderiv ℝ (fun y => r y • hstar (w y) (a z.2 y)) z.1 (I • bas i)) := by
    funext z
    rw [plus_apply]
  rw [hpl]
  have hdf := df (fun g y => r y • hstar (w y) (a g y)) (rs.smul (hstar_smooth ws ps ha))
  exact (hdf.clm_apply (contDiffOn_const (c := bas i))).sub
    ((contDiffOn_const (c := I)).smul (hdf.clm_apply (contDiffOn_const (c := I • bas i))))
    |>.const_smul _

variable [Plots E] [IsHolModel E] [CManifold E]

include ho in
private lemma negPhase {a b : E → Ext E} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ∀ x ∈ U, b x = wave ξ x • a x) {x} (hx : x ∈ U) :
    Ext.del b x = wave ξ x • (I • (negLP ξ * a x) + Ext.del a x) ∧
    Ext.dbar b x = wave ξ x • (I • (negLM ξ * a x) + Ext.dbar a x) := by
  let u : Form E ⟨U, ho⟩ :=
    ofFun (wave ξ) ((smoothOn_iff ho).mpr (contDiff_wave ξ).contDiffOn)
  let v : Form E ⟨U, ho⟩ := ofModel a ((smoothOn_iff ho).mpr ha)
  have t : Tests ⟨U, ho⟩ id x := Tests.id hx
  have e : b =ᶠ[𝓝 x] (u * v).eval id := by
    filter_upwards [t.eventually] with y h
    have hy : y ∈ (⟨U, ho⟩ : Opens E) := h.mem
    unfold u v
    rw [eval_mul, eval_ofFun h, eval_id_ofModel hy, ← Algebra.smul_def]
    exact hb _ h.mem
  change x ∈ (⟨U, ho⟩ : Opens E) at hx
  unfold u v at e
  constructor
  · rw [Ext.del_congr e, ← eval_del _ holAt_id t, del_mul, (hasDeg_ofFun _).sign_eq,
      zpow_zero, one_smul, eval_add, eval_mul, eval_mul, eval_del_ofFun holAt_id t,
      eval_id_ofModel hx, eval_ofFun t, id_eq, eval_del_ofModel _ hx, Function.comp_id,
      (wave_hasFDerivAt ..).fderiv, map_smul, map_smul, map_smul, map_smul,
      smul_mul_assoc, smul_mul_assoc, ← Algebra.smul_def, ← smul_add]
    rfl
  · rw [Ext.dbar_congr e, ← eval_dbar _ holAt_id t, dbar_mul, (hasDeg_ofFun _).sign_eq,
      zpow_zero, one_smul, eval_add, eval_mul, eval_mul, eval_dbar_ofFun holAt_id t,
      eval_id_ofModel hx, eval_ofFun t, id_eq, eval_dbar_ofModel _ hx, Function.comp_id,
      (wave_hasFDerivAt ..).fderiv, map_smul, map_smul, map_smul, map_smul,
      smul_mul_assoc, smul_mul_assoc, ← Algebra.smul_def, ← smul_add]
    rfl

include ho hw p hr nr in
private lemma negLocalD_phase {a b : E → Ext E} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ∀ x ∈ U, b x = wave ξ x • a x) {x} (hx : x ∈ U) :
    negLocalD w r b x = wave ξ x • (negSig (w x) ξ (a x) + negLocalD w r a x) := by
  have hb' x (hx : x ∈ U) :
      r x • hstar (w x) (b x) = wave ξ x • (r x • hstar (w x) (a x)) := by
    rw [hb x hx, map_smul, smul_comm]
  rw [negLocalD, (negPhase ξ ho ha hb hx).2,
    (negPhase ξ ho (hr.smul (hstar_smooth hw p ha))
      (a := fun x => r x • hstar (w x) (a x)) (b := fun x => r x • hstar (w x) (b x)) hb' hx).1,
    mul_smul_comm, smul_comm I (r x), map_smul, map_add, map_smul, map_smul,
    smul_comm (r x)⁻¹, smul_add (r x)⁻¹, inv_smul_smul₀ (nr x hx), negLocalD]
  dsimp only [negSig, LinearMap.coe_mk, AddHom.coe_mk]
  module

/-! #### Patch-based elliptic splitting for `NegSetting` -/

variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [T2Space Y] [CompactSpace Y]
variable {L : Frames Y}

private structure NegFPatch (L : Frames Y) extends Patch Y where
  f : Y → ℂ
  hf : ∀ x ∈ e.source, L.frame f x

private lemma negSmall (L : Frames Y) (x : Y) :
    ∃ (n : ℕ) (e : Chart Y (Cn n)) (m : ℕ) (b : Module.Basis (Fin m) ℝ (Cn n)) (f : Y → ℂ),
      Paired b ∧ x ∈ e.source ∧ MapsTo e e.source (cube (coords b)) ∧
      ∀ y ∈ e.source, L.frame f y := by
  obtain ⟨ι, _, P, h⟩ := exists_patches Y
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((h x).symm ▸ one_ne_zero)
  obtain ⟨f, hf⟩ := L.cover x
  let p := P i
  have sub : ∀ᶠ y in 𝓝 x, y ∈ p.K :=
    ((p.smooth_q x).continuousAt.eventually_ne hi).mono fun y ne =>
      by_contra fun hn => ne (p.outside y hn).2
  let U := p.K ∩ (L.dom f : Set Y)
  have hx : x ∈ interior U := mem_interior_iff_mem_nhds.mpr (sub.and (L.persist hf))
  refine ⟨_, p.e.restr U, _, p.b, f, p.paired, ?_⟩
  rw [RegChart.restr_source]
  refine ⟨⟨p.sub sub.self_of_nhds, hx⟩, ?_, fun _ hy => (interior_subset hy.2).2⟩
  exact fun _ hy => p.side ⟨_, (interior_subset hy.2).1, rfl⟩

private lemma negPatches (L : Frames Y) : ∃ (ι : Type) (_ : Fintype ι) (P : ι → NegFPatch L),
    ∀ x, ∑ i, (P i).q x = 1 := by
  choose n e m b g hb hx side hg using negSmall L
  let U i := (e i).source
  have op i : IsOpen (U i) := (e i).open_source
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover U op (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  obtain ⟨f, sm, sub⟩ := exists_partition isClosed_univ (fun i : I => U i) (fun i => op i) (by
    intro x hx
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hI hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
  have ex (i : I) : ∃ P : NegFPatch L, P.q = f i := by
    obtain ⟨p, hp, sp, _, eq⟩ := exists_bump_closed (isClosed_tsupport (f i))
      ((op i).mem_nhdsSet.mpr (sub i))
    have pq (x) : p x * f i x = f i x := by
      by_cases h : f i x = 0
      · rw [h, mul_zero]
      · rw [(eventually_nhdsSet_iff_forall.mp eq x (subset_closure h)).self_of_nhds]
        exact one_mul _
    refine ⟨⟨⟨n i, e i, m i, b i, hb i, tsupport p, (isClosed_tsupport _).isCompact, sp,
      image_subset_iff.mpr (fun _ h => side i (sp h)), f i, sm i, f.nonneg i, p, hp, ?_, pq⟩,
      g i, hg i⟩, rfl⟩
    intro x hx
    have : p x = 0 := by_contra fun h => hx (subset_closure h)
    exact ⟨this, by rw [← pq, this, zero_mul]⟩
  choose P hP using ex
  refine ⟨I, inferInstance, P, fun x => ?_⟩
  simp only [hP]
  simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ x)

private def negSupported (L : Frames Y) (K : Set Y) : Submodule ℂ L.forms where
  carrier := {A | ∀ s : Spot Y, s.pt ∉ K → A.1 s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun h k s hs => by
    rw [Submodule.coe_add, Pi.add_apply, h s hs, k s hs, zero_add]
  smul_mem' := fun _ _ h s hs => by
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, h s hs, smul_zero]

omit [CManifold Y] [T2Space Y] [CompactSpace Y] in
private lemma negZero_model {K : Set Y} (hc : IsClosed K) {A : Raw Y}
    (h : ∀ s : Spot Y, s.pt ∉ K → A s = 0) {x} (hx : x ∉ K) (f : Y → ℂ) :
    Models x A f 0 := by
  filter_upwards [tendsto_pt.eventually (hc.isOpen_compl.eventually_mem hx)] with s hs
  simp [h s hs]

namespace NegSetting

variable (t : NegSetting L)

omit [CompactSpace Y] in
private lemma preserve {K : Set Y} (hc : IsClosed K) (A : L.forms)
    (h : A ∈ negSupported L K) : t.dirac A ∈ negSupported L K := by
  intro s hs
  obtain ⟨_, hf⟩ := L.cover s.pt
  have z := negZero_model hc (A := A.1) h hs
  rw [dirac, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, ((z _).db hf).read,
    (negModel_bs (z _) hf).read]
  simp [adj]

end NegSetting

namespace NegFPatch

variable (P : NegFPatch L)

open Classical in
def loc (y : Cn P.n) : L.forms →ₗ[ℂ] Ext (Cn P.n) :=
  if hy : y ∈ P.e.target then
    { toFun := fun A => (P.f (P.e.symm y))⁻¹ • A.1 ⟨_, _, _, hy⟩
      map_add' := fun _ _ => smul_add ..
      map_smul' := fun c A => by
        change (P.f (P.e.symm y))⁻¹ • (c • A).1 ⟨_, _, _, hy⟩ =
          c • ((P.f (P.e.symm y))⁻¹ • A.1 ⟨_, _, _, hy⟩)
        rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_comm] }
  else 0

variable {y : Cn P.n} {A : L.forms}

omit [CManifold Y] [T2Space Y] [CompactSpace Y] in
private lemma frame (hy : y ∈ P.e.target) : L.frame P.f (P.e.symm y) :=
  P.hf _ (P.e.map_target hy)

omit [CManifold Y] [T2Space Y] [CompactSpace Y] in
private lemma val (hy : y ∈ P.e.target) (A : L.forms) :
    P.f (P.e.symm y) • P.loc y A = A.1 ⟨_, P.e, y, hy⟩ := by
  rw [loc, dite_eq_left hy]
  exact smul_inv_smul₀ (L.ne_zero (P.frame hy)) _

omit [CManifold Y] [T2Space Y] [CompactSpace Y] in
private lemma loc_eq (hy : y ∈ P.e.target) {a : Form Y}
    (ha : Models (P.e.symm y) A.1 P.f a) :
    P.loc y A = a.eval P.e.symm y := by
  apply smul_right_injective _ (L.ne_zero (P.frame hy))
  dsimp only; rw [P.val hy]; exact Models.read (s := ⟨_, P.e, y, hy⟩) ha

omit [CManifold Y] [T2Space Y] [CompactSpace Y] in
private lemma loc_germ (hy : y ∈ P.e.target) {a : Form Y}
    (ha : Models (P.e.symm y) A.1 P.f a) :
    (fun z => P.loc z A) =ᶠ[𝓝 y] a.eval P.e.symm := by
  filter_upwards [P.e.open_target.eventually_mem hy,
    (P.e.symm.continuousAt hy).eventually ha.persist] with z hz h
  exact P.loc_eq hz h

omit [CManifold Y] [T2Space Y] [CompactSpace Y] in
private lemma smooth (A : L.forms) : ContDiffOn ℝ ∞ (fun y => P.loc y A) P.e.target := by
  intro y hy
  obtain ⟨a, ha⟩ := model A (P.frame hy)
  exact (((smooth_chart P.e a).contDiffAt (P.e.open_target.mem_nhds hy)).congr_of_eventuallyEq
    (P.loc_germ hy ha)).contDiffWithinAt

omit [CompactSpace Y] in
private lemma loc_db (hy : y ∈ P.e.target) (A : L.forms) :
    P.loc y (db L A) = Ext.dbar (fun z => P.loc z A) y := by
  obtain ⟨a, ha⟩ := model A (P.frame hy)
  rw [P.loc_eq hy (ha.db (P.frame hy)), Ext.dbar_congr (P.loc_germ hy ha)]
  exact eval_dbar _ (P.e.symm_regAt hy) (tests_chart P.e hy)

variable (t : NegSetting L)

def rfac (y : Cn P.n) :=
  t.weight (P.e.symm y) * conj (P.f (P.e.symm y)) * P.f (P.e.symm y)

omit [CompactSpace Y] in
private lemma anti_rfac (hy : y ∈ P.e.target) :
    t.anti P.f (P.e.symm y) * P.rfac t y = P.f (P.e.symm y) :=
  inv_mul_cancel_left₀ (mul_ne_zero t.weight_pos.ne'
    ((map_ne_zero _).mpr (L.ne_zero (P.frame hy)))) _

omit [CompactSpace Y] in
private lemma ne_rfac (y) (hy : y ∈ P.e.target) : P.rfac t y ≠ 0 :=
  right_ne_zero_of_mul ((P.anti_rfac t hy).symm ▸ L.ne_zero (P.frame hy))

omit [CompactSpace Y] in
private lemma smooth_rfac : ContDiffOn ℝ ∞ (P.rfac t) P.e.target := by
  refine (smoothOn_iff P.e.open_target).mp (fun y hy => ?_)
  obtain ⟨u, _, h, _⟩ := t.potential (P.frame hy)
  refine (((expForm (-u)).smoothOn_value trivial).comp (P.e.symm.smoothAt hy)).congr ?_
  filter_upwards [P.e.open_target.eventually_mem hy, (P.e.symm.continuousAt hy).eventually h]
    with z hz e
  exact mul_left_cancel₀ (t.anti_ne (P.frame hz)) (e.trans (P.anti_rfac t hz).symm)

omit [CompactSpace Y] in
private lemma loc_anti (hy : y ∈ P.e.target) {a : Form Y}
    (ha : Models (P.e.symm y) A.1 (t.anti P.f) a) :
    P.rfac t y • P.loc y A = a.eval P.e.symm y := by
  apply smul_right_injective _ (t.anti_ne (P.frame hy))
  dsimp only; rw [smul_smul, P.anti_rfac t hy, P.val hy]
  exact Models.read (s := ⟨_, P.e, y, hy⟩) ha

abbrev wfac := t.ω.form.eval P.e.symm

private lemma loc_dirac (hy : y ∈ P.e.target) (A : L.forms) :
    P.loc y (NegSetting.dirac t A) = negLocalD (P.wfac t) (P.rfac t) (fun z => P.loc z A) y := by
  obtain ⟨a, ha⟩ := t.model_anti A (P.frame hy)
  have e :
      (fun z => P.rfac t z • hstar (P.wfac t z) (P.loc z A)) =ᶠ[𝓝 y] (t.ω.S a).eval P.e.symm := by
    filter_upwards [P.e.open_target.eventually_mem hy,
      (P.e.symm.continuousAt hy).eventually ha.persist] with z hz h
    rw [← map_smul, P.loc_anti t hz h, t.ω.eval_S P.e hz]
  rw [NegSetting.dirac, LinearMap.add_apply, map_add, P.loc_db hy, negLocalD, Ext.del_congr e,
    ← eval_del _ (P.e.symm_regAt hy) (tests_chart P.e hy), del_S, eval_neg,
    t.ω.eval_S P.e hy, map_neg, ← P.loc_anti t hy (NegSetting.negModel_bs ha (P.frame hy))]
  unfold wfac
  rw [(hstar (t.ω.form.eval P.e.symm y)).symm_apply_apply, smul_neg,
    inv_smul_smul₀ (P.ne_rfac t y hy), sub_neg_eq_add]

omit [CManifold Y] [T2Space Y] [CompactSpace Y] in
private lemma outside_loc (A : L.forms) (h : A ∈ negSupported L P.K) (y) (hy : y ∈ P.e.target)
    (hn : y ∉ P.e '' P.K) : P.loc y A = 0 := by
  rw [loc, dite_eq_left hy]
  have z := h ⟨_, P.e, y, hy⟩ (fun hx => hn ⟨_, hx, P.e.right_inv hy⟩)
  exact (congrArg (_ • ·) z).trans (smul_zero _)

omit [CompactSpace Y] in
private lemma localize (a : Cn P.n → Ext (Cn P.n)) (ha : ContDiffOn ℝ ∞ a P.e.target)
    (hz : ∀ y ∈ P.e.target, y ∉ P.e '' P.K → a y = 0) :
    ∃ A ∈ negSupported L P.K, ∀ y ∈ P.e.target, P.loc y A = a y := by
  obtain ⟨v, hv, e⟩ := exists_supportedIn_chart P.e P.compact.isClosed P.sub a
    ((smoothOn_iff P.e.open_target).mpr ha) hz
  let A : Raw Y := fun s => P.f s.pt • s.read v
  have m x : Models x A P.f v := Eventually.of_forall (fun _ => rfl)
  have k (s : Spot Y) (hs : s.pt ∉ P.K) : A s = 0 := by
    change _ • s.read v = 0
    have z : v.EqAt 0 s.pt := hv _ hs
    rw [s.reads_eq.mpr z, map_zero, smul_zero]
  have sm : A ∈ L.forms := by
    refine mem_forms fun x => ?_
    by_cases hx : x ∈ P.K
    · exact ⟨_, P.hf x (P.sub hx), _, m x⟩
    obtain ⟨_, hf⟩ := L.cover x
    exact ⟨_, hf, _, negZero_model P.compact.isClosed k hx _⟩
  exact ⟨⟨A, sm⟩, k, fun y hy => (P.loc_eq hy (m _)).trans (e y hy)⟩

def dloc (y : Cn P.n) := P.rfac t y • density (P.wfac t y) P.b

private lemma pairing (A B : L.forms) (h : A ∈ negSupported L P.K) :
    NegSetting.ip t A B = ∫ y in P.e '' P.K,
      P.dloc t y (P.loc y A) (P.loc y B) ∂(coordMeasure (coords P.b)) := by
  have hp : (t.pair A B).SupportedIn P.K := by
    intro x hx
    obtain ⟨s, rfl⟩ := Spot.exists_pt x
    refine s.reads_eq.mp ?_
    rw [t.read_pair, h s hx, map_zero, map_zero, zero_mul, smul_zero, map_zero]
  rw [NegSetting.ip, manifoldIntegral_eq P.e P.paired P.compact P.sub hp]
  refine MeasureTheory.setIntegral_congr_fun (compact_chart _ P.compact P.sub).measurableSet
    (fun y hy => ?_)
  have mem := image_chart _ P.sub hy
  let s : Spot Y := ⟨_, P.e, y, mem⟩
  change Ext.eval P.b (s.read (t.pair A B)) = _
  rw [t.read_pair]
  dsimp only [s]
  rw [← P.val mem, ← P.val mem, Ext.bar_smul, map_smul rev, map_smul (hstar _), smul_mul_assoc,
    mul_smul_comm, ← smul_assoc, smul_eq_mul, smul_smul, map_smul, ← density_def,
    dloc, LinearMap.smul_apply, LinearMap.smul_apply]
  rfl

def chart :
    letI := t.normed
    letI := t.ips
    EllipticChart (Ext (Cn P.n)) t.dirac (coords P.b) P.e.target (P.e '' P.K) :=
  letI := t.normed
  letI := t.ips
  have sm := smooth_chart P.e t.ω.form
  have pw y : y ∈ P.e.target → Positive (P.wfac t y) := t.ω.positive P.e
  have pos y (hy : y ∈ P.e.target) := fun v =>
    t.ω.density_pos P.e hy P.b P.paired (a := v)
  { isOpen := P.e.open_target
    compact := compact_chart _ P.compact P.sub
    sub := image_chart _ P.sub
    side := P.side
    eval := P.loc
    smooth := P.smooth
    S := negSupported L P.K
    outside := P.outside_loc
    preserve := t.preserve P.compact.isClosed
    localize := P.localize
    H := P.dloc t
    smooth_H := ((P.smooth_rfac t).comp contDiffOn_fst fun _ h => h.1).smul
      (density_smooth (sm.comp contDiffOn_fst fun _ h => h.1)
        (fun _ h => pw _ h.1) P.b contDiffOn_snd.fst contDiffOn_snd.snd)
    nondeg := fun y hy v h => by_contra fun ne =>
      smul_ne_zero (P.ne_rfac t y hy) (pos y hy v ne).ne' h
    pairing := P.pairing t
    smooth_D := fun A h => (negLocalD_smooth P.e.open_target sm pw
      (P.smooth_rfac t) (P.ne_rfac t) isOpen_ne (fun z y => P.loc y (A z)) h).congr
      (fun _ hy => P.loc_dirac t hy.1 _)
    σ := fun y => negSig (P.wfac t y)
    homog := fun _ _ _ _ => negSig_smul ..
    smooth_sym := fun _ => negSig_smooth (sm.comp contDiffOn_fst fun _ h => h.1)
      (fun _ h => pw _ h.1) contDiffOn_snd _
    phase := fun ξ A B h y hy =>
      (P.loc_dirac t hy B).trans
        ((negLocalD_phase ξ P.e.open_target sm pw (P.smooth_rfac t) (P.ne_rfac t)
          (P.smooth A) (b := fun x => P.loc x B) h hy).trans
          (congrArg (wave ξ y • ·)
            (congrArg (negSig (P.wfac t y) ξ (P.loc y A) + ·) (P.loc_dirac t hy A).symm)))
    elliptic := fun y hy z hz => negSig_inj z.1 _ _ (pos y hy) z.2 hz }

def timesQ (A : L.forms) : L.forms := by
  refine ⟨fun s => (P.q s.pt : ℂ) • A.1 s, ?_⟩
  intro x f hf
  obtain ⟨a, ha⟩ := model A hf
  refine ⟨P.toPatch.cut a, ?_⟩
  filter_upwards [ha] with s h
  rw [h, smul_comm]
  exact congrArg _ (P.toPatch.eval_cut a (s.e.symm.smoothAt s.hy)).symm

lemma detection :
    letI := t.normed
    letI := t.ips
    Detection t.dirac P.timesQ := by
  let := t.normed
  let := t.ips
  have sm (g : Y → ℝ) (hg : ∀ x, SmoothAt g x) :
      ContDiffOn ℝ ∞ (fun y => (↑(g (P.e.symm y)) : ℂ)) P.e.target :=
    RegOn.contDiffOn (k := .smooth) (fun _ hy => (hg _).ofReal.comp (P.e.symm.smoothAt hy))
  refine (P.chart t).detection t.ip_dirac _ _ _ (sm P.p P.smooth_p) (sm P.q P.smooth_q) ?_ ?_ ?_
  · intro y hy hn
    obtain ⟨h1, h2⟩ := P.outside _ (fun hx => hn ⟨_, hx, P.e.right_inv hy⟩)
    exact ⟨Complex.ofReal_eq_zero.mpr h1, Complex.ofReal_eq_zero.mpr h2⟩
  · intro A
    change P.timesQ A ∈ negSupported L P.K
    intro s hs
    change (P.q s.pt : ℂ) • A.1 s = 0
    rw [(P.outside _ hs).2, Complex.ofReal_zero, zero_smul]
  · intro A y hy
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, P.pq]
    change P.loc y (P.timesQ A) = (P.q (P.e.symm y) : ℂ) • P.loc y A
    rw [loc, dite_eq_left (image_chart _ P.sub hy)]
    exact smul_comm _ (P.q (P.e.symm y) : ℂ) _

end NegFPatch

namespace NegSetting

variable (t : NegSetting L)

def Split := IsCompl (LinearMap.ker t.dirac) (LinearMap.range t.dirac)

theorem split : t.Split := by
  let := t.normed
  let := t.ips
  refine (Detection.splitting ?_ t.ip_dirac).2
  obtain ⟨ι, _, P, h⟩ := negPatches L
  have e : (fun A => ∑ i, (P i).timesQ A) = id := by
    funext A
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext s
    rw [Finset.sum_apply]
    change ∑ i, ((P i).q s.pt : ℂ) • A.1 s = A.1 s
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, h, Complex.ofReal_one, one_smul]
  rw [← e]
  exact Detection.sum _ _ fun i => (P i).detection t

/-- Shifted weight operator `t.H - j • id`. -/
private def shiftH (t : NegSetting L) (j : ℤ) : Module.End ℂ L.forms :=
  t.H - (j : ℂ) • LinearMap.id

/-- Product of weighted shifted weight operators over a list `js : List (ℤ × ℂ)`. -/
private def polyW (t : NegSetting L) : List (ℤ × ℂ) → Module.End ℂ L.forms
  | [] => LinearMap.id
  | (j, c) :: js => (c • shiftH t j).comp (polyW t js)

private def lagList (S : List ℤ) (k : ℤ) : List (ℤ × ℂ) :=
  S.map fun j => (j, ((k - j : ℤ) : ℂ)⁻¹)

/-- Lagrange spectral projection onto the `t.H = k` eigenspace. -/
private def lagrange (t : NegSetting L) (S : List ℤ) (k : ℤ) : Module.End ℂ L.forms :=
  polyW t (lagList S k)

omit [CompactSpace Y] in
private lemma polyW_apply_H (js : List (ℤ × ℂ)) (A : L.forms) :
    polyW t js (t.H A) = t.H (polyW t js A) := by
  induction js with
  | nil => rfl
  | cons p js ih =>
    rcases p with ⟨j, c⟩
    change (c • shiftH t j) (polyW t js (t.H A)) = t.H ((c • shiftH t j) (polyW t js A))
    rw [ih]
    simp only [shiftH, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_smul, map_sub]

private lemma polyW_apply_lap (js : List (ℤ × ℂ)) (A : L.forms) :
    polyW t js (t.lap A) = t.lap (polyW t js A) := by
  induction js with
  | nil => rfl
  | cons p js ih =>
    rcases p with ⟨j, c⟩
    change (c • shiftH t j) (polyW t js (t.lap A)) = t.lap ((c • shiftH t j) (polyW t js A))
    rw [ih]
    simp only [shiftH, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_smul, map_sub, t.H_lap]

omit [CompactSpace Y] in
private lemma polyW_eigen (js : List (ℤ × ℂ)) {m : ℤ} {A : L.forms} (hA : t.H A = (m : ℂ) • A) :
    polyW t js A = ((js.map fun p => p.2 * ((m - p.1 : ℤ) : ℂ)).prod) • A := by
  induction js with
  | nil => simp [polyW]
  | cons p js ih =>
    rcases p with ⟨j, c⟩
    change (c • shiftH t j) (polyW t js A) = _
    rw [ih, List.map_cons, List.prod_cons]
    simp only [LinearMap.smul_apply, shiftH, LinearMap.sub_apply, LinearMap.id_apply, smul_sub]
    rw [map_smul, hA]
    simp only [smul_smul]
    rw [← sub_smul]
    congr 1
    push_cast
    ring

omit [CompactSpace Y] in
private lemma lagrange_eigen_ne (S : List ℤ) {k m : ℤ} (hm : m ∈ S)
    {A : L.forms} (hA : t.H A = (m : ℂ) • A) : lagrange t S k A = 0 := by
  unfold lagrange
  rw [polyW_eigen t _ hA]
  have h0 : (0 : ℂ) ∈ ((lagList S k).map fun p => p.2 * ((m - p.1 : ℤ) : ℂ)) := by
    rw [List.mem_map]
    exact ⟨(m, ((k - m : ℤ) : ℂ)⁻¹), List.mem_map.mpr ⟨m, hm, rfl⟩, by simp⟩
  rw [List.prod_eq_zero h0, zero_smul]

omit [CompactSpace Y] in
private lemma lagrange_eigen_eq (S : List ℤ) {k : ℤ} (hk : k ∉ S)
    {A : L.forms} (hA : t.H A = (k : ℂ) • A) : lagrange t S k A = A := by
  unfold lagrange
  rw [polyW_eigen t _ hA]
  have h1 : ∀ p ∈ lagList S k, p.2 * ((k - p.1 : ℤ) : ℂ) = 1 := by
    rintro ⟨j, c⟩ hp
    rw [lagList, List.mem_map] at hp
    obtain ⟨j', hj', heq⟩ := hp
    cases heq
    have hne : k ≠ j := fun h => hk (h ▸ hj')
    have hne' : ((k - j : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    exact inv_mul_cancel₀ hne'
  have hprod : ((lagList S k).map fun p => p.2 * ((k - p.1 : ℤ) : ℂ)).prod = 1 := by
    have hgen : ∀ l : List (ℤ × ℂ), (∀ p ∈ l, p.2 * ((k - p.1 : ℤ) : ℂ) = 1) →
        (l.map fun p => p.2 * ((k - p.1 : ℤ) : ℂ)).prod = 1 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [hl a (List.mem_cons_self ..), one_mul,
          ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))]
    exact hgen _ h1
  rw [hprod, one_smul]

private lemma shiftH_db (j : ℤ) (A : L.forms) :
    shiftH t (j + 1) (db L A) = db L (shiftH t j A) := by
  rw [shiftH, shiftH, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply, t.weight_db A,
    map_sub, map_smul]
  push_cast
  module

private lemma shiftH_bs (j : ℤ) (A : L.forms) :
    shiftH t (j - 1) (t.bs A) = t.bs (shiftH t j A) := by
  rw [shiftH, shiftH, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply, t.weight_bs A,
    map_sub, map_smul]
  push_cast
  module

private lemma polyW_db (js : List (ℤ × ℂ)) (A : L.forms) :
    polyW t (js.map fun p => (p.1 + 1, p.2)) (db L A) = db L (polyW t js A) := by
  induction js with
  | nil => rfl
  | cons p js ih =>
    rcases p with ⟨j, c⟩
    change (c • shiftH t (j + 1)) (polyW t (js.map fun p => (p.1 + 1, p.2)) (db L A)) =
      db L ((c • shiftH t j) (polyW t js A))
    rw [ih, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, shiftH_db]

private lemma polyW_bs (js : List (ℤ × ℂ)) (A : L.forms) :
    polyW t (js.map fun p => (p.1 - 1, p.2)) (t.bs A) = t.bs (polyW t js A) := by
  induction js with
  | nil => rfl
  | cons p js ih =>
    rcases p with ⟨j, c⟩
    change (c • shiftH t (j - 1)) (polyW t (js.map fun p => (p.1 - 1, p.2)) (t.bs A)) =
      t.bs ((c • shiftH t j) (polyW t js A))
    rw [ih, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, shiftH_bs]

private lemma lagrange_db (S : List ℤ) (k : ℤ) (A : L.forms) :
    lagrange t (S.map (· + 1)) k (db L A) = db L (lagrange t S (k - 1) A) := by
  unfold lagrange
  have hmap : lagList (S.map (· + 1)) k = (lagList S (k - 1)).map (fun p => (p.1 + 1, p.2)) := by
    simp only [lagList, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    refine Prod.ext rfl ?_
    dsimp only [Function.comp_apply]
    have heq : k - (j + 1) = k - 1 - j := by omega
    rw [heq]
  rw [hmap, polyW_db]

private lemma lagrange_bs (S : List ℤ) (k : ℤ) (A : L.forms) :
    lagrange t (S.map (· - 1)) k (t.bs A) = t.bs (lagrange t S (k + 1) A) := by
  unfold lagrange
  have hmap : lagList (S.map (· - 1)) k = (lagList S (k + 1)).map (fun p => (p.1 - 1, p.2)) := by
    simp only [lagList, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    refine Prod.ext rfl ?_
    dsimp only [Function.comp_apply]
    have heq : k - (j - 1) = k + 1 - j := by omega
    rw [heq]
  rw [hmap, polyW_bs]

/-- Pointwise degree-`d` projection on `L.forms`. -/
private def projD (L : Frames Y) (d : ℤ) : Module.End ℂ L.forms :=
  pointwise (fun _ => Ext.proj d) (Form.proj d) (fun s a => eval_proj d a s.e.symm s.y)

omit [T2Space Y] [CompactSpace Y] in
private lemma sum_projD_surface (hdim : ∀ y : Y, cdim y = 2) (A : L.forms) :
    ∑ d ∈ Finset.Icc 0 4, projD L d A = A := by
  apply Subtype.ext; funext s
  have hsn : s.n = 2 := by
    have h1 : cdim s.pt = s.n := hasDim_iff.mp ⟨_, s.e.map_target s.hy⟩
    exact h1.symm.trans (hdim s.pt)
  have hfr : (Module.finrank ℝ (Cn s.n) : ℤ) = 4 := by
    have h1 : Module.finrank ℝ (Cn s.n) = 2 * s.n := by
      change Module.finrank ℝ (Fin s.n → ℂ) = 2 * s.n
      rw [Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex]
      omega
    omega
  have hsum : ∀ v : Ext (Cn s.n), ∑ d ∈ Finset.Icc 0 4, Ext.proj d v = v := by
    intro v
    have h1 : (Finset.Icc (0 : ℤ) (Module.finrank ℝ (Cn s.n))).sum (fun d => Ext.proj d v) = v := by
      refine Ext.ext_proj fun k => ?_
      rw [map_sum]
      rw [Finset.sum_eq_single k
        (fun j _ hjk => by rw [Ext.proj_proj, ite_eq_right (Ne.symm hjk)])
        (fun hk => by
          have hbd := (Ext.hasDeg_proj k v).bounds
          by_cases h0 : Ext.proj k v = 0
          · rw [h0, map_zero]
          · exact (hk (Finset.mem_Icc.mpr (hbd h0))).elim)]
      rw [Ext.proj_proj, ite_eq_left rfl]
    rwa [hfr] at h1
  change ∑ d ∈ Finset.Icc 0 4, Ext.proj d (A.1 s) = A.1 s
  exact hsum (A.1 s)

variable (t : NegSetting L)

omit [CompactSpace Y] in
private lemma projD_H (hdim : ∀ y : Y, cdim y = 2) (d : ℤ) (A : L.forms) :
    t.H (projD L d A) = ((d - 2 : ℤ) : ℂ) • projD L d A := by
  apply Subtype.ext; funext s
  have hsn : s.n = 2 := by
    have h1 : cdim s.pt = s.n := hasDim_iff.mp ⟨_, s.e.map_target s.hy⟩
    exact h1.symm.trans (hdim s.pt)
  have hcn : Module.finrank ℂ (Cn s.n) = 2 := by rw [finrank_cn, hsn]
  change extWeight (Ext.proj d (A.1 s)) = ((d - 2 : ℤ) : ℂ) • Ext.proj d (A.1 s)
  rw [extWeight_eq (Ext.hasDeg_proj d (A.1 s)), hcn]
  congr 1; push_cast; ring

omit [CompactSpace Y] in
private lemma polyW_H_eq_sum_projD {js : List (ℤ × ℂ)} (hdim : ∀ y : Y, cdim y = 2)
    {f : ℤ → ℂ} (A : L.forms)
    (hf : ∀ m ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
      ∀ B : L.forms, t.H B = (m : ℂ) • B → polyW t js B = f m • B) :
    polyW t js A = ∑ d ∈ Finset.Icc 0 4, f ((d : ℤ) - 2) • projD L d A := by
  conv_lhs => rw [← sum_projD_surface hdim A]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Finset.mem_Icc.mp hd
  have hm : (d : ℤ) - 2 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  exact hf _ hm _ (projD_H t hdim d A)

omit [CompactSpace Y] in
private lemma lagrange_H (S : List ℤ) {k : ℤ} (hdim : ∀ y : Y, cdim y = 2)
    (hS : ∀ m ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), m ≠ k → m ∈ S) (hkS : k ∉ S)
    (A : L.forms) :
    t.H (lagrange t S k A) = (k : ℂ) • lagrange t S k A := by
  have hsum := polyW_H_eq_sum_projD t hdim (js := lagList S k)
    (f := fun m => if m = k then 1 else 0) A fun m hm B hB => by
      by_cases hmk : m = k
      · subst hmk; simp only [ite_true, one_smul]; exact lagrange_eigen_eq t S hkS hB
      · simp only [hmk, ite_false, zero_smul]; exact lagrange_eigen_ne t S (hS m hm hmk) hB
  change t.H (polyW t (lagList S k) A) = (k : ℂ) • polyW t (lagList S k) A
  rw [hsum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, projD_H t hdim d A, smul_smul, smul_smul]
  have hcoeff : (if (d : ℤ) - 2 = k then (1 : ℂ) else 0) * ((d - 2 : ℤ) : ℂ) =
      (k : ℂ) * (if (d : ℤ) - 2 = k then (1 : ℂ) else 0) := by
    split_ifs with h
    · subst h; push_cast; ring
    · simp
  rw [hcoeff]

private lemma lap_eq_zero_of_H_neg_one {β : L.forms}
    (hH_β : t.H β = (-1 : ℂ) • β) (hlap_β : t.lap β = 0) : β = 0 := by
  apply t.vanish
  have h0 : t.ip β (t.lap β) = 0 := by rw [hlap_β, t.ip_zero]
  rw [t.nakano β, t.ip_sub, t.ip_add', hH_β, t.ip_smul', t.ip_smul'] at h0
  have h1 : t.ip β (t.dn (t.ns β)) = t.ip (t.ns β) (t.ns β) := by
    rw [← t.ip_conj, t.ip_dn, t.ip_conj]
  have h2 : t.ip β (t.ns (t.dn β)) = t.ip (t.dn β) (t.dn β) := by
    rw [← t.ip_conj, t.ip_ns, t.ip_conj]
  rw [h1, h2] at h0
  have hnn1 : 0 ≤ t.ip (t.ns β) (t.ns β) := t.ip_nonneg _
  have hnn2 : 0 ≤ t.ip (t.dn β) (t.dn β) := t.ip_nonneg _
  have hnn3 : 0 ≤ t.ip β β := t.ip_nonneg _
  have hpi : 0 ≤ (2 * Real.pi : ℂ) := by
    exact_mod_cast (mul_nonneg (by norm_num) Real.pi_pos.le)
  have h12 : 0 ≤ t.ip (t.ns β) (t.ns β) + t.ip (t.dn β) (t.dn β) := add_nonneg hnn1 hnn2
  have h3 : (2 * Real.pi : ℂ) * t.ip β β = 0 := by
    have hsum0 : (t.ip (t.ns β) (t.ns β) + t.ip (t.dn β) (t.dn β)) +
        (2 * Real.pi : ℂ) * t.ip β β = 0 := by
      simpa [smul_eq_mul] using h0
    exact (add_eq_zero_iff_of_nonneg h12 (mul_nonneg hpi hnn3)).mp hsum0 |>.2
  exact (mul_eq_zero.mp h3).resolve_left (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero)

/-- Negative-curvature Kodaira vanishing on a complex surface: every `∂̄`-closed `(0, 1)`-form in
`L` (with curvature `-ω`) is `∂̄`-exact via a global `(0, 0)`-form. -/
theorem negSolve_zero_one (hdim : ∀ y : Y, cdim y = 2) (α : L.forms)
    (hH : t.H α = (-1 : ℂ) • α) (hdb : db L α = 0) :
    ∃ γ : L.forms, db L γ = α ∧ t.H γ = (-2 : ℂ) • γ := by
  have htop := t.split.sup_eq_top
  obtain ⟨αh, hαh, _, ⟨η, rfl⟩, hαeq⟩ := Submodule.mem_sup.mp
    (htop.symm ▸ Submodule.mem_top (x := α))
  have hαeq' : α = αh + db L η + t.bs η := by
    rw [← hαeq]; simp only [dirac, LinearMap.add_apply, add_assoc]
  have hlap_αh : t.lap αh = 0 := by
    rw [lap, Module.End.mul_apply, LinearMap.mem_ker.mp hαh, map_zero]
  have hP1_α : lagrange t [-3, -2, 0, 1, 2, 3] (-1) α = α :=
    lagrange_eigen_eq t [-3, -2, 0, 1, 2, 3] (by decide) (by rwa [Int.cast_neg, Int.cast_one])
  have hP1_db : lagrange t [-3, -2, 0, 1, 2, 3] (-1) (db L η) =
      db L (lagrange t [-4, -3, -1, 0, 1, 2] (-2) η) :=
    lagrange_db t [-4, -3, -1, 0, 1, 2] (-1) η
  have hP1_bs : lagrange t [-3, -2, 0, 1, 2, 3] (-1) (t.bs η) =
      t.bs (lagrange t [-2, -1, 1, 2, 3, 4] 0 η) :=
    lagrange_bs t [-2, -1, 1, 2, 3, 4] (-1) η
  have hβ_eq : lagrange t [-3, -2, 0, 1, 2, 3] (-1) αh =
      α - db L (lagrange t [-4, -3, -1, 0, 1, 2] (-2) η) -
        t.bs (lagrange t [-2, -1, 1, 2, 3, 4] 0 η) := by
    have h1 : lagrange t [-3, -2, 0, 1, 2, 3] (-1) α =
        lagrange t [-3, -2, 0, 1, 2, 3] (-1) αh +
        lagrange t [-3, -2, 0, 1, 2, 3] (-1) (db L η) +
        lagrange t [-3, -2, 0, 1, 2, 3] (-1) (t.bs η) := by
      rw [hαeq', map_add, map_add]
    rw [← hP1_α, h1, hP1_db, hP1_bs]
    abel
  have hH_γ : t.H (lagrange t [-4, -3, -1, 0, 1, 2] (-2) η) =
      (-2 : ℂ) • lagrange t [-4, -3, -1, 0, 1, 2] (-2) η := by
    simpa using lagrange_H t [-4, -3, -1, 0, 1, 2] (k := -2) hdim
      (fun m hm hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact (hne rfl).elim
        · decide
        · decide
        · decide
        · decide)
      (by decide) η
  have hH_δ : t.H (lagrange t [-2, -1, 1, 2, 3, 4] 0 η) =
      (0 : ℂ) • lagrange t [-2, -1, 1, 2, 3, 4] 0 η := by
    simpa using lagrange_H t [-2, -1, 1, 2, 3, 4] (k := 0) hdim
      (fun m hm hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact (hne rfl).elim
        · decide
        · decide)
      (by decide) η
  have hH_β : t.H (lagrange t [-3, -2, 0, 1, 2, 3] (-1) αh) =
      (-1 : ℂ) • lagrange t [-3, -2, 0, 1, 2, 3] (-1) αh := by
    rw [hβ_eq, map_sub, map_sub, t.weight_db, hH_γ, t.weight_bs, hH_δ, hH]
    simp only [map_smul, zero_smul, map_zero, zero_sub]
    module
  have hlap_β : t.lap (lagrange t [-3, -2, 0, 1, 2, 3] (-1) αh) = 0 := by
    unfold lagrange
    exact (polyW_apply_lap t (lagList [-3, -2, 0, 1, 2, 3] (-1)) αh).symm.trans
      (by rw [hlap_αh, map_zero])
  have hβ_zero : lagrange t [-3, -2, 0, 1, 2, 3] (-1) αh = 0 :=
    t.lap_eq_zero_of_H_neg_one hH_β hlap_β
  have hu_zero : t.bs (lagrange t [-2, -1, 1, 2, 3, 4] 0 η) = 0 := by
    apply t.vanish
    have hα_u : α = db L (lagrange t [-4, -3, -1, 0, 1, 2] (-2) η) +
        t.bs (lagrange t [-2, -1, 1, 2, 3, 4] 0 η) := by
      rw [hβ_zero, sub_sub] at hβ_eq
      exact sub_eq_zero.mp hβ_eq.symm
    have h0 : t.ip (t.bs (lagrange t [-2, -1, 1, 2, 3, 4] 0 η)) α = 0 := by
      rw [t.ip_bs, hdb, t.ip_zero]
    rw [hα_u, t.ip_add', t.ip_bs, db_sq, t.ip_zero, zero_add] at h0
    exact h0
  refine ⟨lagrange t [-4, -3, -1, 0, 1, 2] (-2) η, ?_, hH_γ⟩
  rw [hβ_zero, hu_zero, sub_zero] at hβ_eq
  exact (sub_eq_zero.mp hβ_eq.symm).symm

end NegSetting

end NegPDE

/-! ### Connecting `negSolve_zero_one` to `Subsingleton ((1 / B).toMod.ab.H 1)` -/

section NegToDolb

variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [T2Space Y]
  [CompactSpace Y] [ParacompactSpace Y]

private lemma hasDeg_zero_of_extWeight {n : ℕ} (hn : Module.finrank ℂ (Cn n) = 2)
    {v : Ext (Cn n)} (hv : extWeight v = (-2 : ℂ) • v) : v.HasDeg 0 := by
  have hsum4 : ∀ u : Ext (Cn n), ∑ d ∈ Finset.Icc (0 : ℤ) 4, Ext.proj d u = u := by
    intro u
    have hfr : (Module.finrank ℝ (Cn n) : ℤ) = 4 := by
      have h1 : Module.finrank ℝ (Cn n) = 4 := by
        rw [← Module.finrank_mul_finrank ℝ ℂ (Cn n), hn]
        simp [Complex.finrank_real_complex]
      exact_mod_cast h1
    have h1 : (Finset.Icc (0 : ℤ) (Module.finrank ℝ (Cn n))).sum (fun d => Ext.proj d u) = u := by
      refine Ext.ext_proj fun k => ?_
      rw [map_sum]
      rw [Finset.sum_eq_single k
        (fun j _ hjk => by rw [Ext.proj_proj, ite_eq_right (Ne.symm hjk)])
        (fun hk => by
          have hbd := (Ext.hasDeg_proj k u).bounds
          by_cases h0 : Ext.proj k u = 0
          · rw [h0, map_zero]
          · exact (hk (Finset.mem_Icc.mpr (hbd h0))).elim)]
      rw [Ext.proj_proj, ite_eq_left rfl]
    rwa [hfr] at h1
  have hkill : ∀ d ∈ Finset.Icc (0 : ℤ) 4, d ≠ 0 → Ext.proj d v = 0 := by
    intro d hd hd0
    have hew : extWeight v = ∑ j ∈ Finset.Icc (0 : ℤ) 4, ((j - 2 : ℤ) : ℂ) • Ext.proj j v := by
      conv_lhs => rw [← hsum4 v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [extWeight_eq (Ext.hasDeg_proj j v), hn]; congr 1; push_cast; ring
    have hL : Ext.proj d (extWeight v) = ((d - 2 : ℤ) : ℂ) • Ext.proj d v := by
      rw [hew, map_sum]
      simp only [(Ext.proj d).map_smul]
      rw [Finset.sum_eq_single d
        (fun j _ hjd => by rw [Ext.proj_proj, ite_eq_right (Ne.symm hjd), smul_zero])
        (fun h => (h hd).elim)]
      rw [Ext.proj_proj, ite_eq_left rfl]
    have hR : Ext.proj d (extWeight v) = (-2 : ℂ) • Ext.proj d v := by
      rw [hv]; exact (Ext.proj d).map_smul (-2 : ℂ) v
    have hsub : (((d - 2 : ℤ) : ℂ) - (-2 : ℂ)) • Ext.proj d v = 0 := by
      rw [sub_smul, ← hL, ← hR, sub_self]
    have hne : ((d - 2 : ℤ) : ℂ) - (-2 : ℂ) ≠ 0 := by
      have : (d : ℤ) ≠ 0 := hd0
      exact_mod_cast (by omega : (d - 2 : ℤ) - (-2 : ℤ) ≠ 0)
    exact (smul_eq_zero.mp hsub).resolve_left hne
  rw [← Ext.proj_eq_self_iff]
  conv_rhs => rw [← hsum4 v]
  rw [Finset.sum_eq_single 0 (f := fun d => Ext.proj d v) (fun d hd hd0 => hkill d hd hd0)
    (fun h0 => (h0 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)).elim)]

theorem subsingleton_H_one_inv_of_setting (hdim : ∀ y : Y, cdim y = 2)
    {B : HolLine Y} (t : Setting (frames B)) :
    Subsingleton ((1 / B).toMod.ab.H 1) := by
  obtain ⟨nt⟩ := negSetting_of_setting t
  refine subsingleton_H_one_of_dolb (1 / B) fun α hdb => ?_
  let F := frames (1 / B)
  let αF : F.forms := ⟨α.1, fun x f hf => α.2.2.1 x trivial f hf⟩
  have hdbF : db F αF = 0 := by
    apply Subtype.ext
    rw [← dbOnQ_top F 1 α]
    exact congrArg Subtype.val hdb
  have hH_α : nt.H αF = (-1 : ℂ) • αF := by
    apply Subtype.ext; funext s
    obtain ⟨f, a, _, ha, hat⟩ := α.2.2.2 s trivial
    have hsn : s.n = 2 := by
      have h1 : cdim s.pt = s.n := hasDim_iff.mp ⟨_, s.e.map_target s.hy⟩
      exact h1.symm.trans (hdim s.pt)
    have hcn : Module.finrank ℂ (Cn s.n) = 2 := by rw [finrank_cn, hsn]
    change extWeight (α.1 s) = (-1 : ℂ) • α.1 s
    have hread_deg : (s.read a).HasDeg 1 := by
      rw [← Ext.proj_eq_self_iff]
      have hproj : Ext.proj 1 (a.eval s.e.symm s.y) = a.eval s.e.symm s.y := by
        rw [← eval_proj 1 a s.e.symm s.y, hat.deg.proj_eq]
        simp
      exact hproj
    conv_lhs => rw [ha.read, map_smul, extWeight_eq hread_deg, hcn]
    conv_rhs => rw [ha.read, smul_comm]
    congr 1; push_cast; ring
  obtain ⟨γ, hγ_db, hγ_H⟩ := nt.negSolve_zero_one hdim αF hH_α hdbF
  have hγ_mem : γ.1 ∈ formsOnQ F ⊤ 0 := by
    rw [mem_formsOnQ_top_iff]
    refine ⟨γ.2, fun s => ?_⟩
    obtain ⟨f, hf⟩ := F.cover s.pt
    obtain ⟨a, ha⟩ := model γ hf
    obtain ⟨W₁, hW₁_mod, hsW₁⟩ := around_models_to_open ha
    obtain ⟨W₂, hW₂_fr, hsW₂⟩ := around_open (F.persist hf)
    let W : Opens Y := W₁ ⊓ W₂
    have hsW : s.pt ∈ W := ⟨hsW₁, hsW₂⟩
    have hspot_deg : ∀ (r : Spot Y), r.pt ∈ W → (r.read a).HasDeg 0 := by
      intro r hr
      have hrn : r.n = 2 := by
        have h1 : cdim r.pt = r.n := hasDim_iff.mp ⟨_, r.e.map_target r.hy⟩
        exact h1.symm.trans (hdim r.pt)
      have hrcn : Module.finrank ℂ (Cn r.n) = 2 := by rw [finrank_cn, hrn]
      have har : Models r.pt γ.1 f a := hW₁_mod r.pt hr.1
      have hfr : F.frame f r.pt := hW₂_fr hr.2
      have hr_H : extWeight (r.read a) = (-2 : ℂ) • r.read a := by
        have h1 : (nt.H γ).1 r = (-2 : ℂ) • γ.1 r := congrFun (congrArg Subtype.val hγ_H) r
        change extWeight (γ.1 r) = (-2 : ℂ) • γ.1 r at h1
        rw [har.read, map_smul, smul_comm] at h1
        have h2 := congrArg ((f r.pt)⁻¹ • ·) h1
        simp only [← mul_smul] at h2
        rw [← mul_assoc, inv_mul_cancel₀ (F.ne_zero hfr), one_mul, one_smul] at h2
        exact h2
      exact hasDeg_zero_of_extWeight hrcn hr_H
    obtain ⟨b, hb_deg, hb_one, _, hb_ev0⟩ := exists_smooth_cutoff (U := W) hsW
    let a' : Form Y := b * a
    have ha'_mod : Models s.pt γ.1 f a' :=
      ha.switch (g := f) hb_deg (by filter_upwards [hb_one] with y hy; rw [hy, Pi.one_apply, mul_one])
    have ha'_deg : a'.HasDeg 0 := by
      refine hasDeg_of_chart fun n e y hy => ?_
      have hyt : y ∈ e.target := hy.1
      by_cases hWy : e.symm y ∈ W
      · let a₀ : Form Y := Form.proj 0 a
        have ha₀_deg : a₀.HasDeg 0 := Form.hasDeg_proj 0 a
        have hba₀_deg : (b * a₀).HasDeg 0 := by
          simpa using (hb_deg.type_zero.mul ha₀_deg.type_zero).deg
        have hev : a'.eval e.symm =ᶠ[𝓝 y] (b * a₀).eval e.symm := by
          filter_upwards [e.open_target.eventually_mem hyt,
            (e.symm_regAt hyt).continuousAt.eventually (W.isOpen.eventually_mem hWy)] with z hzt hzW
          have hrdeg : Ext.proj 0 (a.eval e.symm z) = a.eval e.symm z := by
            have h := hspot_deg ⟨n, e, z, hzt⟩ hzW
            rw [← Ext.proj_eq_self_iff] at h
            exact h
          change (b * a).eval e.symm z = (b * a₀).eval e.symm z
          rw [eval_mul, eval_mul]
          have ha0 : a.eval e.symm z = (Form.proj 0 a).eval e.symm z := by
            rw [eval_proj 0 a e.symm z, hrdeg]
          exact congrArg (b.eval e.symm z * ·) ha0
        have hlim : a'.eval e.symm y = (b * a₀).eval e.symm y := hev.eq_of_nhds
        change (a'.eval e.symm y).HasDeg 0
        rw [hlim]
        unfold Ext.HasDeg
        rw [← eval_scale 2 (b * a₀) e.symm y, hba₀_deg, eval_smul]
      · have hev : a'.eval e.symm =ᶠ[𝓝 y] (0 : Form Y).eval e.symm := by
          filter_upwards [e.open_target.eventually_mem hyt,
            (e.symm_regAt hyt).continuousAt.eventually (hb_ev0 (e.symm y) hWy)] with z hzt hz
          change (b * a).eval e.symm z = (0 : Form Y).eval e.symm z
          have hb0 : b.eval e.symm z = 0 := by
            rw [hb_deg.eval_deg_zero (e.symm_regAt hzt).smoothAt, hz, map_zero]
          rw [eval_mul, hb0, zero_mul, eval_zero]
        have h0 : a'.eval e.symm y = 0 := hev.eq_of_nhds.trans (eval_zero _ _)
        change (a'.eval e.symm y).HasDeg 0
        rw [h0]
        exact Ext.hasDeg_zero 0
    exact ⟨f, a', hf, ha'_mod, ha'_deg.type_zero⟩
  refine ⟨⟨γ.1, hγ_mem⟩, Subtype.ext ?_⟩
  rw [dbOnQ_top F 0 ⟨γ.1, hγ_mem⟩]
  exact congrArg Subtype.val hγ_db

end NegToDolb

end NegKodaira

/-! ### Part 4a: `RungeVanishing` and `QC.GAGA` -/

section RungeDolbeault

open Analytic Ext Module
open scoped ContDiff ComplexConjugate

variable {ι : Type} [Fintype ι]

private lemma runge_solve {w : Set (ι → ℂ)} (r : RungeExhaustion w)
    {f : (ι → ℂ) → Ext (ι → ℂ)} {p q : ℤ} (hf : SmoothTypeOn w p q f)
    (hd : ∀ x ∈ w, dbar f x = 0) (hq : 0 < q) :
    ∃ g, SmoothTypeOn w p (q - 1) g ∧ EqOn (dbar g) f w := by
  let E := (ι → ℂ)
  let W (n : ℕ) : Set (ι → ℂ) := univ.pi (r.u n)
  have hW (n : ℕ) : W n = univ.pi (r.u n) := rfl
  have op (n : ℕ) : IsOpen (W n) := isOpen_set_pi finite_univ fun i _ => r.isOpen n i
  have cp (n : ℕ) : IsCompact (closure (W n)) := by
    rw [hW, closure_pi_set]; exact isCompact_univ_pi fun i => r.compact n i
  have nextW (n : ℕ) : closure (W n) ⊆ W (n + 1) := by
    rw [hW, closure_pi_set]; exact pi_mono fun i _ => r.step n i
  have mono : Monotone W := monotone_nat_of_le_succ fun n => subset_closure.trans (nextW n)
  have sub (n : ℕ) : W n ⊆ w := (subset_iUnion _ n).trans r.exhaust.subset
  have lift (n : ℕ) {p q : ℤ} {f : (ι → ℂ) → Ext (ι → ℂ)}
      (hf : SmoothTypeOn (W (n + 1)) p q f)
      (hd : ∀ x ∈ W (n + 1), dbar f x = 0) (hq : 0 < q) :
      ∃ g, SmoothTypeOn (W n) p (q - 1) g ∧ EqOn (dbar g) f (W n) :=
    hf.solve_pi hd hq (r.isOpen (n + 1)) (r.isOpen n) (r.compact n) (r.step n)
  have approx_type (n : ℕ) {p q : ℤ} {f : (ι → ℂ) → Ext (ι → ℂ)}
      (ha : AnalyticOnNhd ℂ f (W (n + 1)))
      (ht : ∀ x ∈ W n, (f x).HasType p q) {ε : ℝ} (hε : 0 < ε) :
      ∃ g, SmoothTypeOn w p q g ∧ AnalyticOnNhd ℂ g w ∧ ∀ x ∈ W n, ‖f x - g x‖ ≤ ε := by
    let e := (Ext.basis (finBasis ℂ (Cov (ι → ℂ)))).equivFun.toContinuousLinearEquiv
    let L := (Ext.biproj p q).toContinuousLinearMap.comp e.symm.toContinuousLinearMap
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp L.uniformContinuous ε hε
    have hi (i : Finset (Fin (Module.finrank ℂ (Cov (ι → ℂ))))) :
        AnalyticOnNhd ℂ (fun x => e (f x) i) (W (n + 1)) :=
      fun x hx => ((ContinuousLinearMap.proj (φ := fun _ => ℂ) (R := ℂ) i).analyticAt _).comp
        ((e.analyticAt _).comp (ha x hx))
    choose g hg he using fun i => r.approx n _ (hi i) (δ / 2) (half_pos hδ)
    have hL : AnalyticOnNhd ℂ (fun x => L (fun i => g i x)) w :=
      fun x hx => (L.analyticAt _).comp
        ((regAt_pi.mpr fun i => holAt_of_analyticAt (hg i x hx)).analyticAt)
    refine ⟨_, ⟨fun x hx => ((hL x hx).contDiffAt).restrict_scalars ℝ, fun x _ => hasType_biproj ..⟩,
      hL, fun x hx => ?_⟩
    have hxL : L (e (f x)) = f x :=
      (congrArg (fun v => (Ext.biproj p q).toContinuousLinearMap v) (e.symm_apply_apply (f x))).trans
        (ht x hx).biproj_self
    rw [← dist_eq_norm, ← hxL]
    apply le_of_lt
    apply h
    refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hδ).le).mpr fun i => ?_) (half_lt_self hδ)
    rw [dist_eq_norm]
    exact he i x hx
  have approx_closed (n : ℕ) {p q : ℤ} {f : (ι → ℂ) → Ext (ι → ℂ)}
      (hf : SmoothTypeOn (W (n + 2)) p q f)
      (hd : ∀ x ∈ W (n + 2), dbar f x = 0) (hq : 0 ≤ q) {ε : ℝ} (hε : 0 < ε) :
      ∃ g, SmoothTypeOn w p q g ∧ (∀ x ∈ w, dbar g x = 0) ∧
        AnalyticOnNhd ℂ (f - g) (W n) ∧ ∀ x ∈ W n, ‖f x - g x‖ ≤ ε := by
    rcases hq.eq_or_lt with rfl | hq
    · have ha : AnalyticOnNhd ℂ f (W (n + 2)) := by
        intro x hx
        rw [analyticAt_iff]
        refine ((op _).eventually_mem hx).mono fun y hy => ?_
        exact (analyticity (hf.diff hy)
          (((op _).eventually_mem hy).mono fun _ hz => hf.type hz)).mpr (hd y hy)
      obtain ⟨g, hg, hga, e⟩ := approx_type (f := f) (p := p) n
        (ha.mono (mono (by omega))) (fun _ hx => hf.type (mono (by omega) hx)) hε
      exact ⟨g, hg, fun x hx => dbar_eq_zero (hga x hx).differentiableAt,
        (ha.mono (mono (by omega))).sub (hga.mono (sub n)), e⟩
    · obtain ⟨v, hv, ev⟩ := lift (n := n + 1) hf hd hq
      obtain ⟨z, hz, ez⟩ := hv.extend (op _) (cp _) (nextW n)
      have dz := hz.dbar isOpen_univ
      rw [sub_add_cancel] at dz
      have eq : EqOn (dbar z) f (W n) := by
        intro x hx
        rw [dbar_congr (ez.eventuallyEq_of_mem ((op n).mem_nhds hx))]
        exact ev (mono (Nat.le_succ n) hx)
      refine ⟨_, dz.mono (subset_univ _), fun x _ => hz.dbar_sq isOpen_univ (mem_univ x),
        fun x hx => (analyticAt_const (v := 0)).congr ?_, fun x hx => by rw [eq hx]; simp [hε.le]⟩
      filter_upwards [(op n).eventually_mem hx] with y hy
      rw [Pi.sub_apply, eq hy, sub_self]
  have relation_seq {A : Type} (P : ℕ → A → Prop) (R : ℕ → ℕ → A → A → Prop)
      (init : ∃ a, P 0 a)
      (step : ∀ n a, P n a → ∃ b, P (n + 1) b ∧ R n (n + 1) a b)
      (refl : ∀ n a, R n n a a)
      (trans : ∀ i j k a b c, i ≤ j → R i j a b → R j k b c → R i k a c) :
      ∃ s : ℕ → A, (∀ n, P n (s n)) ∧ ∀ i j, i ≤ j → R i j (s i) (s j) := by
    obtain ⟨a, ha⟩ := init
    choose f hf he using step
    let s : ∀ n, {x // P n x} := Nat.rec ⟨a, ha⟩ (fun n x => ⟨_, hf n x.1 x.2⟩)
    refine ⟨fun n => (s n).1, fun n => (s n).2, fun i j h => ?_⟩
    induction j, h using Nat.le_induction with
    | base => exact refl ..
    | succ j h ih => exact trans _ _ _ _ _ _ h ih (he j _ (s j).2)
  let radius (n : ℕ) : ℝ := (1 / 2) ^ n
  have seq (hf : SmoothTypeOn w p q f) (hd : ∀ x ∈ w, dbar f x = 0) (hq : 0 < q) :
      ∃ s : ℕ → E → Ext E,
        (∀ n, SmoothTypeOn (W (n + 2)) p (q - 1) (s n) ∧ EqOn (dbar (s n)) f (W (n + 2))) ∧
        ∀ i j, i ≤ j → AnalyticOnNhd ℂ (s j - s i) (W i) ∧
          ∀ x ∈ W i, dist (s j x) (s i x) ≤ radius i - radius j := by
    have sol (n : ℕ) := lift (n := n) (hf.mono (sub _)) (fun x hx => hd x (sub _ hx)) hq
    refine relation_seq
      (fun n a => SmoothTypeOn (W (n + 2)) p (q - 1) a ∧ EqOn (dbar a) f (W (n + 2)))
      (fun i j a b => AnalyticOnNhd ℂ (b - a) (W i) ∧
        ∀ x ∈ W i, dist (b x) (a x) ≤ radius i - radius j)
      (let ⟨g₀, hg₀, eg₀⟩ := sol 2
       ⟨g₀, hg₀, eg₀⟩) ?_ ?_ ?_
    · rintro n a ⟨ha, ea⟩
      obtain ⟨b, hb, eb⟩ := sol (n + 1 + 2)
      have hsub : W (n + 2) ⊆ W (n + 1 + 2) := mono (by omega)
      have hd' (x) (hx : x ∈ W (n + 2)) : dbar (b - a) x = 0 := by
        rw [dbar_sub (hb.diff (hsub hx)) (ha.diff hx), ea hx, eb (hsub hx), sub_self]
      have hε : 0 < radius n - radius (n + 1) :=
        sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n))
      obtain ⟨c, hc, ec, han, e⟩ := approx_closed n ((hb.mono hsub).sub ha) hd' (by omega) hε
      refine ⟨b - c, ⟨hb.sub (hc.mono (sub _)), fun x hx => ?_⟩, ?_, fun x hx => ?_⟩
      · rw [dbar_sub (hb.diff hx) (hc.diff (sub _ hx)), ec x (sub _ hx), sub_zero, eb hx]
      · rwa [sub_right_comm]
      · rw [dist_eq_norm, Pi.sub_apply, sub_right_comm]
        exact e x hx
    · intro n a
      rw [sub_self]
      exact ⟨fun _ _ => analyticAt_const, by simp⟩
    · rintro i j k a b c hij ⟨han, e⟩ ⟨han', e'⟩
      constructor
      · rw [← sub_add_sub_cancel c b a]
        exact (han'.mono (mono hij)).add han
      · intro x hx
        rw [← sub_add_sub_cancel _ (radius j), add_comm]
        exact (dist_triangle _ (b x) _).trans (add_le_add (e' x (mono hij hx)) (e x hx))
  obtain ⟨s, hs, e⟩ := seq hf hd hq
  let g := fun x => limUnder atTop (fun n => s n x)
  have lim (n : ℕ) : TendstoUniformlyOn s g atTop (W n) := by
    suffices h : UniformCauchySeqOn s atTop (W n) from
      h.tendstoUniformlyOn_of_tendsto fun _ hx => (h.cauchySeq hx).tendsto_limUnder
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have h0 : Tendsto radius atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((eventually_ge_atTop n).and (h0.eventually (gt_mem_nhds hε)))
    have aux (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) (x : E) (hx : x ∈ W n) :
        dist (s j x) (s i x) < ε :=
      ((e i j hij).2 x (mono (hN i hi).1 hx)).trans_lt
        ((sub_le_self _ (by unfold radius; positivity)).trans_lt (hN i hi).2)
    refine ⟨N, fun i hi j hj x hx => ?_⟩
    rcases le_total j i with h | h
    · exact aux j i hj h x hx
    · exact (dist_comm ..).trans_lt (aux i j hi h x hx)
  have an (n : ℕ) : AnalyticOnNhd ℂ (g - s n) (W n) := by
    have hc : TendstoUniformlyOn (fun _ : ℕ => s n) (s n) atTop (W n) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; simp [hε]
    exact analyticOnNhd_of_limit ((lim n).sub hc).tendstoLocallyUniformlyOn
      ((eventually_ge_atTop n).mono fun i hi => (e n i hi).1.differentiableOn) (op _)
  have pt (x : E) (hx : x ∈ w) :
      ContDiffAt ℝ ∞ g x ∧ (g x).HasType p (q - 1) ∧ dbar g x = f x := by
    obtain ⟨n, hx⟩ := mem_iUnion.mp (r.exhaust.symm.subset hx)
    have hx' : x ∈ W (n + 2) := mono (by omega) hx
    have ha : ContDiffAt ℝ ∞ (g - s n) x := (an n x hx).contDiffAt.restrict_scalars ℝ
    refine ⟨by simpa using ha.add ((hs n).1.smooth hx'), ?_, ?_⟩
    · rw [← Ext.biproj_eq_self_iff]
      refine (isClosed_eq (Ext.biproj p (q - 1)).continuous_of_finiteDimensional continuous_id).mem_of_tendsto
        ((lim n).tendsto_at hx) ?_
      exact (eventually_ge_atTop n).mono fun i hi =>
        ((hs i).1.type (mono (by omega) hx)).biproj_self
    · rw [← sub_add_cancel g (s n), dbar_add (ha.differentiableAt (by simp)) ((hs n).1.diff hx'),
        dbar_eq_zero (an n x hx).differentiableAt, zero_add]
      exact (hs n).2 hx'
  exact ⟨g, ⟨fun x hx => (pt x hx).1, fun x hx => (pt x hx).2.1⟩, fun x hx => (pt x hx).2.2⟩

private lemma dolbeaultAcyclic_of_runge {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X]
    (e : Chart X (ι → ℂ)) (he : e.source = univ) (r : RungeExhaustion e.target) :
    ∀ ⦃p q : ℤ⦄ ⦃α : Form X⦄, α.HasType p q → dbar α = 0 → 0 < q →
      ∃ β : Form X, β.HasType p (q - 1) ∧ dbar β = α := by
  intro p q α ha hd hq
  have r' : RungeExhaustion (e.imageOpen ⊤ : Set (ι → ℂ)) := by rw [e.imageOpen_top]; exact r
  obtain ⟨g, hg, eq⟩ := runge_solve r' (ha.smoothType_chart e) (dbar_eval_chart hd e) hq
  simpa only [restr_refl] using solve_of_chart e le_rfl he.symm.subset hg eq

end RungeDolbeault

section HolDolbAug

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [T2Space X]

/-- Local `(0, 0)` form in `frames 1` attached to a holomorphic function germ at `x`. -/
private lemma exists_formsOnQ_zero_of_holAt {x : X} {f : X → ℂ} (hf : HolAt f x) :
    ∃ (W : Opens X) (_ : x ∈ W) (B : formsOnQ (frames (1 : HolLine X)) W 0) (a : Form X),
      a.HasDeg 0 ∧ (∀ y ∈ W, HolAt f y ∧ a.value y = f y ∧ (dbar a).ZeroAt y) ∧
      (∀ t : Spot X, t.pt ∈ W → B.1 t = t.read a) := by
  classical
  have := HasBump.locallyCompactSpace X
  let W₀ : Opens X := ⟨{y | HolAt f y}, isOpen_iff_mem_nhds.mpr fun _ hy => hy.eventually⟩
  have hxW₀ : x ∈ W₀ := hf
  obtain ⟨ρ, hρ_sm, hρ_sub, _, _, hρ_eq⟩ :=
    exists_bump_compact (X := X) isCompact_singleton (by rw [nhdsSet_singleton]; exact W₀.isOpen.mem_nhds hxW₀)
  have hρ_eq' : ρ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by rwa [nhdsSet_singleton] at hρ_eq
  let W : Opens X := ⟨{y | ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, ρ z = 1},
    isOpen_iff_mem_nhds.mpr fun y ⟨U, hU, hyU, hU1⟩ => by
      exact Filter.mem_of_superset (hU.mem_nhds hyU) fun z hz => ⟨U, hU, hz, hU1⟩⟩
  have hxW : x ∈ W := by
    obtain ⟨U, hU1, hU, hxU⟩ := eventually_nhds_iff.mp hρ_eq'
    exact ⟨U, hU, hxU, hU1⟩
  have hW_sub : ∀ y ∈ W, y ∈ W₀ := fun y hy => by
    obtain ⟨U, _, hyU, hU1⟩ := hy
    have hy1 : ρ y = 1 := hU1 y hyU
    exact hρ_sub (subset_closure (show ρ y ≠ 0 by rw [hy1]; exact one_ne_zero))
  let g : X → ℂ := fun y => (ρ y : ℂ) * f y
  have hsm : SmoothOn g (⊤ : Opens X) := fun y _ => by
    by_cases hy : y ∈ W₀
    · exact (RegAt.ofReal (hρ_sm y)).mul ((hy : HolAt f y).smoothAt)
    · have hy0 : y ∉ tsupport ρ := fun h => hy (hρ_sub h)
      have hcompl : IsOpen ((tsupport ρ)ᶜ) := (isClosed_tsupport ρ).isOpen_compl
      exact (regAt_const (c := (0 : ℂ))).congr (by
        filter_upwards [hcompl.mem_nhds hy0] with z hz
        have hz0 : ρ z = 0 := image_eq_zero_of_notMem_tsupport hz
        change (0 : ℂ) = (ρ z : ℂ) * f z
        rw [hz0, Complex.ofReal_zero, zero_mul])
  let a : Form X := ofFun g hsm
  have ha : a.HasDeg 0 := hasDeg_ofFun hsm
  have hf1 : ∀ y ∈ W, (frames (1 : HolLine X)).frame (fun _ => 1) y :=
    fun y _ => ⟨1, LineBundle.regAt_one (HolSheaf X) y, by funext z; simp [vals]⟩
  obtain ⟨B, hBraw⟩ := mk_formsOnQ_of_frame (W := W) hf1 (by simpa using ha.type_zero)
  have hvalW : ∀ y ∈ W, a.value y = f y := fun y hy => by
    rw [value_ofFun (show y ∈ (⊤ : Opens X) from trivial)]
    change (ρ y : ℂ) * f y = f y
    obtain ⟨U, _, hyU, hU1⟩ := hy
    rw [hU1 y hyU, Complex.ofReal_one, one_mul]
  refine ⟨W, hxW, B, a, ha, fun y hy => ⟨hW_sub y hy, hvalW y hy, ?_⟩,
    fun t ht => by simpa [one_smul] using hBraw t ht⟩
  have hholW : HolOn (restr (le_top : W ≤ ⊤) a).value W := fun z hz =>
    (hW_sub z hz : HolAt f z).congr (by
      filter_upwards [W.isOpen.eventually_mem hz] with w hw
      rw [value_restr le_top a hw, hvalW w hw])
  have hdW : dbar (restr (le_top : W ≤ ⊤) a) = 0 :=
    (Form.HasDeg.dbar_eq_zero_iff (by simpa using ha.restr le_top)).mpr hholW
  change (dbar a).EqAt 0 y
  intro m p t hpt hp
  have h1 : (restr (le_top : W ≤ ⊤) (dbar a)).eval p t = (dbar a).eval p t :=
    eval_restr (β := dbar a) (p := p) (t := t) (le := le_top) ⟨hp, hpt.symm ▸ hy⟩
  rw [← dbar_restr (le_top : W ≤ ⊤) a, hdW, eval_zero (U := W)] at h1
  rw [← h1, eval_zero (U := ⊤)]

private def holAugStalkFun (x : X) (v : (HolSheaf X).toAbSh.stalk x) :
    ((DolbCx (frames (1 : HolLine X))).stalk x).E 0 :=
  let hreg := (1 : HolLine X).toMod.exists_regAt v
  let s := hreg.choose
  have hs : HolAt (vals s) x := (HolSheaf.regAt_values hreg.choose_spec.1).1
  let h := exists_formsOnQ_zero_of_holAt hs
  ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) ⟨h.choose_spec.1⟩).f 0 h.choose_spec.2.choose

private lemma holAugStalkFun_spec (x : X) (v : (HolSheaf X).toAbSh.stalk x)
    (W : Opens X) (hxW : x ∈ W) (B : formsOnQ (frames (1 : HolLine X)) W 0)
    (s : (HolSheaf X).Raw) (a : Form X) (hs : (HolSheaf X).RegAt x s) (hsv : s x = v)
    (ha : a.HasDeg 0) (hmod : Models x B.1 (fun _ => 1) a)
    (hval : ∀ᶠ y in 𝓝 x, a.value y = vals s y) :
    holAugStalkFun x v = ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) ⟨hxW⟩).f 0 B := by
  let hreg := (1 : HolLine X).toMod.exists_regAt v
  let s₀ := hreg.choose
  have hs₀ : (HolSheaf X).RegAt x s₀ := hreg.choose_spec.1
  have hs₀v : s₀ x = v := hreg.choose_spec.2
  let h0 := exists_formsOnQ_zero_of_holAt (HolSheaf.regAt_values hs₀).1
  let W₀ : Opens X := h0.choose
  have hxW₀ : x ∈ W₀ := h0.choose_spec.1
  let B₀ : formsOnQ (frames (1 : HolLine X)) W₀ 0 := h0.choose_spec.2.choose
  let a₀ : Form X := h0.choose_spec.2.choose_spec.choose
  have ha₀ : a₀.HasDeg 0 := h0.choose_spec.2.choose_spec.choose_spec.1
  have hB₀val : ∀ y ∈ W₀, a₀.value y = vals s₀ y :=
    fun y hy => (h0.choose_spec.2.choose_spec.choose_spec.2.1 y hy).2.1
  have hB₀raw : ∀ t : Spot X, t.pt ∈ W₀ → B₀.1 t = t.read a₀ :=
    h0.choose_spec.2.choose_spec.choose_spec.2.2
  have hs₀v_ev : vals s₀ =ᶠ[𝓝 x] vals s :=
    vals_eventually_of_regAt_of_eq (L := 1) hs₀ hs (hs₀v.trans hsv.symm)
  have hmodB₀ : Models x B₀.1 (fun _ => 1) a₀ := by
    filter_upwards [tendsto_pt.eventually (W₀.isOpen.eventually_mem hxW₀)] with t ht
    have ht' : t.pt ∈ W₀ := ht
    change B₀.1 t = (1 : ℂ) • t.read a₀
    rw [hB₀raw t ht', one_smul]
  have heq_at : ∀ᶠ y in 𝓝 x, a.EqAt a₀ y := by
    filter_upwards [hval, hs₀v_ev, W₀.isOpen.eventually_mem hxW₀] with z hz1 hz2 hz3
    exact eqAt_of_deg_zero_value_eq ha ha₀ (hz1.trans (hz2.symm.trans (hB₀val z hz3).symm))
  obtain ⟨W₁, hW₁, hxW₁⟩ := around_open heq_at
  obtain ⟨W₂, hW₂, hxW₂⟩ := around_open (eventually_around hmod)
  obtain ⟨W₃, hW₃, hxW₃⟩ := around_open (eventually_around hmodB₀)
  have hdef : holAugStalkFun x v =
      ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) ⟨hxW₀⟩).f 0 B₀ := rfl
  rw [hdef, dolb_cxGerm_eq_iff (frames (1 : HolLine X)) hxW₀ hxW]
  refine ⟨W ⊓ W₁ ⊓ W₀ ⊓ W₂ ⊓ W₃, ⟨⟨⟨⟨hxW, hxW₁⟩, hxW₀⟩, hxW₂⟩, hxW₃⟩,
    fun _ hy => hy.1.1.2, fun _ hy => hy.1.1.1.1, Subtype.ext ?_⟩
  funext t
  dsimp only [restrOnQ_apply]
  by_cases ht : t.pt ∈ W ⊓ W₁ ⊓ W₀ ⊓ W₂ ⊓ W₃
  · have ht' : t.pt ∈ W ⊓ W₁ ⊓ W₀ ⊓ W₂ ⊓ W₃ := ht
    have hswt : B.1 t = t.read a := by simpa using around_self (hW₂ ht.1.2)
    have hmodB₀t : B₀.1 t = t.read a₀ := by simpa using around_self (hW₃ ht.2)
    rw [ite_eq_left ht', ite_eq_left ht', hswt, hmodB₀t]
    exact (Spot.reads_eq t).mpr (hW₁ ht.1.1.1.2).symm
  · have ht' : t.pt ∉ W ⊓ W₁ ⊓ W₀ ⊓ W₂ ⊓ W₃ := ht
    rw [ite_eq_right ht', ite_eq_right ht']

private def holAugStalk (x : X) :
    (HolSheaf X).toAbSh.stalk x →+ ((DolbCx (frames (1 : HolLine X))).stalk x).E 0 :=
  AddMonoidHom.mk' (holAugStalkFun x) fun v w => by
    classical
    obtain ⟨s1, hs1, heq1⟩ := (1 : HolLine X).toMod.exists_regAt v
    obtain ⟨s2, hs2, heq2⟩ := (1 : HolLine X).toMod.exists_regAt w
    obtain ⟨W1, hxW1, B1, a1, ha1, hB1val, hB1raw⟩ :=
      exists_formsOnQ_zero_of_holAt (HolSheaf.regAt_values hs1).1
    obtain ⟨W2, hxW2, B2, a2, ha2, hB2val, hB2raw⟩ :=
      exists_formsOnQ_zero_of_holAt (HolSheaf.regAt_values hs2).1
    have hv_eq : holAugStalkFun x v =
        ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) ⟨hxW1⟩).f 0 B1 :=
      holAugStalkFun_spec x v W1 hxW1 B1 s1 a1 hs1 heq1 ha1 (by
        filter_upwards [tendsto_pt.eventually (W1.isOpen.eventually_mem hxW1)] with t ht
        change B1.1 t = (1 : ℂ) • t.read a1
        rw [hB1raw t ht, one_smul]) (by
        filter_upwards [W1.isOpen.eventually_mem hxW1] with y hy
        exact (hB1val y hy).2.1)
    have hw_eq : holAugStalkFun x w =
        ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) ⟨hxW2⟩).f 0 B2 :=
      holAugStalkFun_spec x w W2 hxW2 B2 s2 a2 hs2 heq2 ha2 (by
        filter_upwards [tendsto_pt.eventually (W2.isOpen.eventually_mem hxW2)] with t ht
        change B2.1 t = (1 : ℂ) • t.read a2
        rw [hB2raw t ht, one_smul]) (by
        filter_upwards [W2.isOpen.eventually_mem hxW2] with y hy
        exact (hB2val y hy).2.1)
    have h12 : (TopSite X).ptOver (W1 ⊓ W2) x := ⟨⟨hxW1, hxW2⟩⟩
    have hle1 : W1 ⊓ W2 ≤ W1 := inf_le_left
    have hle2 : W1 ⊓ W2 ≤ W2 := inf_le_right
    have hvw_eq : holAugStalkFun x (v + w) =
        ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) h12).f 0
          (restrOnQ (frames (1 : HolLine X)) 0 hle1 B1 + restrOnQ (frames (1 : HolLine X)) 0 hle2 B2) := by
      refine holAugStalkFun_spec x (v + w) (W1 ⊓ W2) ⟨hxW1, hxW2⟩ _ (s1 + s2) (a1 + a2)
        (hs1.add hs2) (by rw [Pi.add_apply, heq1, heq2]) (ha1.add ha2) ?_ ?_
      · have hm1 : Models x (restrOnQ (frames (1 : HolLine X)) 0 hle1 B1).1 (fun _ => 1) a1 := by
          filter_upwards [tendsto_pt.eventually (W1.isOpen.eventually_mem hxW1),
            tendsto_pt.eventually ((W1 ⊓ W2).isOpen.eventually_mem ⟨hxW1, hxW2⟩)] with t ht1 ht12
          have ht12' : t.pt ∈ W1 ⊓ W2 := ht12
          change (if t.pt ∈ W1 ⊓ W2 then B1.1 t else 0) = (1 : ℂ) • t.read a1
          rw [ite_eq_left ht12', hB1raw t ht1, one_smul]
        have hm2 : Models x (restrOnQ (frames (1 : HolLine X)) 0 hle2 B2).1 (fun _ => 1) a2 := by
          filter_upwards [tendsto_pt.eventually (W2.isOpen.eventually_mem hxW2),
            tendsto_pt.eventually ((W1 ⊓ W2).isOpen.eventually_mem ⟨hxW1, hxW2⟩)] with t ht2 ht12
          have ht12' : t.pt ∈ W1 ⊓ W2 := ht12
          change (if t.pt ∈ W1 ⊓ W2 then B2.1 t else 0) = (1 : ℂ) • t.read a2
          rw [ite_eq_left ht12', hB2raw t ht2, one_smul]
        exact hm1.add hm2
      · filter_upwards [W1.isOpen.eventually_mem hxW1, W2.isOpen.eventually_mem hxW2] with y hy1 hy2
        rw [Form.value_add a1 a2 y, (hB1val y hy1).2.1, (hB2val y hy2).2.1]
        simp [vals, Pi.add_apply, map_add]
    change holAugStalkFun x (v + w) = holAugStalkFun x v + holAugStalkFun x w
    have hgerm1 : ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) h12).f 0
        (restrOnQ (frames (1 : HolLine X)) 0 hle1 B1) =
        ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) ⟨hxW1⟩).f 0 B1 :=
      (TopSite X).cxGerm_map (dolbPre (frames (1 : HolLine X))) (⟨⟨hle1⟩⟩ : W1 ⊓ W2 ⟶ W1) h12 0 B1
    have hgerm2 : ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) h12).f 0
        (restrOnQ (frames (1 : HolLine X)) 0 hle2 B2) =
        ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) ⟨hxW2⟩).f 0 B2 :=
      (TopSite X).cxGerm_map (dolbPre (frames (1 : HolLine X))) (⟨⟨hle2⟩⟩ : W1 ⊓ W2 ⟶ W2) h12 0 B2
    rw [hv_eq, hw_eq, hvw_eq]
    exact (map_add (((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) h12).f 0) _ _).trans
      (congrArg₂ (· + ·) hgerm1 hgerm2)

private lemma holAugStalk_cycle (x : X) (v : (HolSheaf X).toAbSh.stalk x) :
    ((DolbCx (frames (1 : HolLine X))).stalk x).Cycle (holAugStalk x v) := by
  obtain ⟨s, hs, heq⟩ := (1 : HolLine X).toMod.exists_regAt v
  obtain ⟨W, hxW, B, a, ha, hBval, hBraw⟩ :=
    exists_formsOnQ_zero_of_holAt (HolSheaf.regAt_values hs).1
  have hv_eq : holAugStalk x v =
      ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) ⟨hxW⟩).f 0 B :=
    holAugStalkFun_spec x v W hxW B s a hs heq ha (by
      filter_upwards [tendsto_pt.eventually (W.isOpen.eventually_mem hxW)] with t ht
      change B.1 t = (1 : ℂ) • t.read a
      rw [hBraw t ht, one_smul]) (by
      filter_upwards [W.isOpen.eventually_mem hxW] with z hz
      exact (hBval z hz).2.1)
  rw [hv_eq, Cx.cycle_iff (rfl : (0 : ℤ) + 1 = 1)]
  have hdB : dbOnQ (frames (1 : HolLine X)) W 0 B = 0 := by
    apply Subtype.ext; funext t
    change dbRaw (frames (1 : HolLine X)) W 0 B t = 0
    by_cases ht : t.pt ∈ W
    · have hmod : Models t.pt B.1 (fun _ => 1) a := by
        filter_upwards [tendsto_pt.eventually (W.isOpen.eventually_mem ht)] with r hr
        change B.1 r = (1 : ℂ) • r.read a
        rw [hBraw r hr, one_smul]
      rw [dbRaw_eq (frames (1 : HolLine X)) W 0 B ht
        ⟨1, LineBundle.regAt_one (HolSheaf X) t.pt, by funext z; simp [vals]⟩ hmod,
        one_smul, ← t.read.map_zero, Spot.reads_eq]
      exact (hBval t.pt ht).2.2
    · exact dbRaw_notMem (frames (1 : HolLine X)) W 0 B ht
  change ((DolbCx (frames (1 : HolLine X))).stalk x).d (rfl : (0 : ℤ) + 1 = 1)
    (((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) ⟨hxW⟩).f 0 B) = 0
  rw [cxGerm_d_eq (frames (1 : HolLine X)) hxW (rfl : (0 : ℤ) + 1 = 1) B]
  change ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) ⟨hxW⟩).f 1
    (dbOnQ (frames (1 : HolLine X)) W 0 B) = 0
  rw [hdB]; exact map_zero _

private def holAugApp (x : X) :
    (((HolSheaf X).toAbSh.single 0).stalk x) ⟶ₖ ((DolbCx (frames (1 : HolLine X))).stalk x) :=
  Cx.single.desc (holAugStalk x) (holAugStalk_cycle x)

private def holAug :
    ((HolSheaf X).toAbSh.single 0).Hom (DolbCx (frames (1 : HolLine X))) where
  app x := holAugApp x
  map i U s hs := by
    classical
    by_cases hi : i = 0
    · subst hi
      change ((DolbCx (frames (1 : HolLine X))).sheets 0).Good
        (fun q z => holAugStalk q (Cx.single.val (s q z)))
      have hsh : (HolSheaf X).sheets = (HolSheaf X).sheets.sheetGerms.sheets :=
        (Sheets.eq_of_regAt fun _ _ => SheetGerms.regAt_sheets _).symm
      have hs0 : (HolSheaf X).sheets.sheetGerms.sheets.Good (U := U)
          (fun q z => Cx.single.val (s q z)) :=
        hsh ▸ (AbSh.single.val 0 (HolSheaf X).toAbSh 0).map hs
      apply ((DolbCx (frames (1 : HolLine X))).sheets 0).locality
      intro x hx
      obtain ⟨t, _, heq_x⟩ := hs0 x hx.down
      obtain ⟨V, hxV, hV⟩ := TopSite.exists_open_forall heq_x
      let V' : Opens X := V ⊓ U
      have hxV' : x ∈ V' := ⟨hxV, hx.down⟩
      let jV : V' ⟶ U := ⟨⟨inf_le_right⟩⟩
      have hgood_V : (HolSheaf X).sheets.sheetGerms.sheets.Good (U := V')
          (fun q z => Cx.single.val (s q ((TopSite X).map jV q z))) :=
        hsh ▸ (AbSh.single.val 0 (HolSheaf X).toAbSh 0).map
          ((((HolSheaf X).toAbSh.single 0).sheets 0).res jV hs)
      refine ⟨V', ⟨hxV'⟩, jV, rfl, ?_⟩
      apply ((DolbCx (frames (1 : HolLine X))).sheets 0).locality
      intro q hq
      obtain ⟨sq, hsq_q, heq_q⟩ := hgood_V q hq.down
      have hsq_q' : (HolSheaf X).RegAt q (fun y => sq y) := by
        change (HolSheaf X).sheets.RegAt q (fun y => sq y)
        rw [hsh]
        exact (SheetGerms.regAt_sheets (g := (HolSheaf X).sheets.sheetGerms)).mpr hsq_q
      obtain ⟨Wq, hxq, Bq, aq, haq, hBqval, hBqraw⟩ :=
        exists_formsOnQ_zero_of_holAt (HolSheaf.regAt_values hsq_q').1
      obtain ⟨Wq₁, hxq₁, hWq₁⟩ := TopSite.exists_open_forall heq_q
      let Wq₂ : Opens X := ⟨{y | (HolSheaf X).sheets.sheetGerms.RegAt y sq},
        isOpen_iff_mem_nhds.mpr fun y hy => (HolSheaf X).sheets.sheetGerms.eventually hy⟩
      have hxq₂ : q ∈ Wq₂ := hsq_q
      let Wq₀ : Opens X := Wq ⊓ V'
      have hq₀ : q ∈ Wq₀ := ⟨hxq, hq.down⟩
      have hWq₀Wq : Wq₀ ≤ Wq := inf_le_left
      have hWq₀V' : Wq₀ ≤ V' := inf_le_right
      let Bq₀ : formsOnQ (frames (1 : HolLine X)) Wq₀ 0 := restrOnQ (frames (1 : HolLine X)) 0 hWq₀Wq Bq
      let Wq' : Opens X := Wq₀ ⊓ Wq₁ ⊓ Wq₂
      have hq' : q ∈ Wq' := ⟨⟨hq₀, hxq₁⟩, hxq₂⟩
      have hWq'Wq₀ : Wq' ≤ Wq₀ := inf_le_left.trans inf_le_left
      have hWq'V' : Wq' ≤ V' := hWq'Wq₀.trans hWq₀V'
      let jWq : Wq' ⟶ V' := ⟨⟨hWq'V'⟩⟩
      let jWq₀ : Wq' ⟶ Wq₀ := ⟨⟨hWq'Wq₀⟩⟩
      let f : (TopSite X).Fam (fun p => ((DolbCx (frames (1 : HolLine X))).stalk p).E 0) Wq' :=
        fun z hz => holAugStalk z (Cx.single.val (s z ((TopSite X).map jV z ((TopSite X).map jWq z hz))))
      let g : (TopSite X).Fam (fun p => ((DolbCx (frames (1 : HolLine X))).stalk p).E 0) Wq' :=
        fun z hz => ((TopSite X).cxGerm (dolbPre (frames (1 : HolLine X))) ((TopSite X).map jWq₀ z hz)).f 0 Bq₀
      have hfg : f = g := by
        funext z hz
        have hzWq₀ : z ∈ Wq₀ := hz.down.1.1
        have hzWq : z ∈ Wq := hzWq₀.1
        have hzWq₁ : z ∈ Wq₁ := hz.down.1.2
        have hzWq₂ : z ∈ Wq₂ := hz.down.2
        have hzV' : (TopSite X).ptOver V' z := (TopSite X).map jWq z hz
        have hsq_z : (HolSheaf X).RegAt z sq := by
          change (HolSheaf X).sheets.RegAt z sq
          rw [hsh]
          exact (SheetGerms.regAt_sheets (g := (HolSheaf X).sheets.sheetGerms)).mpr hzWq₂
        have hsqz : sq z = Cx.single.val (s z ((TopSite X).map jV z hzV')) :=
          hWq₁ z hzWq₁ hzV'
        have hmod_z : Models z (restrOnQ (frames (1 : HolLine X)) 0 hWq'Wq₀ Bq₀).1 (fun _ => 1) aq := by
          have hmod0 : Models z Bq₀.1 (fun _ => 1) aq := by
            filter_upwards [tendsto_pt.eventually (Wq.isOpen.eventually_mem hzWq),
              tendsto_pt.eventually (Wq₀.isOpen.eventually_mem hzWq₀)] with r hrWq hrWq₀
            have hrWq₀' : r.pt ∈ Wq₀ := hrWq₀
            change (if r.pt ∈ Wq₀ then Bq.1 r else 0) = (1 : ℂ) • r.read aq
            rw [ite_eq_left hrWq₀', hBqraw r hrWq, one_smul]
          filter_upwards [hmod0, tendsto_pt.eventually (Wq'.isOpen.eventually_mem hz.down)] with r hru hrWq'
          have hrWq'' : r.pt ∈ Wq' := hrWq'
          change (if r.pt ∈ Wq' then Bq₀.1 r else 0) = (1 : ℂ) • r.read aq
          rw [ite_eq_left hrWq'', hru]
        have hval_z : ∀ᶠ w in 𝓝 z, aq.value w = vals sq w := by
          filter_upwards [Wq.isOpen.eventually_mem hzWq] with w hw
          exact (hBqval w hw).2.1
        have hspec := holAugStalkFun_spec z
          (Cx.single.val (n := 0) (A := (HolSheaf X).toAbSh.stalk z)
            (s z ((TopSite X).map jV z hzV')))
          Wq' hz.down (restrOnQ (frames (1 : HolLine X)) 0 hWq'Wq₀ Bq₀)
          sq aq hsq_z hsqz haq hmod_z hval_z
        change holAugStalkFun z (Cx.single.val (n := 0) (A := (HolSheaf X).toAbSh.stalk z)
          (s z ((TopSite X).map jV z hzV'))) = _
        rw [hspec]
        exact (TopSite X).cxGerm_map (dolbPre (frames (1 : HolLine X))) jWq₀ hz 0 Bq₀
      have hg : ((DolbCx (frames (1 : HolLine X))).sheets 0).Good g :=
        ((TopSite X).cxGerm_good (dolbPre (frames (1 : HolLine X))) 0 Bq₀).res jWq₀
      rw [← hfg] at hg
      exact ⟨Wq', ⟨hq'⟩, jWq, rfl, hg⟩
    · have hzero_app : ∀ y : X, (holAugApp (X := X) y).f i = 0 :=
        fun y => by
          dsimp only [holAugApp, Cx.single.desc]
          exact dite_eq_right hi
      apply ((DolbCx (frames (1 : HolLine X))).sheets i).locality
      intro x hx
      obtain ⟨V, y, j, rfl, _, _, _⟩ :=
        (((HolSheaf X).toAbSh.single 0).sheets i).exists_good_over hx (s x hx)
      let f : (TopSite X).Fam (fun p => ((DolbCx (frames (1 : HolLine X))).stalk p).E i) V :=
        fun q z => (holAugApp q).f i (s q ((TopSite X).map j q z))
      let g : (TopSite X).Fam (fun p => ((DolbCx (frames (1 : HolLine X))).stalk p).E i) V := 0
      have hfg : f = g := funext fun q => funext fun z => by
        change (holAugApp q).f i (s q ((TopSite X).map j q z)) = 0
        rw [hzero_app q, AddMonoidHom.zero_apply]
      have hg : ((DolbCx (frames (1 : HolLine X))).sheets i).Good g :=
        ((DolbCx (frames (1 : HolLine X))).sheets i).good_zero V
      rw [← hfg] at hg
      exact ⟨V, y, j, rfl, hg⟩

private lemma holAug_qiso : (holAug (X := X)).Qiso := by
  classical
  intro x
  let F := frames (1 : HolLine X)
  let f := (holAug (X := X)).app x
  refine cx_qiso_of_resolution f (dolb_isGE F x) ?_ ?_ ?_
  · intro a b hab
    have ha : f.f 0 a = holAugStalk x (Cx.single.val a) := by
      dsimp only [f, holAug, holAugApp]
      rw [Cx.single.desc_f, AddMonoidHom.comp_apply]
    have hb : f.f 0 b = holAugStalk x (Cx.single.val b) := by
      dsimp only [f, holAug, holAugApp]
      rw [Cx.single.desc_f, AddMonoidHom.comp_apply]
    rw [ha, hb] at hab
    have hst : holAugStalk x (Cx.single.val a - Cx.single.val b) = 0 := by
      rw [map_sub, hab, sub_self]
    let v : (HolSheaf X).toAbSh.stalk x := Cx.single.val a - Cx.single.val b
    obtain ⟨s, hsx, heq⟩ := (1 : HolLine X).toMod.exists_regAt v
    obtain ⟨W, hxW, B, α, hα, hBval, hBraw⟩ :=
      exists_formsOnQ_zero_of_holAt (HolSheaf.regAt_values hsx).1
    have hv_eq : holAugStalk x v =
        ((TopSite X).cxGerm (dolbPre F) ⟨hxW⟩).f 0 B :=
      holAugStalkFun_spec x v W hxW B s α hsx heq hα (by
        filter_upwards [tendsto_pt.eventually (W.isOpen.eventually_mem hxW)] with t ht
        change B.1 t = (1 : ℂ) • t.read α
        rw [hBraw t ht, one_smul]) (by
        filter_upwards [W.isOpen.eventually_mem hxW] with z hz
        exact (hBval z hz).2.1)
    rw [hv_eq] at hst
    obtain ⟨W', hxW', _, _, hAB⟩ :=
      (dolb_cxGerm_eq_iff F hxW hxW 0 B 0).mp (hst.trans (map_zero _).symm)
    have hev0 : ∀ᶠ z in 𝓝 x, α.value z = 0 := by
      have hev_ar : ∀ᶠ t in around x, t.read α = t.read (0 : Form X ⊤) := by
        filter_upwards [tendsto_pt.eventually (W.isOpen.eventually_mem hxW),
          tendsto_pt.eventually (W'.isOpen.eventually_mem hxW')] with t htW htW'
        have htW'' : t.pt ∈ W' := htW'
        have h0 : B.1 t = 0 := by
          have h1 := congrArg (fun C : formsOnQ F W' 0 => C.1 t) hAB
          change (if t.pt ∈ W' then B.1 t else 0) = (if t.pt ∈ W' then 0 else 0) at h1
          rwa [ite_eq_left htW'', ite_eq_left htW''] at h1
        rw [hBraw t htW] at h0
        rw [h0, map_zero]
      filter_upwards [around_read.mp hev_ar] with z hz
      exact value_eq_zero_of_zeroAt hα hz
    have hs_ev0 : vals s =ᶠ[𝓝 x] 0 := by
      filter_upwards [W.isOpen.eventually_mem hxW, hev0] with z hz1 hz2
      have h1 : α.value z = vals s z := (hBval z hz1).2.1
      rw [← h1, hz2]
      rfl
    have hs0 : s x = 0 := unique_vals (L := 1) hsx ((1 : HolLine X).regAt_zero x)
      (hs_ev0.trans (Eventually.of_forall fun z => by simp [vals]))
    exact sub_eq_zero.mp (Cx.single.ext (heq.symm.trans hs0))
  · intro c hc
    obtain ⟨U, ⟨hxU⟩, A, rfl⟩ := (TopSite X).cxGerm_surj (dolbPre F) 0 c
    have hd_eq : ((TopSite X).cxGerm (dolbPre F) ⟨hxU⟩).f 1 (dbOnQ F U 0 A) = 0 :=
      (cxGerm_d_eq F hxU (rfl : (0 : ℤ) + 1 = 1) A).symm.trans (hc.d_zero rfl)
    obtain ⟨W₀, hxW₀, j₀, _, hA0⟩ :=
      ((TopSite X).cxGerm_eq (dolbPre F) ⟨hxU⟩ 1 _ 0).mp (hd_eq.trans (map_zero _).symm)
    have hW₀U : W₀ ≤ U := j₀.down.down
    have hdb0 : dbOnQ F W₀ 0 (restrOnQ F 0 hW₀U A) = 0 := by
      have h1 := dbHomD_restrOnQ F hW₀U (rfl : (0 : ℤ) + 1 = 1) A
      change dbOnQ F W₀ 0 (restrOnQ F 0 hW₀U A) = restrOnQ F 1 hW₀U (dbOnQ F U 0 A) at h1
      have hA0' : restrOnQ F 1 hW₀U (dbOnQ F U 0 A) = 0 := hA0.trans (map_zero _)
      rw [h1, hA0']
    have hxW₀' : x ∈ W₀ := hxW₀.down
    obtain ⟨s, hs⟩ := Spot.exists_pt x
    obtain ⟨fn, a, hf_s, ha_mod_s, ha_type⟩ :=
      (restrOnQ F 0 hW₀U A).2.2.2 s (hs.symm ▸ hxW₀')
    have hf : F.frame fn x := hs ▸ hf_s
    have ha_mod : Models x (restrOnQ F 0 hW₀U A).1 fn a := hs ▸ ha_mod_s
    have hf1 : F.frame (fun _ => 1) x :=
      ⟨1, LineBundle.regAt_one (HolSheaf X) x, by funext z; simp [vals]⟩
    obtain ⟨u, du, hu_val, hu_db⟩ := extend_hol (F.ratio hf hf1)
    let a₁ : Form X := u * a
    have ha₁_deg : a₁.HasDeg 0 := by rw [← zero_add 0]; exact du.mul ha_type.deg
    have hmod₁ : Models x (restrOnQ F 0 hW₀U A).1 (fun _ => 1) a₁ := by
      have hsw := ha_mod.switch (g := fun _ => 1) du (by
        filter_upwards [hu_val, F.ne hf] with y hy _
        have hy' : (fn / (fun _ : X => (1 : ℂ))) y = fn y := div_one (fn y)
        rw [hy, hy']; exact one_mul (fn y))
      filter_upwards [hsw, tendsto_pt.eventually (W₀.isOpen.eventually_mem hxW₀')] with t ht htW₀
      have htW₀' : t.pt ∈ W₀ := htW₀
      change (if t.pt ∈ W₀ then A.1 t else 0) = (1 : ℂ) • t.read a₁
      rw [ite_eq_left htW₀', one_smul]
      rw [show (restrOnQ F 0 hW₀U A).1 t = A.1 t from by
        dsimp only [restrOnQ_apply]; exact ite_eq_left htW₀', one_smul] at ht
      exact ht
    have hdb_ev : ∀ᶠ y in 𝓝 x, (dbar a).EqAt (0 : Form X ⊤) y :=
      eventually_eqAt_zero_of_dbar_eq_zero hdb0 hxW₀' hf ha_mod
    have hdb_a₁ : ∀ᶠ y in 𝓝 x, (dbar a₁).EqAt (0 : Form X ⊤) y := by
      filter_upwards [hu_db, hdb_ev] with y hyu hya
      have hyu0 : (dbar u).EqAt (U := ⊤) 0 y := hyu
      have h1 : (dbar a₁).EqAt (u * dbar a) y := dbar_mul_at du hyu0 a
      intro m p t hpt hp
      rw [h1 hpt hp, eval_mul, hya hpt hp, eval_zero, mul_zero]
    obtain ⟨W₁₀, hW₁₀, hxW₁₀⟩ := around_open hdb_a₁
    let W₁ : Opens X := W₀ ⊓ W₁₀
    have hxW₁ : x ∈ W₁ := ⟨hxW₀', hxW₁₀⟩
    have hd_restr : dbar (restr (le_top : W₁ ≤ ⊤) a₁) = 0 := by
      apply Form.ext_of_eqAt; intro y hy
      rw [dbar_restr]; intro m p z hpz hp
      rw [eval_restr ⟨hp, hpz.symm ▸ hy⟩, hW₁₀ hy.2 hpz hp,
        eval_zero (U := (⊤ : Opens X)), eval_zero (U := W₁)]
    have hhol_val : HolOn (restr (le_top : W₁ ≤ ⊤) a₁).value W₁ :=
      (Form.HasDeg.dbar_eq_zero_iff (by simpa using ha₁_deg.restr le_top)).mp hd_restr
    have hhol_a₁ : HolAt a₁.value x := (hhol_val hxW₁).congr (by
      filter_upwards [W₁.isOpen.eventually_mem hxW₁] with y hy
      exact value_restr le_top a₁ hy)
    let sec : (HolSheaf X).Raw := HolSheaf.germ a₁.value
    have hsec_reg : (1 : HolLine X).RegAt x sec := by
      have h1 : (1 : HolLine X).RegAt x (HolSheaf.germ a₁.value * 1) :=
        (LineBundle.regAt_one (HolSheaf X) x).left_mul (HolSheaf.regAt_germ hhol_a₁)
      simpa [sec, mul_one] using h1
    let germ_g : (Cx.single (0 : ℤ) ((HolSheaf X).toAbSh.stalk x)).E 0 := Cx.single.mk 0 (sec x)
    refine ⟨germ_g, ?_⟩
    dsimp only [f, holAug, holAugApp]
    rw [Cx.single.desc_f, AddMonoidHom.comp_apply, Cx.single.val_mk]
    have hcg : ((TopSite X).cxGerm (dolbPre F) ⟨hxU⟩).f 0 A =
        ((TopSite X).cxGerm (dolbPre F) hxW₀).f 0 (restrOnQ F 0 hW₀U A) :=
      ((TopSite X).cxGerm_map (dolbPre F) j₀ hxW₀ 0 A).symm
    rw [hcg]
    refine holAugStalkFun_spec x (sec x) W₀ hxW₀' (restrOnQ F 0 hW₀U A) sec a₁ hsec_reg rfl ha₁_deg hmod₁ ?_
    filter_upwards [hhol_a₁.eventually] with y hyg
    exact (value_holGerm hyg).symm
  · intro i hi c hc
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have : Subsingleton (((DolbCx F).stalk x).E i) := dolb_isGE F x i hlt
      rw [Subsingleton.elim c 0]; exact Cx.bdry_zero
    · obtain ⟨U, ⟨hxU⟩, A, rfl⟩ := (TopSite X).cxGerm_surj (dolbPre F) i c
      have hd_eq : ((TopSite X).cxGerm (dolbPre F) ⟨hxU⟩).f (i + 1) (dbOnQ F U i A) = 0 :=
        (cxGerm_d_eq F hxU (rfl : i + 1 = i + 1) A).symm.trans (hc.d_zero rfl)
      obtain ⟨W₀, hxW₀, j₀, _, hA0⟩ :=
        ((TopSite X).cxGerm_eq (dolbPre F) ⟨hxU⟩ (i + 1) _ 0).mp (hd_eq.trans (map_zero _).symm)
      have hW₀U : W₀ ≤ U := j₀.down.down
      have hdb0 : dbOnQ F W₀ i (restrOnQ F i hW₀U A) = 0 := by
        have h1 := dbHomD_restrOnQ F hW₀U (rfl : i + 1 = i + 1) A
        change dbOnQ F W₀ i (restrOnQ F i hW₀U A) = restrOnQ F (i + 1) hW₀U (dbOnQ F U i A) at h1
        have hA0' : restrOnQ F (i + 1) hW₀U (dbOnQ F U i A) = 0 := hA0.trans (map_zero _)
        rw [h1, hA0']
      have hxW₀' : x ∈ W₀ := hxW₀.down
      obtain ⟨W₂, hxW₂, hW₂W₀, B, hBA⟩ := local_dbar_on_open hgt
        (restrOnQ F i hW₀U A) hdb0 hxW₀'
      rw [Cx.bdry_iff (sub_add_cancel i 1)]
      refine ⟨((TopSite X).cxGerm (dolbPre F) ⟨hxW₂⟩).f (i - 1) B, ?_⟩
      rw [cxGerm_d_eq F hxW₂ (sub_add_cancel i 1) B, hBA]
      have h1 : ((TopSite X).cxGerm (dolbPre F) ⟨hxW₂⟩).f i
          (restrOnQ F i hW₂W₀ (restrOnQ F i hW₀U A)) =
          ((TopSite X).cxGerm (dolbPre F) hxW₀).f i (restrOnQ F i hW₀U A) :=
        (TopSite X).cxGerm_map (dolbPre F) (⟨⟨hW₂W₀⟩⟩ : W₂ ⟶ W₀) ⟨hxW₂⟩ i _
      have h2 : ((TopSite X).cxGerm (dolbPre F) hxW₀).f i (restrOnQ F i hW₀U A) =
          ((TopSite X).cxGerm (dolbPre F) ⟨hxU⟩).f i A :=
        (TopSite X).cxGerm_map (dolbPre F) j₀ hxW₀ i A
      exact h1.trans h2

private theorem holSheaf_acyclic_of_dolbeault [ParacompactSpace X]
    (hac : ∀ ⦃p q : ℤ⦄ ⦃α : Form X⦄, α.HasType p q → dbar α = 0 → 0 < q →
      ∃ β : Form X, β.HasType p (q - 1) ∧ dbar β = α) :
    (HolSheaf X).toAbSh.Acyclic := by
  classical
  have _ : HasBump X := inferInstance
  let F := frames (1 : HolLine X)
  intro q hq
  have hsub_pre : Subsingleton (((dolbPre F).obj (op (⊤ : Opens X))).H q) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Cx.cl_surj a
    obtain ⟨b, hb, rfl⟩ := Cx.cl_surj b
    rw [Cx.cl_eq_cl ha hb]
    have hab_cyc : ((dolbPre F).obj (op (⊤ : Opens X))).Cycle (a - b) := ha.sub hb
    have hdb0 : dbOnQ F ⊤ q (a - b) = 0 :=
      (Cx.cycle_iff (rfl : q + 1 = q + 1) (a - b)).mp hab_cyc
    by_cases hne : Nonempty X
    · have hf1_top : ∀ y : X, F.frame (fun _ => 1) y :=
        fun y => ⟨1, LineBundle.regAt_one (HolSheaf X) y, by funext z; simp [vals]⟩
      have hloc : ∀ x : X, ∃ (V : Opens X) (_ : x ∈ V) (α : Form X),
          α.HasType 0 q ∧ (∀ y ∈ V, (dbar α).EqAt (U := ⊤) (0 : Form X ⊤) y) ∧
          (∀ t : Spot X, t.pt ∈ V → (a - b).1 t = t.read α) := by
        intro x
        obtain ⟨s, hs⟩ := Spot.exists_pt x
        obtain ⟨fn, af, hfn_s, hmod_s, htype_s⟩ := (a - b).2.2.2 s trivial
        have hfn : F.frame fn x := hs ▸ hfn_s
        have hmod : Models x (a - b).1 fn af := hs ▸ hmod_s
        obtain ⟨u, du, hu_val, hu_db⟩ := extend_hol (F.ratio hfn (hf1_top x))
        have hmod1 : Models x (a - b).1 (fun _ => 1) (u * af) := by
          have hsw := hmod.switch (g := fun _ => 1) du (by
            filter_upwards [hu_val, F.ne hfn] with y hy _
            have hy' : (fn / (fun _ : X => (1 : ℂ))) y = fn y := div_one (fn y)
            rw [hy, hy']; exact one_mul (fn y))
          filter_upwards [hsw] with t ht
          simpa [one_smul] using ht
        have hdb_ev : ∀ᶠ y in 𝓝 x, (dbar af).EqAt (U := ⊤) 0 y :=
          eventually_eqAt_zero_of_dbar_eq_zero hdb0 trivial hfn hmod
        have hdb_uaf : ∀ᶠ y in 𝓝 x, (dbar (u * af)).EqAt (U := ⊤) (0 : Form X ⊤) y := by
          filter_upwards [hu_db, hdb_ev] with y hyu hya
          have hyu0 : (dbar u).EqAt (U := ⊤) (0 : Form X ⊤) y := hyu
          have h1 : (dbar (u * af)).EqAt (U := ⊤) (u * dbar af) y := dbar_mul_at du hyu0 af
          intro m p t hpt hp
          rw [h1 hpt hp, eval_mul, hya hpt hp, eval_zero, mul_zero]
        obtain ⟨W₁, hW₁, hxW₁⟩ := around_open (eventually_around hmod1)
        obtain ⟨W₂, hW₂, hxW₂⟩ := TopSite.exists_open_forall hdb_uaf.eventually_nhds
        refine ⟨W₁ ⊓ W₂, ⟨hxW₁, hW₂⟩, u * af,
          by rw [← zero_add q]; exact ⟨by simpa using du.mul htype_s.deg, du.type_zero.hdeg.mul htype_s.hdeg⟩,
          fun y hy => (hxW₂ y hy.2).self_of_nhds, fun t ht => by simpa [one_smul] using around_self (hW₁ ht.1)⟩
      choose V hVmem αx hαx_type hαx_db hαx_mod using hloc
      let A : formsOnQ F ⊤ q := a - b
      let rawEval (n : ℕ) (p : Cn n → X) (t : Cn n) : Ext (Cn n) :=
        let hdim := CManifold.exists_dim (p t)
        let e := hdim.choose_spec.choose
        let hx := hdim.choose_spec.choose_spec
        Ext.pull (fderiv ℝ (e ∘ p) t) (A.1 ⟨hdim.choose, e, e (p t), e.map_source hx⟩)
      have hraw_eval_of_mem : ∀ {n : ℕ} {p : Cn n → X} {t : Cn n} (hp : SmoothAt p t)
          {x : X} (hVx : p t ∈ V x), rawEval n p t = (αx x).eval p t := by
        intro n p t hp x hVx
        let hdim := CManifold.exists_dim (p t)
        let e := hdim.choose_spec.choose
        let hx := hdim.choose_spec.choose_spec
        let s : Spot X := ⟨hdim.choose, e, e (p t), e.map_source hx⟩
        have hsV : s.pt ∈ V x := by simpa [s, Spot.pt, e.left_inv hx] using hVx
        have h1 : A.1 s = s.read (αx x) := hαx_mod x s hsV
        have hsm : SmoothAt (e ∘ p) t := (e.smoothAt hx).comp hp
        have h2 : Ext.pull (fderiv ℝ (e ∘ p) t) ((αx x).eval e.symm (e (p t))) =
            (αx x).eval (e.symm ∘ (e ∘ p)) t :=
          (Form.eval_comp (α := αx x) (q := (e.symm : Cn _ → X)) (f := (e : X → Cn _) ∘ p)
            (Tests.top (e.symm.smoothAt (e.map_source hx))) hsm).symm
        have h3 : (αx x).eval (e.symm ∘ (e ∘ p)) t = (αx x).eval p t :=
          Form.eval_congr (αx x) (by
            filter_upwards [hp.continuousAt (e.open_source.mem_nhds hx)] with z hz
            exact e.left_inv hz)
        change Ext.pull (fderiv ℝ (e ∘ p) t) (A.1 s) = _
        rw [h1, Spot.read]
        exact h2.trans h3
      have hraw_eval : ∀ {n : ℕ} {p : Cn n → X} {t : Cn n} (hp : SmoothAt p t),
          rawEval n p t = (αx (p t)).eval p t := fun hp => hraw_eval_of_mem hp (hVmem _)
      have hdata : EvalData (⊤ : Opens X) rawEval := by
        refine ⟨?_, ?_, ?_⟩
        · intro n p t hp
          have hev : rawEval n p =ᶠ[𝓝 t] (αx (p t)).eval p := by
            filter_upwards [hp.eventually,
              hp.smoothAt.continuousAt.eventually ((V (p t)).isOpen.mem_nhds (hVmem (p t)))] with z hz hzV
            exact hraw_eval_of_mem hz.smoothAt hzV
          exact (Form.contDiffAt_eval (αx (p t)) hp).congr_of_eventuallyEq hev
        · intro n p p' t hp he
          rw [hraw_eval hp.smoothAt, hraw_eval (hp.congr he).smoothAt, ← he.self_of_nhds]
          exact Form.eval_congr (αx (p t)) he
        · intro m n p g s hp hg
          rw [hraw_eval (hp.comp hg).smoothAt, hraw_eval hp.smoothAt]
          exact Form.eval_comp (α := αx (p (g s))) hp hg
      let α : Form X := Form.ofEval rawEval hdata
      have hα_eval : ∀ {n : ℕ} {p : Cn n → X} {t : Cn n} (hp : Tests ⊤ p t),
          α.eval p t = (αx (p t)).eval p t := fun {n p t} hp =>
        (Form.eval_ofEval rawEval hdata hp).trans (hraw_eval hp.smoothAt)
      have hα_eqAt_of_mem : ∀ {x y : X}, y ∈ V x → α.EqAt (αx x) y := by
        intro x y hy n p t hpt hp
        change (Form.ofEval rawEval hdata).eval p t = (αx x).eval p t
        rw [Form.eval_ofEval rawEval hdata ⟨hp, trivial⟩]
        exact hraw_eval_of_mem hp (hpt.symm ▸ hy)
      have hα_type : α.HasType 0 q := by
        apply hasType_of_chart
        intro n e z hz
        have hz' : z ∈ e.target := hz.1
        let y := e.symm z
        have hcont_w : ∀ β : Form X, Continuous (fun w : e.target => β.eval (e.symm : Cn n → X) w.1) :=
          fun β => continuous_iff_continuousAt.mpr fun w =>
            ((Form.differentiableAt_eval (α := β) (Tests.top (e.symm.smoothAt w.2))).continuousAt).comp
              continuous_subtype_val.continuousAt
        have hcl : IsClosed {w : e.target | Ext.biproj 0 q (α.eval e.symm w.1) =
            Ext.biproj 0 q ((αx y).eval e.symm w.1)} :=
          isClosed_eq
            ((Ext.biproj 0 q).continuous_of_finiteDimensional.comp (hcont_w α))
            ((Ext.biproj 0 q).continuous_of_finiteDimensional.comp (hcont_w (αx y)))
        have heq_z : Ext.biproj 0 q (α.eval e.symm z) = Ext.biproj 0 q ((αx y).eval e.symm z) := by
          refine hcl.mem_of_tendsto (x := ⟨z, hz'⟩) tendsto_id ?_
          have hcont_symm : ContinuousAt (fun w : e.target => e.symm w.1) ⟨z, hz'⟩ :=
            (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz')).comp
              continuous_subtype_val.continuousAt
          filter_upwards [hcont_symm.eventually ((V y).isOpen.mem_nhds (hVmem y))] with w hw
          have h1 : Ext.biproj 0 q (α.eval e.symm w.1) = (Form.biproj 0 q α).eval (e.symm : Cn n → X) w.1 :=
            (eval_biproj (X := X) (U := ⊤) (P := (e.symm : Cn n → X)) 0 q α (e.symm_regAt w.2)).symm
          have h2 : (Form.biproj 0 q α).eval (e.symm : Cn n → X) w.1 =
              (Form.biproj 0 q (αx y)).eval (e.symm : Cn n → X) w.1 :=
            ((hα_eqAt_of_mem hw).biproj 0 q).eval
          have h3 : (Form.biproj 0 q (αx y)).eval (e.symm : Cn n → X) w.1 =
              Ext.biproj 0 q ((αx y).eval e.symm w.1) :=
            eval_biproj (X := X) (U := ⊤) (P := (e.symm : Cn n → X)) 0 q (αx y) (e.symm_regAt w.2)
          exact h1.trans (h2.trans h3)
        have hself_y : (Form.biproj 0 q (αx y)).eval (e.symm : Cn n → X) z = (αx y).eval (e.symm : Cn n → X) z := by
          have hb : Form.biproj 0 q (αx y) = αx y := by
            have h1 := (hαx_type y).biproj_eq 0 q
            rw [h1, ite_eq_left ⟨rfl, rfl⟩]
          exact congrArg (fun F => F.eval (e.symm : Cn n → X) z) hb
        have hself : Ext.biproj 0 q (α.eval e.symm z) = α.eval e.symm z := by
          rw [heq_z, ← eval_biproj (X := X) (U := ⊤) (P := (e.symm : Cn n → X)) 0 q (αx y) (e.symm_regAt hz'),
            hself_y]
          exact (hα_eval (Tests.top (e.symm_regAt hz').smoothAt)).symm
        rw [← hself]
        exact Ext.hasType_biproj 0 q (α.eval e.symm z)
      have hdα : dbar α = 0 := by
        apply Form.ext_of_eqAt; intro y _
        have hdb_eq : (dbar α).EqAt (dbar (αx y)) y :=
          eqAt_dbar (by
            filter_upwards [(V y).isOpen.mem_nhds (hVmem y)] with z hz
            exact hα_eqAt_of_mem hz) trivial trivial
        have hdb0 : (dbar (αx y)).EqAt (U := ⊤) 0 y := hαx_db y y (hVmem y)
        intro m p t hpt hp
        rw [hdb_eq hpt hp, hdb0 hpt hp, eval_zero]
      obtain ⟨β, hβ_type, hβ_dbar⟩ := hac hα_type hdα hq
      obtain ⟨B, hBraw⟩ := mk_formsOnQ_of_frame (F := F) (W := ⊤) (f := fun _ => 1) (a := β)
        (fun y _ => hf1_top y) hβ_type
      refine ⟨B, ?_⟩
      have hcast : ∀ {j k : ℤ} (hjk : j + 1 = k) (C : formsOnQ F ⊤ j) (D : formsOnQ F ⊤ k),
          (∀ t : Spot X, (dbOnQ F ⊤ j C).1 t = D.1 t) → dbHomD F ⊤ hjk C = D := by
        rintro j _ rfl C D h
        change dbOnQ F ⊤ j C = D
        exact Subtype.ext (funext h)
      apply hcast (sub_add_cancel q 1) B A
      intro t
      change dbRaw F ⊤ (q - 1) B t = A.1 t
      have hmodB : Models t.pt B.1 (fun _ => 1) β := by
        filter_upwards [tendsto_pt.eventually (isOpen_univ.mem_nhds trivial)] with r _
        change B.1 r = (1 : ℂ) • r.read β
        rw [hBraw r trivial, one_smul]
      rw [dbRaw_eq F ⊤ (q - 1) B trivial (hf1_top t.pt) hmodB, one_smul, hβ_dbar]
      have hread_α : t.read α = A.1 t := by
        have h1 : t.read α = α.eval t.e.symm t.y := rfl
        have h2 : t.read (αx t.pt) = (αx t.pt).eval t.e.symm t.y := rfl
        rw [h1, hα_eval (Tests.top (t.e.symm.smoothAt t.hy)),
          show t.e.symm t.y = t.pt from rfl, ← h2]
        exact (hαx_mod t.pt t (hVmem t.pt)).symm
      exact hread_α
    · rw [not_nonempty_iff] at hne
      have hz : dbHomD F ⊤ (sub_add_cancel q 1)
          (⟨0, fun s => isEmptyElim s.pt, fun _ _ _ _ => ⟨0, Models.zero⟩,
            fun s => isEmptyElim s.pt⟩ : formsOnQ F ⊤ (q - 1)) = a - b := by
        apply Subtype.ext; funext s; exact isEmptyElim s.pt
      exact ⟨_, hz⟩
  have hbij_sec : Bijective ((dolbToSec F ⊤).H q) := dolbToSec_qiso F ⊤ q
  have hsub_yon : Subsingleton (((DolbCx F).sectionCx ((TopSite X).yon ⊤)).H q) :=
    (AddEquiv.ofBijective ((dolbToSec F ⊤).H q) hbij_sec).toEquiv.symm.subsingleton
  let e_top : (Sh.const (TopSite X) Unit).Hom ((TopSite X).yon ⊤) :=
    { app := fun _ _ => ⟨trivial⟩
      map := Sheets.map_from_const fun _ => fun U => (TopSite X).chart_good (⟨⟨le_top⟩⟩ : U ⟶ ⊤) }
  let e_inv : ((TopSite X).yon ⊤).Hom (Sh.const (TopSite X) Unit) :=
    { app := fun _ _ => ()
      map := fun _ _ _ => Sheets.global_const (TopSite X) () _ }
  let res_top : (DolbCx F).sectionCx ((TopSite X).yon ⊤) ⟶ₖ
      (DolbCx F).sectionCx (Sh.const (TopSite X) Unit) :=
    (CxSh.Arrow.id (DolbCx F)).onSection (Sh.Piece.ofHom e_top)
  let res_inv : (DolbCx F).sectionCx (Sh.const (TopSite X) Unit) ⟶ₖ
      (DolbCx F).sectionCx ((TopSite X).yon ⊤) :=
    (CxSh.Arrow.id (DolbCx F)).onSection (Sh.Piece.ofHom e_inv)
  have hcomp_inv : res_top.comp res_inv = Cx.Hom.id _ := by
    ext r s; apply CxSh.section_ext; intro x hx; rfl
  have hcomp_top : res_inv.comp res_top = Cx.Hom.id _ := by
    ext r s; apply CxSh.section_ext; intro x hx
    have hsub_y : ∀ u v : ((TopSite X).yon ⊤).carrier x, u = v := fun ⟨_⟩ ⟨_⟩ => rfl
    exact congrArg (fun u => ((DolbCx F).sectionEval ((TopSite X).yon ⊤) x u).f r s) (hsub_y _ hx)
  have hbij_top : Bijective (res_top.H q) := by
    constructor
    · intro a b hab
      have h1 := congrArg (res_inv.H q) hab
      have hl : (res_inv.H q).comp (res_top.H q) = AddMonoidHom.id _ := by
        rw [← Cx.Hom.comp_H, hcomp_top, Cx.Hom.id_H]
      have ha : ((res_inv.H q).comp (res_top.H q)) a = a := congrFun (congrArg DFunLike.coe hl) a
      have hb : ((res_inv.H q).comp (res_top.H q)) b = b := congrFun (congrArg DFunLike.coe hl) b
      rw [← ha, ← hb]; exact h1
    · intro b
      refine ⟨res_inv.H q b, ?_⟩
      have hr : (res_top.H q).comp (res_inv.H q) = AddMonoidHom.id _ := by
        rw [← Cx.Hom.comp_H, hcomp_inv, Cx.Hom.id_H]
      exact congrFun (congrArg DFunLike.coe hr) b
  have hsub_const : Subsingleton (((DolbCx F).sectionCx (Sh.const (TopSite X) Unit)).H q) :=
    ⟨fun a b => by
      obtain ⟨a', rfl⟩ := hbij_top.2 a
      obtain ⟨b', rfl⟩ := hbij_top.2 b
      exact congrArg (res_top.H q) (hsub_yon.elim a' b')⟩
  have hbij_into : Bijective ((DolbCx F).intoRsections.H q) :=
    (dolb_soft F).qiso_intoRsections (dolb_boundedBelow F) q
  have hsub_R : Subsingleton (((DolbCx F).Rsections).H q) :=
    ⟨fun a b => by
      obtain ⟨a', rfl⟩ := hbij_into.2 a
      obtain ⟨b', rfl⟩ := hbij_into.2 b
      exact congrArg ((DolbCx F).intoRsections.H q) (hsub_const.elim a' b')⟩
  have hbij_rg : Bijective ((holAug (X := X)).rg.H q) := (holAug_qiso (X := X)).rg q
  have hsub_sing : Subsingleton ((((HolSheaf X).toAbSh.single 0).Rsections).H q) :=
    ⟨fun a b => hbij_rg.1 (hsub_R.elim ((holAug (X := X)).rg.H q a) ((holAug (X := X)).rg.H q b))⟩
  let e_shift : ((((HolSheaf X).toAbSh.single 0).Rsections).H q) ≃+ ((HolSheaf X).toAbSh.H q) :=
    (HolSheaf X).toAbSh.shiftEquiv (add_zero q)
  exact ⟨fun a b => e_shift.symm.injective (hsub_sing.elim (e_shift.symm a) (e_shift.symm b))⟩

private theorem rungeVanishing_holds : RungeVanishing where
  acyclic e he r := by
    rename_i X _ _ _ _
    have : CManifold X :=
      ⟨fun x => ⟨_, (e.hasDim_iff (he.symm.subset (mem_univ x))).mp (hasDim_cdim _)⟩⟩
    have := (e.toOpenPartialHomeomorph.isOpenEmbedding he).isEmbedding.metrizableSpace
    let _ := metrizableSpaceMetric X
    exact holSheaf_acyclic_of_dolbeault (dolbeaultAcyclic_of_runge e he r)
  acyclicOn e r := by
    rename_i X _ _ ι _
    let U : Opens X := ⟨e.source, e.open_source⟩
    let f : C(U, X) := ⟨_, continuous_subtype_val⟩
    let m := HolSheaf.map f fun _ => regAt_subtype_val
    let a : (HolSheaf X).toAbSh.Arrow (HolSheaf U).toAbSh :=
      ⟨TopSite.map f, fun x => (m x).toAddMonoidHom, m.good⟩
    have hbij_pull : ∀ {A B : Type} [TopologicalSpace A] [Plots A] [TopologicalSpace B] [Plots B]
        (c : Chart A B) {x : A} (hx : x ∈ c.source),
        Function.Bijective (HolOs.pull (c : A → B) (c.regAt hx)) := by
      intro A B _ _ _ _ c x hx
      constructor
      · intro u v h
        apply HolOs.ext_rep
        rw [← c.map_nhds_eq hx]
        exact (HolOs.rep_pull c (c.regAt hx) u).symm.trans (h.symm ▸ HolOs.rep_pull c (c.regAt hx) v)
      · intro u
        have h : HolAt u.rep (c.symm (c x)) := by rw [c.left_inv hx]; exact u.holAt_rep
        refine ⟨holGerm _ (u.rep ∘ c.symm), ?_⟩
        rw [HolOs.pull_holGerm _ _ (h.comp (c.symm_regAt (c.map_source hx)))]
        exact (holGerm_congr ((c.eventually_left_inv hx).mono fun _ hy => congrArg u.rep hy)).trans u.holGerm_rep
    refine (a.acyclicOn_iff_open U.isOpen.isOpenEmbedding_subtypeVal Subtype.range_val fun x => ?_).mpr ?_
    · change U at x
      let ce : Chart U X := Chart.subtype (U : Set X) ⟨_, x.2⟩
      exact hbij_pull ce (mem_interior_iff_mem_nhds.mpr (U.isOpen.mem_nhds x.2))
    · cases isEmpty_or_nonempty U with
      | inl hempty =>
        let : CManifold U := ⟨isEmptyElim⟩
        have := e.toOpenPartialHomeomorph.isOpenEmbedding_restrict.isEmbedding.metrizableSpace
        let _ := metrizableSpaceMetric U
        exact holSheaf_acyclic_of_dolbeault fun _ _ _ _ _ _ =>
          ⟨0, hasType_zero _ _, ext_of_eqAt isEmptyElim⟩
      | inr h =>
        let c : Chart U (ι → ℂ) :=
          (Chart.subtype (U : Set X) (Set.nonempty_coe_sort.mp h)).trans e
        have hcs : c.source = univ := by
          ext x
          dsimp only [c]
          rw [RegChart.trans_source, Chart.subtype_source]
          simp only [mem_univ, iff_true, mem_inter_iff, mem_preimage]
          exact ⟨mem_interior_iff_mem_nhds.mpr (U.isOpen.mem_nhds x.2), x.2⟩
        have ht : c.target = e.target := by
          ext y
          dsimp only [c]
          rw [RegChart.trans_target, Chart.subtype_target]
          simp only [mem_inter_iff, mem_preimage]
          exact ⟨fun h => h.1, fun hy => ⟨hy, by
            rw [U.isOpen.interior_eq]
            change e.symm y ∈ e.source
            exact e.map_target hy⟩⟩
        have : CManifold U :=
          ⟨fun x => ⟨_, (c.hasDim_iff (by rw [hcs]; exact mem_univ x)).mp (hasDim_cdim _)⟩⟩
        have := (c.toOpenPartialHomeomorph.isOpenEmbedding hcs).isEmbedding.metrizableSpace
        let _ := metrizableSpaceMetric U
        exact holSheaf_acyclic_of_dolbeault
          (dolbeaultAcyclic_of_runge c hcs (by rw [ht]; exact r))

end HolDolbAug

/-! ### Part 4b: Descent from `ℂ` to arbitrary `K` via GAGA -/

section GAGAKodaira

open AlgebraicGeometry CategoryTheory Limits Analytic PeriodRelations.Kodaira PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry.Numerical

/-- The polynomial ring over a countable semiring is countable. -/
private lemma countable_polynomial {k : Type} [Semiring k] [Countable k] :
    Countable (Polynomial k) :=
  Function.Injective.countable
    (f := fun p : Polynomial k => (⟨p.natDegree, fun i : Fin (p.natDegree + 1) => p.coeff i⟩ :
      Σ d : ℕ, Fin (d + 1) → k))
    (fun p q h => by
      rcases Sigma.mk.inj_iff.mp h with ⟨hd, hc⟩
      refine Polynomial.ext fun n => ?_
      by_cases hn : n < p.natDegree + 1
      · have hfn : ∀ (d : ℕ) (e : d = q.natDegree) (fp : Fin (d + 1) → k)
            (fq : Fin (q.natDegree + 1) → k), HEq fp fq →
            ∀ (i : ℕ) (hi : i < d + 1), fp ⟨i, hi⟩ = fq ⟨i, e ▸ hi⟩ := by
          rintro _ rfl fp fq h' i hi; cases h'; rfl
        exact hfn p.natDegree hd _ _ hc n hn
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)])

/-- For a countable field `k` embedded in `ℂ`, there exists `z : ℂ` transcendental over `k`. -/
private lemma exists_transcendental_over_countable (k : Type) [Field k] [Countable k]
    (φ : k →+* ℂ) :
    ∃ z : ℂ, ∀ p : Polynomial k, p ≠ 0 → p.eval₂ φ z ≠ 0 := by
  classical
  let F := φ.fieldRange
  have : Countable F := Function.Surjective.countable
    (f := fun x : k => (⟨φ x, ⟨x, rfl⟩⟩ : F))
    (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  have : Countable (Polynomial F) := countable_polynomial
  let bad : Set ℂ := ⋃ p : Polynomial F, ⋃ (_ : p ≠ 0), {z : ℂ | p.eval₂ F.subtype z = 0}
  have hbad : bad.Countable := by
    refine Set.countable_iUnion fun p => Set.countable_iUnion fun hp => ?_
    have hfin : ({z : ℂ | p.eval₂ F.subtype z = 0}).Finite := by
      have hsub : {z : ℂ | p.eval₂ F.subtype z = 0} ⊆ (p.map F.subtype).roots.toFinset := by
        intro z hz
        change p.eval₂ F.subtype z = 0 at hz
        rw [Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots (Polynomial.map_ne_zero hp), Polynomial.IsRoot.def,
          Polynomial.eval_map]
        exact hz
      exact (p.map F.subtype).roots.toFinset.finite_toSet.subset hsub
    exact hfin.countable
  have hunc : ¬ (Set.univ : Set ℂ).Countable := by
    intro hC
    have hC' : Countable ℂ := Set.countable_univ_iff.mp hC
    have hR : Countable ℝ := @Function.Surjective.countable ℂ ℝ hC' Complex.re Complex.re_surjective
    have hle : Cardinal.mk ℝ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hR
    exact not_le_of_gt Cardinal.aleph0_lt_continuum (Cardinal.mk_real ▸ hle)
  have hne : (Set.univ \ bad).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact hunc (hbad.mono h)
  obtain ⟨z, -, hz⟩ := hne
  refine ⟨z, fun p hp hev => hz ?_⟩
  let φF : k →+* F :=
    { toFun := fun x => ⟨φ x, ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ x y)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y => Subtype.ext (map_add φ x y) }
  let q : Polynomial F := p.map φF
  have hq : q ≠ 0 := Polynomial.map_ne_zero hp
  refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, ?_⟩⟩
  have hcomp : F.subtype.comp φF = φ := by ext x; rfl
  have hev' : (p.map φF).eval₂ F.subtype z = p.eval₂ φ z := by
    rw [Polynomial.eval₂_map, hcomp]
  change (p.map φF).eval₂ F.subtype z = 0
  rw [hev']
  exact hev

/-- Every finitely generated subfield of a characteristic-zero field `K` is countable and embeds
into `ℂ`. -/
private lemma exists_ringHom_intermediateField {K : Type} [Field K] [CharZero K] (c : Finset K) :
    Countable (IntermediateField.adjoin ℚ (c : Set K)) ∧
      Nonempty (IntermediateField.adjoin ℚ (c : Set K) →+* ℂ) := by
  classical
  induction c using Finset.induction with
  | empty =>
    have hbot : IntermediateField.adjoin ℚ ((∅ : Finset K) : Set K) = ⊥ := by
      simp
    have hcnt : Countable (IntermediateField.adjoin ℚ ((∅ : Finset K) : Set K)) := by
      refine hbot ▸ ?_
      let eQ : ℚ ≃+* (⊥ : IntermediateField ℚ K) := (IntermediateField.botEquiv ℚ K).symm
      have : Countable (⊥ : IntermediateField ℚ K) := eQ.surjective.countable
      exact this
    refine ⟨hcnt, hbot ▸ ?_⟩
    exact ⟨(algebraMap ℚ ℂ).comp (IntermediateField.botEquiv ℚ K).toRingHom⟩
  | @insert x s hx ih =>
    obtain ⟨hcount, ⟨φ⟩⟩ := ih
    let k := IntermediateField.adjoin ℚ (s : Set K)
    have : Countable k := hcount
    let L := IntermediateField.adjoin ℚ ((insert x s : Finset K) : Set K)
    let kx := IntermediateField.adjoin k ({x} : Set K)
    have hL_le_kx : ∀ y : L, y.1 ∈ kx := by
      have hsub : L ≤
          { carrier := kx
            mul_mem' := kx.mul_mem
            one_mem' := kx.one_mem
            add_mem' := kx.add_mem
            zero_mem' := kx.zero_mem
            algebraMap_mem' := fun q => IntermediateField.algebraMap_mem kx q
            inv_mem' := kx.inv_mem' } := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Finset.mem_coe, Finset.mem_insert] at hy
        rcases hy with hy | hys
        · rw [hy]
          exact IntermediateField.subset_adjoin k _ (Set.mem_singleton x)
        · exact IntermediateField.algebraMap_mem kx ⟨y, IntermediateField.subset_adjoin ℚ _ hys⟩
      exact fun y => hsub y.2
    have hkx_le_L : ∀ y : kx, y.1 ∈ L := by
      have hle : k ≤ L := IntermediateField.adjoin.mono ℚ _ _ (by
        intro y hy
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy)))
      have hmem : ∀ z : K, z ∈ IntermediateField.adjoin k ({x} : Set K) → z ∈ L := by
        intro z hz
        induction hz using IntermediateField.adjoin_induction with
        | mem w hw =>
          rw [Set.mem_singleton_iff.mp hw]
          exact IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr (Finset.mem_insert_self x s))
        | algebraMap r => exact hle r.2
        | add _ _ _ _ ha hb => exact L.add_mem ha hb
        | mul _ _ _ _ ha hb => exact L.mul_mem ha hb
        | inv _ _ ha => exact L.inv_mem ha
      exact fun y => hmem y.1 y.2
    let eqv : L ≃+* kx :=
      { toFun := fun y => ⟨y.1, hL_le_kx y⟩
        invFun := fun y => ⟨y.1, hkx_le_L y⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    suffices hres : Countable kx ∧ Nonempty (kx →+* ℂ) by
      have : Countable kx := hres.1
      refine ⟨Countable.of_equiv kx eqv.symm.toEquiv, ?_⟩
      obtain ⟨ψ⟩ := hres.2
      exact ⟨ψ.comp eqv.toRingHom⟩
    by_cases hx_alg : IsAlgebraic k x
    · let pb := IntermediateField.adjoin.powerBasis hx_alg.isIntegral
      have : FiniteDimensional k kx := pb.finite
      have : Countable kx := Countable.of_equiv (Fin pb.dim → k) pb.basis.equivFun.symm
      have : Algebra.IsAlgebraic k kx :=
        IntermediateField.isAlgebraic_adjoin_simple hx_alg.isIntegral
      let : Algebra k ℂ := φ.toAlgebra
      have : Module.IsTorsionFree k ℂ := inferInstance
      exact ⟨inferInstance, ⟨(IsAlgClosed.lift (R := k) (S := kx) (M := ℂ)).toRingHom⟩⟩
    · let R := Algebra.adjoin k ({x} : Set K)
      let ev : Polynomial k →ₐ[k] R :=
        Polynomial.aeval ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
      have hinj : Function.Injective ev := by
        intro p q hpq
        by_contra hne
        have hsub : ev (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        have hne0 : p - q ≠ 0 := sub_ne_zero.mpr hne
        apply hx_alg
        refine ⟨p - q, hne0, ?_⟩
        have hval := congrArg Subtype.val hsub
        simpa [ev, Polynomial.aeval_subalgebra_coe] using hval
      have hsurj : Function.Surjective ev := by
        intro r
        have hr : r.1 ∈ (Polynomial.aeval (R := k) x).range := by
          rw [← Algebra.adjoin_singleton_eq_range_aeval]
          exact r.2
        obtain ⟨p, hp⟩ := hr
        exact ⟨p, Subtype.ext (show (ev p).1 = r.1 by simpa [ev] using hp)⟩
      let eR : Polynomial k ≃ₐ[k] R := AlgEquiv.ofBijective ev ⟨hinj, hsurj⟩
      obtain ⟨z, hz⟩ := exists_transcendental_over_countable k φ
      let : Algebra k ℂ := φ.toAlgebra
      let ψR_alg : R →ₐ[k] ℂ := (Polynomial.aeval (R := k) z).comp eR.symm.toAlgHom
      let ψR : R →+* ℂ := ψR_alg.toRingHom
      have hψR_inj : Function.Injective ψR := by
        intro a b hab
        apply eR.symm.injective
        by_contra hne
        have hsub : Polynomial.aeval (R := k) z (eR.symm a - eR.symm b) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr hab
        have hne0 : eR.symm a - eR.symm b ≠ 0 := sub_ne_zero.mpr hne
        exact hz _ hne0 hsub
      let inclR : R →+* kx :=
        (Subalgebra.inclusion (Algebra.adjoin_le fun y hy => by
          rw [Set.mem_singleton_iff.mp hy]
          exact IntermediateField.mem_adjoin_simple_self k x)).toRingHom
      have hfrac : ∀ y : kx, ∃ a b : R, b ≠ 0 ∧ (y : K) = a.1 / b.1 := by
        let S : IntermediateField k K :=
          { carrier := {y : K | ∃ a b : R, b ≠ 0 ∧ y = a.1 / b.1}
            mul_mem' := by
              rintro y₁ y₂ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
              refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
              push_cast; ring
            one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
            add_mem' := by
              rintro y₁ y₂ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
              refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
              push_cast
              have hb₁' : (b₁ : K) ≠ 0 := Subtype.ext_iff.not.mp hb₁
              have hb₂' : (b₂ : K) ≠ 0 := Subtype.ext_iff.not.mp hb₂
              field_simp
            zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
            algebraMap_mem' := fun c =>
              ⟨algebraMap k R c, 1, one_ne_zero, by simp⟩
            inv_mem' := by
              rintro y ⟨a, b, hb, rfl⟩
              by_cases ha : a = 0
              · subst ha
                exact ⟨0, 1, one_ne_zero, by simp⟩
              · exact ⟨b, a, ha, by rw [inv_div]⟩ }
        have hS_le : S ≤ kx := by
          rintro y ⟨a, b, -, rfl⟩
          rw [div_eq_mul_inv]
          exact kx.mul_mem (inclR a).2 (kx.inv_mem (inclR b).2)
        have hkx_le : kx ≤ S := by
          rw [IntermediateField.adjoin_le_iff]
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact ⟨⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩, 1, one_ne_zero, by simp⟩
        intro y
        exact hkx_le y.2
      let : Algebra R kx := inclR.toAlgebra
      have : IsLocalization (nonZeroDivisors R) kx :=
        { map_units := by
            rintro ⟨r, hr⟩
            have hr0 : (r : K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hr (Subtype.ext h0)
            refine ⟨⟨⟨r.1, (inclR r).2⟩, ⟨(r.1)⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ hr0),
              Subtype.ext (inv_mul_cancel₀ hr0)⟩, rfl⟩
            exact kx.inv_mem (inclR r).2
          surj := fun y => by
            obtain ⟨a, b, hb, hy⟩ := hfrac y
            refine ⟨(a, ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩), Subtype.ext ?_⟩
            change (y : K) * (b : K) = (a : K)
            rw [hy, div_mul_cancel₀ _ (Subtype.ext_iff.not.mp hb)]
          exists_of_eq := fun {a b} h =>
            ⟨1, by
              change (1 : R) * a = (1 : R) * b
              rw [one_mul, one_mul]
              have hinj : ∀ x y : R, inclR x = inclR y → x = y :=
                fun _ _ hxy => Subtype.ext (congrArg (Subtype.val : kx → K) hxy)
              exact hinj a b h⟩ }
      have hne_nzd : ∀ r : nonZeroDivisors R, (r : R) ≠ 0 := fun ⟨r, hr⟩ h0 => by
        have hr' : ∀ x : R, x * r = 0 → x = 0 := (mem_nonZeroDivisors_iff.mp hr).2
        dsimp at h0
        exact one_ne_zero (hr' 1 (by rw [h0, mul_zero]))
      have hψR_nzd : ∀ r : nonZeroDivisors R, IsUnit (ψR r) := fun r =>
        isUnit_iff_ne_zero.mpr fun h0 =>
          hne_nzd r (hψR_inj (h0.trans (map_zero ψR).symm))
      let ψ : kx →+* ℂ := IsLocalization.lift (M := nonZeroDivisors R) (g := ψR) hψR_nzd
      have : Countable (Polynomial k) := countable_polynomial
      have : Countable R := Countable.of_equiv (Polynomial k) eR.toEquiv
      have : Countable (R × nonZeroDivisors R) := inferInstance
      have : Countable kx := by
        let f : R × nonZeroDivisors R → kx := fun p => inclR p.1 * (inclR p.2.1)⁻¹
        have hsurj : Function.Surjective f := fun y => by
          obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) y
          have hbk : (b : K) ≠ 0 := fun h0 => hne_nzd b (Subtype.ext h0)
          refine ⟨(a, b), ?_⟩
          apply Subtype.ext
          change (a : K) * ((b : K))⁻¹ = (y : K)
          have h' : (y : K) * (b : K) = (a : K) := congrArg Subtype.val h
          rw [← h', mul_assoc, mul_inv_cancel₀ hbk, mul_one]
        exact hsurj.countable
      exact ⟨inferInstance, ⟨ψ⟩⟩

/-- Every finitely generated `ℚ`-subalgebra of a characteristic-zero field `K` factors through
a finitely generated intermediate field `k₀ ⊆ K` with an embedding `k₀ →+* ℂ`. -/
private lemma exists_flat_embedding_fg {K : Type} [Field K] [CharZero K] (c : Finset K) :
    ∃ (k₀ : IntermediateField ℚ K)
      (incl : Algebra.adjoin ℚ (c : Set K) →+* k₀)
      (val : k₀ →+* K) (φ : k₀ →+* ℂ),
      val.Flat ∧ φ.Flat ∧ val.comp incl = (Algebra.adjoin ℚ (c : Set K)).val.toRingHom := by
  let k₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ (c : Set K)
  let A : Subalgebra ℚ K := Algebra.adjoin ℚ (c : Set K)
  have hle : A ≤ k₀.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin ℚ (c : Set K)
  let incl : A →+* k₀ := (Subalgebra.inclusion hle).toRingHom
  let val : k₀ →+* K := k₀.val.toRingHom
  have hcomp : val.comp incl = A.val.toRingHom := by ext x; rfl
  obtain ⟨-, ⟨φ⟩⟩ := exists_ringHom_intermediateField c
  have hval_flat : val.Flat := RingHom.Flat.of_isField (Field.toIsField k₀) val
  have hφ_flat : φ.Flat := RingHom.Flat.of_isField (Field.toIsField k₀) φ
  exact ⟨k₀, incl, val, φ, hval_flat, hφ_flat, hcomp⟩

/-- For a nonvanishing holomorphic function `f` on an open `U`, `lns f = Real.log (‖f‖^2)`
defines a `(0, 0)`-form with `ddbar = 0`. -/
private lemma exists_ddbar_lns_eq_zero {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {U : Opens Y} {f : Y → ℂ} (hf : HolOn f U) (hn : ∀ y ∈ U, f y ≠ 0) :
    ∃ u : Form Y U, u.HasDeg 0 ∧ ddbar u = 0 ∧ ∀ y ∈ U, u.value y = (Real.log (‖f y‖ ^ 2) : ℂ) := by
  have hpos : ∀ y ∈ U, 0 < ‖f y‖ ^ 2 := fun y hy => pow_pos (norm_pos_iff.mpr (hn y hy)) 2
  have hsm : SmoothOn (fun y : Y => (Real.log (‖f y‖ ^ 2) : ℂ)) U := fun y hy => by
    have hsq : SmoothAt (fun z : Y => ‖f z‖ ^ 2) y :=
      (smoothAt_iff.mpr (Filter.Eventually.of_forall fun z =>
        contDiffAt_id.norm_sq (𝕜 := ℝ))).comp (hf hy).smoothAt
    have hlog : SmoothAt (Real.log ∘ fun z : Y => ‖f z‖ ^ 2) y :=
      (smoothAt_iff.mpr (by
        filter_upwards [eventually_ne_nhds (hpos y hy).ne'] with z hz
        exact Real.contDiffAt_log.mpr hz)).comp hsq
    exact RegAt.ofReal hlog
  let u : Form Y U := ofFun (fun y : Y => (Real.log (‖f y‖ ^ 2) : ℂ)) hsm
  have hu : u.HasDeg 0 := hasDeg_ofFun hsm
  refine ⟨u, hu, ?_, fun _ hy => value_ofFun hy⟩
  let g : Form Y U := ofFun f hf.smoothOn
  have dg : g.HasDeg 0 := hasDeg_ofFun hf.smoothOn
  have hg : IsUnit g := isUnit_ofFun hf.smoothOn hn
  have hbar : dbar g = 0 :=
    (Form.HasDeg.dbar_eq_zero_iff dg).mpr fun y hy =>
      (hf hy).congr (by
        filter_upwards [U.isOpen.eventually_mem hy] with z hz
        exact (value_ofFun hz).symm)
  have heq : expForm u = bar g * g := by
    refine (deg_expForm u).ext (dg.bar.mul dg) fun y hy => ?_
    dsimp only [g, u]
    rw [value_expForm u hy, value_ofFun hy, value_mul, value_bar, value_ofFun hy,
      ← Complex.ofReal_exp, Real.exp_log (hpos y hy), mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hdel : del g = g * del u := by
    apply (hg.map bar).mul_left_cancel
    have H := del_expForm hu
    rw [heq, del_mul, dg.bar.sign_eq, zpow_zero, one_smul, del_bar, hbar, map_zero, zero_mul,
      zero_add, mul_assoc] at H
    exact H
  have H : g * ddbar u = 0 := by
    have H0 := del_dbar g
    rw [hbar, map_zero, hdel, dbar_mul, dg.sign_eq, zpow_zero, one_smul, hbar, zero_mul,
      zero_add] at H0
    have H1 : g * dbar (del u) = 0 := neg_eq_zero.mp H0.symm
    have H2 := del_dbar u
    change g * ((Complex.I / (2 * Real.pi : ℂ)) • del (dbar u)) = 0
    rw [H2, smul_neg, mul_neg, mul_smul_comm, H1, smul_zero, neg_zero]
  obtain ⟨u_g, hu_g⟩ := hg
  calc ddbar u = ((u_g⁻¹ : (Form Y U)ˣ) : Form Y U) * ((u_g : Form Y U) * ddbar u) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ((u_g⁻¹ : (Form Y U)ˣ) : Form Y U) * (g * ddbar u) := by rw [hu_g]
    _ = 0 := by rw [H, mul_zero]

/-- A principal holomorphic line bundle carries the flat zero metric. -/
private lemma frames_principal_hasMetric_zero {Y : Type} [TopologicalSpace Y] [Plots Y]
    [CManifold Y] (u : (HolSheaf Y).Rawˣ) :
    (frames (LineBundle.principal (HolSheaf Y) u)).HasMetric 0 := by
  let φ : Y → ℝ := fun y => Real.log (‖vals u.val y‖ ^ 2)
  refine ⟨φ, fun x f hf => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hf
  let L := frames (LineBundle.principal (HolSheaf Y) u)
  let U : Opens Y := L.dom (vals a)
  have hu_reg : ∀ y : Y, (LineBundle.principal (HolSheaf Y) u).RegAt y u.val := fun y =>
    LineBundle.Atlas.regAt_line (LineBundle.principalAtlas u) rfl
  have hrat : HolOn (fun y : Y => vals a.val y / vals u.val y) U := fun y hy => by
    obtain ⟨b, hb, hba⟩ := hy
    exact L.ratio ⟨b, hb, hba⟩ ⟨u, hu_reg y, rfl⟩
  obtain ⟨v, hv_deg, hv_dd, hv_val⟩ := exists_ddbar_lns_eq_zero hrat fun y hy =>
    div_ne_zero (L.ne_zero hy) (vals_ne u y)
  have hsm : SmoothOn (fun y : Y => ((φ y - Real.log (‖vals a.val y‖ ^ 2) : ℝ) : ℂ)) U := fun y hy =>
    (v.smoothOn_value hy).neg.congr (by
      filter_upwards [U.isOpen.eventually_mem hy] with z hz
      rw [hv_val z hz, norm_div, div_pow,
        Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr (L.ne_zero hz)))
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr (vals_ne u z))),
        ← Complex.ofReal_neg, neg_sub])
  let w : Form Y U := -v
  have hw_deg : w.HasDeg 0 := hv_deg.neg
  have hw_dd : ddbar w = restr le_top 0 := by
    have hneg : ddbar (-v) = -ddbar v := by
      change (Complex.I / (2 * Real.pi : ℂ)) • del (dbar (-v)) =
        -((Complex.I / (2 * Real.pi : ℂ)) • del (dbar v))
      rw [map_neg, map_neg, smul_neg]
    rw [hneg, hv_dd, neg_zero, map_zero]
  have hw_val : ∀ y ∈ U, w.value y = ((φ y - Real.log (‖vals a.val y‖ ^ 2) : ℝ) : ℂ) := fun y hy => by
    rw [value_neg, hv_val y hy, norm_div, div_pow,
      Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr (L.ne_zero hy)))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (vals_ne u y))),
      ← Complex.ofReal_neg, neg_sub]
  exact ⟨U, w, ⟨a, ha, rfl⟩, hw_deg, hw_val, hw_dd⟩

/-- A metric on `frames L₁` and `frames L₂` induces a metric on `frames (L₁ * L₂)`. -/
private lemma frames_mul_hasMetric {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {L₁ L₂ : HolLine Y} {η ζ : Form Y}
    (h₁ : (frames L₁).HasMetric η) (h₂ : (frames L₂).HasMetric ζ) :
    (frames (L₁ * L₂)).HasMetric (η + ζ) := by
  obtain ⟨φ₁, hφ₁⟩ := h₁
  obtain ⟨φ₂, hφ₂⟩ := h₂
  refine ⟨fun y => φ₁ y + φ₂ y, fun x f hf => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hf
  obtain ⟨a₁, ha₁⟩ := L₁.exists_frame x
  obtain ⟨a₂, ha₂⟩ := L₂.exists_frame x
  have ha₁₂ : (L₁ * L₂).RegAt x ↑(a₁ * a₂) := ha₁.mul ha₂
  let L₁₂ := frames (L₁ * L₂)
  let q : Y → ℂ := fun y => vals u.val y / (vals a₁.val y * vals a₂.val y)
  obtain ⟨U₁, v₁, hx₁, dv₁, ev₁, cv₁⟩ := hφ₁ x (vals a₁.val) ⟨a₁, ha₁, rfl⟩
  obtain ⟨U₂, v₂, hx₂, dv₂, ev₂, cv₂⟩ := hφ₂ x (vals a₂.val) ⟨a₂, ha₂, rfl⟩
  let W : Opens Y :=
    U₁ ⊓ U₂ ⊓ L₁₂.dom (vals u.val) ⊓ L₁₂.dom (vals ↑(a₁ * a₂)) ⊓
      (frames L₁).dom (vals a₁.val) ⊓ (frames L₂).dom (vals a₂.val)
  have hxW : x ∈ W :=
    ⟨⟨⟨⟨⟨hx₁, hx₂⟩, ⟨u, hu, rfl⟩⟩, ⟨a₁ * a₂, ha₁₂, rfl⟩⟩, ⟨a₁, ha₁, rfl⟩⟩, ⟨a₂, ha₂, rfl⟩⟩
  have hq_hol : HolOn q W := fun y hy => by
    obtain ⟨u', hu', h₁'⟩ := (hy.1.1.1.2 : L₁₂.frame (vals u.val) y)
    obtain ⟨b', hb', h₂'⟩ := (hy.1.1.2 : L₁₂.frame (vals ↑(a₁ * a₂)) y)
    have h12 : L₁₂.frame (vals b') y := ⟨b', hb', rfl⟩
    have hb'_val : ∀ z, vals a₁.val z * vals a₂.val z = vals b' z := fun z => by
      have h := congrFun h₂' z
      rw [h]
      simp [vals, map_mul]
    have hu'_val : vals u'.val = vals u.val := h₁'
    exact (L₁₂.ratio ⟨u', hu', rfl⟩ h12).congr (Filter.Eventually.of_forall fun z => by
      change vals u'.val z / vals b' z = vals u.val z / (vals a₁.val z * vals a₂.val z)
      rw [hu'_val, hb'_val z])
  have hne_a₁ : ∀ y ∈ W, vals a₁.val y ≠ 0 := fun y hy => by
    obtain ⟨b, _, hba⟩ := (hy.1.2 : ∃ b : (HolSheaf Y).Rawˣ, L₁.RegAt y ↑b ∧ vals ↑b = vals a₁.val)
    exact hba ▸ vals_ne b y
  have hne_a₂ : ∀ y ∈ W, vals a₂.val y ≠ 0 := fun y hy => by
    obtain ⟨b, _, hba⟩ := (hy.2 : ∃ b : (HolSheaf Y).Rawˣ, L₂.RegAt y ↑b ∧ vals ↑b = vals a₂.val)
    exact hba ▸ vals_ne b y
  have hq_ne : ∀ y ∈ W, q y ≠ 0 := fun y hy =>
    div_ne_zero (L₁₂.ne_zero hy.1.1.1.2) (mul_ne_zero (hne_a₁ y hy) (hne_a₂ y hy))
  obtain ⟨vq, dvq_deg, dvq_dd, dvq_val⟩ := exists_ddbar_lns_eq_zero hq_hol hq_ne
  let hW₁ : W ≤ U₁ := fun _ h => h.1.1.1.1.1
  let hW₂ : W ≤ U₂ := fun _ h => h.1.1.1.1.2
  let v : Form Y W := restr hW₁ v₁ + restr hW₂ v₂ + (-vq)
  have hv_deg : v.HasDeg 0 := ((dv₁.restr hW₁).add (dv₂.restr hW₂)).add dvq_deg.neg
  have hv_dd : ddbar v = restr (by simp) (η + ζ) := by
    dsimp only [v]
    have hneg : ddbar (-vq) = -ddbar vq := by
      change (Complex.I / (2 * Real.pi : ℂ)) • del (dbar (-vq)) =
        -((Complex.I / (2 * Real.pi : ℂ)) • del (dbar vq))
      rw [map_neg, map_neg, smul_neg]
    rw [ddbar_add, ddbar_add, ddbar_restr, ddbar_restr, hneg, cv₁, cv₂, restr_restr, restr_restr,
      dvq_dd, neg_zero, add_zero, map_add]
  have hv_val : ∀ y ∈ W, v.value y = ((φ₁ y + φ₂ y - Real.log (‖vals u.val y‖ ^ 2) : ℝ) : ℂ) := by
    intro y hy
    have ha₁_ne := hne_a₁ y hy
    have ha₂_ne := hne_a₂ y hy
    have hyU₁ : y ∈ U₁ := hW₁ hy
    have hyU₂ : y ∈ U₂ := hW₂ hy
    dsimp only [v]
    rw [value_add, value_add, value_neg, value_restr hW₁ v₁ hy, value_restr hW₂ v₂ hy,
      ev₁ y hyU₁, ev₂ y hyU₂, dvq_val y hy]
    dsimp only [q]
    rw [norm_div, div_pow, norm_mul, mul_pow,
      Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr (L₁₂.ne_zero hy.1.1.1.2)))
        (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha₁_ne))
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha₂_ne))),
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha₁_ne))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha₂_ne))]
    push_cast
    ring
  exact ⟨W, v, hxW, hv_deg, hv_val, hv_dd⟩

/-- Transfer a `Setting` across an isomorphism of holomorphic line bundles. -/
private lemma setting_of_isomorphic {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {L₁ L₂ : HolLine Y} (h : L₁.Isomorphic L₂) (t : Setting (frames L₁)) :
    Nonempty (Setting (frames L₂)) := by
  obtain ⟨u, hu⟩ := h
  have hprinc : (frames (LineBundle.principal (HolSheaf Y) u)).HasMetric 0 :=
    frames_principal_hasMetric_zero u
  have hm₁ : (frames L₁).HasMetric t.ω.form := ⟨t.φ, t.metric⟩
  have hmul : (frames (LineBundle.principal (HolSheaf Y) u * L₁)).HasMetric t.ω.form := by
    simpa [add_zero] using frames_mul_hasMetric hprinc hm₁
  rw [hu] at hmul
  exact ⟨⟨t.ω, hmul.choose, hmul.choose_spec⟩⟩

/-- Spread a smooth projective `(X, π, B)` over a characteristic-zero field `K` to a smooth
projective model `(X₀, f₀, g₀)` over a finitely generated `ℚ`-subalgebra of `K`. -/
private lemma exists_fg_smooth_projective_model
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (hp : Pure π 2) {B : X.Line} (hB : B.IsVeryAmple π) :
    ∃ (c : Finset K) (X₀ : Scheme.{0}) (f₀ : X₀ ⟶ Sp (Algebra.adjoin ℚ (c : Set K)))
      (σ : Type) (_ : Finite σ) (g₀ : X₀ ⟶ PSpace σ) (g : X ⟶ PSpace σ)
      (p : X ⟶ X₀),
      Smooth f₀ ∧ IsFP f₀ ∧ (∀ x, f₀.rdim x = 2) ∧ IsClosedImmersion (prod.lift f₀ g₀) ∧
      IsPullback p π f₀ (Sp.map (Algebra.adjoin ℚ (c : Set K)).val.toRingHom) ∧
      p ≫ g₀ = g ∧ (g.lineMap (PSpace.O1 σ)).Isomorphic B := by
  have := IsProjective.isProper π
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace X := by
    have := LocallyOfFiniteType.isLocallyNoetherian π
    infer_instance
  obtain ⟨σ, hσ, g, hg_closed, hBe⟩ := hB.exists_closed (f := π)
  have : IsSeparated π := inferInstance
  have : LocallyOfFinitePresentation π := inferInstance
  let T := (Spread.RingTower.fg ℚ K).spec
  let π' : X ⟶ T.obj ⊤ := π
  have : IsSeparated π' := ‹IsSeparated π›
  have : LocallyOfFinitePresentation π' := ‹LocallyOfFinitePresentation π›
  have : IsSFT π' := ⟨⟩
  have : IsFP π' := ⟨⟩
  have hdesc : T.DescendsWith ⊤ π' := T.descendsWith_fp π'
  obtain ⟨i₀, hi₀, hX₀⟩ := hdesc.family.exists_stage
  obtain ⟨Xt, ut, hcart, hfp, -, htop, hutop⟩ := hX₀ hi₀
  have : Xt.Good := hcart.good hfp
  cases htop
  have hutop_eq : ut ⊤ = π := eq_of_heq hutop
  have hsm_ev : ∀ᶠ j in Spread.stages (Spread.Tower.After hi₀), Smooth (ut j) := by
    have : Spread.Spreads @Smooth := Spread.Tower.instSpreadsSmooth
    apply Spread.Spreads.eventually hcart (fun j => (hfp j).toLocallyOfFinitePresentation)
    rw [hutop_eq]
    exact ‹Smooth π›
  have hrdim_ev : ∀ᶠ j in Spread.stages (Spread.Tower.After hi₀), ∀ x, (ut j).rdim x = 2 := by
    apply Spread.Tower.Cartesian.spread_rdim hcart
      (fun j => (hfp j).toLocallyOfFinitePresentation) (· = 2)
    · rw [hutop_eq]; exact ‹Smooth π›
    · rw [hutop_eq]; exact hp
  have : Spread.Spreads @IsClosedImmersion := Spread.Tower.instSpreadsIsClosedImmersion
  have : IsFP (terminal.from (PSpace σ)) := Spread.isFP_PSpace σ
  have hcl_ev : ∀ᶠ j in Spread.stages (Spread.Tower.After hi₀),
      ∃ g₀ : Xt.obj j ⟶ PSpace σ,
        Xt.map le_top ≫ g₀ = g ∧ IsClosedImmersion (prod.lift (ut j) g₀) := by
    apply hcart.descends_prod_lift (fun j => (hfp j).toLocallyOfFinitePresentation) g
      (@IsClosedImmersion)
    rw [hutop_eq]
    exact hg_closed
  obtain ⟨k, hk, ⟨hsm_k, hrdim_k⟩, g₀, hpg₀, hcl₀⟩ := ((hsm_ev.and hrdim_ev).and hcl_ev).exists_stage
  have hmk : ∀ (kv : WithTop (Finset K)) (hkv : kv ≠ ⊤) (hle : i₀ ≤ kv),
      (∃ c : Finset K, kv = ↑c) →
      ∀ (hsm : Smooth (ut ⟨kv, hle⟩)) (hrdim : ∀ x, (ut ⟨kv, hle⟩).rdim x = 2)
        (g₀ : Xt.obj ⟨kv, hle⟩ ⟶ PSpace σ),
        Xt.map le_top ≫ g₀ = g → IsClosedImmersion (prod.lift (ut ⟨kv, hle⟩) g₀) →
        ∃ (c : Finset K) (X₀ : Scheme.{0}) (f₀ : X₀ ⟶ Sp (Algebra.adjoin ℚ (c : Set K)))
          (σ : Type) (_ : Finite σ) (g₀ : X₀ ⟶ PSpace σ) (g : Xt.obj ⊤ ⟶ PSpace σ)
          (p : Xt.obj ⊤ ⟶ X₀),
          Smooth f₀ ∧ IsFP f₀ ∧ (∀ x, f₀.rdim x = 2) ∧ IsClosedImmersion (prod.lift f₀ g₀) ∧
          IsPullback p π f₀ (Sp.map (Algebra.adjoin ℚ (c : Set K)).val.toRingHom) ∧
          p ≫ g₀ = g ∧ (g.lineMap (PSpace.O1 σ)).Isomorphic B := by
    rintro kv hkv hle ⟨c, rfl⟩ hsm hrdim g₀ hpg₀ hcl₀
    exact ⟨c, Xt.obj ⟨↑c, hle⟩, ut ⟨↑c, hle⟩, σ, hσ, g₀, g, Xt.map le_top, hsm,
      hfp ⟨↑c, hle⟩, hrdim, hcl₀,
      by rw [← hutop_eq]; exact hcart (show (⟨↑c, hle⟩ : Spread.Tower.After hi₀) ≤ ⊤ from le_top),
      hpg₀, hBe⟩
  obtain ⟨c₀, hc₀⟩ := WithTop.ne_top_iff_exists.mp (fun h => hk (Spread.Tower.After.ext h))
  exact hmk k.val (fun h => hk (Spread.Tower.After.ext h)) k.le
    ⟨c₀, hc₀.symm⟩ hsm_k hrdim_k g₀ hpg₀ hcl₀

/-- Forward flat base change for `Subsingleton` on `H¹` from a field `A` to a ring `B`. -/
private lemma subsingleton_of_flat_baseChange_field
    {A B : Type} [Field A] [CommRing B] {σ : A →+* B} (hσ : σ.Flat)
    {X Y : Scheme.{0}} {p : Y ⟶ X} {f : X ⟶ Sp A} {g : Y ⟶ Sp B}
    [CompactSpace X] [QuasiSeparatedSpace X]
    (h : IsPullback p g f (Sp.map σ)) (L : X.Line)
    (hsub : Subsingleton (L.toMod.H 1)) :
    Subsingleton ((p.lineMap L).toMod.H 1) := by
  let L' : Y.Line := (p.map𝒪.lineMap) L
  let sM0 : (AbSh.single 0 L.toMod.ab).Scalar A :=
    @AbSh.instScalarSingleOfScalar (TopSite X) A _ 0 L.toMod.ab (L.toMod.scalar f.spSections)
  let sM1 : ((AbSh.single 0 L.toMod.ab).god).Scalar A :=
    @CxSh.scalarGod (TopSite X) A _ (AbSh.single 0 L.toMod.ab) sM0
  let sM : ((AbSh.single 0 L.toMod.ab).cochains (Sh.const (TopSite X) Unit)).Scalar A :=
    @CxSh.instScalarSectionCx (TopSite X) A _ _ sM1 (Sh.const (TopSite X) Unit)
  let sN0 : (AbSh.single 0 L'.toMod.ab).Scalar B :=
    @AbSh.instScalarSingleOfScalar (TopSite Y) B _ 0 L'.toMod.ab
      (L'.toMod.scalar g.spSections)
  let sN1 : ((AbSh.single 0 L'.toMod.ab).god).Scalar B :=
    @CxSh.scalarGod (TopSite Y) B _ (AbSh.single 0 L'.toMod.ab) sN0
  let sN : ((AbSh.single 0 L'.toMod.ab).cochains (Sh.const (TopSite Y) Unit)).Scalar B :=
    @CxSh.instScalarSectionCx (TopSite Y) B _ _ sN1 (Sh.const (TopSite Y) Unit)
  have hflat : QC.FlatComparison σ p.map𝒪 f.spSections g.spSections ModSh.QC :=
    QC.flatBC h hσ
  let hbc := hflat.module (p.map𝒪.mapLine L) L.fp.qc (p.map𝒪.isBC_mapLine L) 1
  let f1 : L.toMod.H 1 →ₗ[A] L.toMod.H 1 :=
    { toFun := fun _ => 0, map_add' := fun _ _ => (add_zero 0).symm,
      map_smul' := fun _ _ => (smul_zero _).symm }
  let g1 : L'.toMod.H 1 →ₗ[B] L'.toMod.H 1 :=
    { toFun := fun _ => 0, map_add' := fun _ _ => (add_zero 0).symm,
      map_smul' := fun _ _ => (smul_zero _).symm }
  have hsurj : Function.Surjective g1 :=
    IsBC.map_surjective f1 g1 (i₁ := ⇑(((p.map𝒪.mapLine L).H 1))) hbc
      (fun _ => (IsBC.map_zero hbc).symm)
      (fun y => ⟨0, @Subsingleton.elim _ hsub (f1 0) y⟩)
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx⟩ := hsurj a
  obtain ⟨y, hy⟩ := hsurj b
  have ha : a = 0 := hx.symm
  have hb : b = 0 := hy.symm
  rw [ha, hb]

/-- Backward base change for `Subsingleton` on `H¹` along a field extension `σ : A →+* B`. -/
private lemma subsingleton_of_field_ext
    {A B : Type} [Field A] [Field B] (σ : A →+* B)
    {X Y : Scheme.{0}} {p : Y ⟶ X} {f : X ⟶ Sp A} {g : Y ⟶ Sp B}
    [CompactSpace X] [QuasiSeparatedSpace X]
    (h : IsPullback p g f (Sp.map σ)) (L : X.Line)
    (hsub : Subsingleton ((p.lineMap L).toMod.H 1)) :
    Subsingleton (L.toMod.H 1) := by
  have hσ : σ.Flat := RingHom.Flat.of_isField (Field.toIsField A) σ
  let L' : Y.Line := (p.map𝒪.lineMap) L
  let sM0 : (AbSh.single 0 L.toMod.ab).Scalar A :=
    @AbSh.instScalarSingleOfScalar (TopSite X) A _ 0 L.toMod.ab (L.toMod.scalar f.spSections)
  let sM1 : ((AbSh.single 0 L.toMod.ab).god).Scalar A :=
    @CxSh.scalarGod (TopSite X) A _ (AbSh.single 0 L.toMod.ab) sM0
  let sM : ((AbSh.single 0 L.toMod.ab).cochains (Sh.const (TopSite X) Unit)).Scalar A :=
    @CxSh.instScalarSectionCx (TopSite X) A _ _ sM1 (Sh.const (TopSite X) Unit)
  let sN0 : (AbSh.single 0 L'.toMod.ab).Scalar B :=
    @AbSh.instScalarSingleOfScalar (TopSite Y) B _ 0 L'.toMod.ab
      (L'.toMod.scalar g.spSections)
  let sN1 : ((AbSh.single 0 L'.toMod.ab).god).Scalar B :=
    @CxSh.scalarGod (TopSite Y) B _ (AbSh.single 0 L'.toMod.ab) sN0
  let sN : ((AbSh.single 0 L'.toMod.ab).cochains (Sh.const (TopSite Y) Unit)).Scalar B :=
    @CxSh.instScalarSectionCx (TopSite Y) B _ _ sN1 (Sh.const (TopSite Y) Unit)
  have hflat : QC.FlatComparison σ p.map𝒪 f.spSections g.spSections ModSh.QC :=
    QC.flatBC h hσ
  let hbc := hflat.module (p.map𝒪.mapLine L) L.fp.qc (p.map𝒪.isBC_mapLine L) 1
  let : Algebra A B := σ.toAlgebra
  obtain ⟨e, he⟩ := hbc.exists_equiv (show algebraMap A B = σ from rfl)
  have hker : (Algebra.linearMap A B).ker = ⊥ := LinearMap.ker_eq_bot.mpr σ.injective
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap A B) hker
  have hr1 : r (1 : B) = 1 := by
    have h := congrArg (fun f : A →ₗ[A] A => f 1) hr
    simpa using h
  refine ⟨fun a b => ?_⟩
  have hab : (1 : B) ⊗ₜ[A] a = (1 : B) ⊗ₜ[A] b := e.injective (by
    rw [he a, he b]
    exact @Subsingleton.elim _ hsub _ _)
  calc a = TensorProduct.lid A (L.toMod.H 1)
        (r.rTensor (L.toMod.H 1) ((1 : B) ⊗ₜ[A] a : TensorProduct A B (L.toMod.H 1))) := by
        rw [LinearMap.rTensor_tmul, hr1]; simp
    _ = TensorProduct.lid A (L.toMod.H 1)
        (r.rTensor (L.toMod.H 1) ((1 : B) ⊗ₜ[A] b : TensorProduct A B (L.toMod.H 1))) := by
        rw [hab]
    _ = b := by
        rw [LinearMap.rTensor_tmul, hr1]; simp

/-- Analytic Kodaira vanishing for `H¹(X, B⁻¹)` of a very ample line bundle `B`
on a smooth projective integral surface over an algebraically closed field of characteristic zero. -/
theorem subsingleton_H_one_inv_of_isVeryAmple
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (hp : Pure π 2)
    {B : X.Line} (hB : B.IsVeryAmple π) :
    Subsingleton ((1 / B).toMod.H 1) := by
  have _ := dim
  have := IsProjective.isProper π
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace X := by
    have := LocallyOfFiniteType.isLocallyNoetherian π
    infer_instance
  obtain ⟨c, X₀, f₀, σ, hσ, g₀, g, p₀, hsm₀, hfp₀, hrdim₀, hcl₀, hpb₀, hpg₀, hBe⟩ :=
    exists_fg_smooth_projective_model π hp hB
  let A := Algebra.adjoin ℚ (c : Set K)
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f₀
  have : QuasiSeparatedSpace X₀ := quasiSeparatedSpace_of_quasiSeparated f₀
  obtain ⟨k₀, incl, val, ψ, hflat_val, hflat_ψ, hcomp⟩ := exists_flat_embedding_fg c
  let p_k : (pullback f₀ (Sp.map incl) : Scheme.{0}) ⟶ X₀ := pullback.fst f₀ (Sp.map incl)
  let f_k : (pullback f₀ (Sp.map incl) : Scheme.{0}) ⟶ Sp k₀ := pullback.snd f₀ (Sp.map incl)
  have hpb_k : IsPullback p_k f_k f₀ (Sp.map incl) := IsPullback.of_hasPullback f₀ (Sp.map incl)
  have : CompactSpace (pullback f₀ (Sp.map incl) : Scheme.{0}) :=
    QuasiCompact.compactSpace_of_compactSpace f_k
  have : QuasiSeparatedSpace (pullback f₀ (Sp.map incl) : Scheme.{0}) :=
    quasiSeparatedSpace_of_quasiSeparated f_k
  let p_ψ : (pullback f_k (Sp.map ψ) : Scheme.{0}) ⟶ (pullback f₀ (Sp.map incl) : Scheme.{0}) :=
    pullback.fst f_k (Sp.map ψ)
  let π_C : (pullback f_k (Sp.map ψ) : Scheme.{0}) ⟶ Sp ℂ := pullback.snd f_k (Sp.map ψ)
  have hpb_ψ : IsPullback p_ψ π_C f_k (Sp.map ψ) := IsPullback.of_hasPullback f_k (Sp.map ψ)
  let p_C := p_ψ ≫ p_k
  have hpb_C : IsPullback p_C π_C f₀ (Sp.map (ψ.comp incl)) := by
    have hsp : Sp.map ψ ≫ Sp.map incl = Sp.map (ψ.comp incl) := by
      rw [← Sp.map_comp]
    rw [← hsp]
    exact (hpb_ψ.flip.paste_vert hpb_k.flip).flip
  have : Smooth π_C := MorphismProperty.of_isPullback hpb_C hsm₀
  have hcl_C : IsClosedImmersion (prod.lift π_C (p_C ≫ g₀)) :=
    MorphismProperty.of_isPullback (isPullback_prodLift_of_isPullback hpb_C g₀) hcl₀
  have : IsProjective π_C := ⟨⟨σ, hσ, p_C ≫ g₀, hcl_C⟩⟩
  have := IsProjective.isProper π_C
  have : IsSeparated π_C := inferInstance
  have : IsSFT π_C := ⟨⟩
  let X_C : SchFT ℂ := ⟨pullback f_k (Sp.map ψ), π_C⟩
  have : CompactSpace (pullback f_k (Sp.map ψ) : Scheme.{0}) :=
    QuasiCompact.compactSpace_of_compactSpace π_C
  have : T2Space (π_C.An cxPt) := inferInstance
  have : CompactSpace (π_C.An cxPt) := inferInstance
  have hcm : ∀ y : π_C.An cxPt, cdim y = 2 := fun y => by
    rw [π_C.cdim_an y, Scheme.Hom.rdim_baseChange hpb_C y.1.support]
    exact hrdim₀ (p_C y.1.support)
  let B₀ : X₀.Line := g₀.lineMap (PSpace.O1 σ)
  have hB_C_eq : p_C.lineMap B₀ = (p_C ≫ g₀).lineMap (PSpace.O1 σ) :=
    congrArg (fun m : LineBundle (PSpace σ).𝒪 →* LineBundle X_C.X.𝒪 => m (PSpace.O1 σ))
      (Scheme.Hom.comp_lineMap p_C g₀).symm
  obtain ⟨ω_FS, hω_FS⟩ := FS.reference (ι := σ)
  obtain ⟨_, hm⟩ := FS_properties X_C cxPt (p_C ≫ g₀) hω_FS
  let t_C : Setting (frames (X_C.holLine cxPt (p_C.lineMap B₀))) := by
    rw [hB_C_eq]
    exact ⟨kform X_C cxPt (p_C ≫ g₀) ω_FS, hm.choose, hm.choose_spec⟩
  have hpψ_B : p_ψ.lineMap (p_k.lineMap B₀) = p_C.lineMap B₀ :=
    congrArg (fun m : LineBundle X₀.𝒪 →* LineBundle X_C.X.𝒪 => m B₀)
      (Scheme.Hom.comp_lineMap p_ψ p_k).symm
  have hinv_C : (1 : HolLine (π_C.An cxPt)) / (π_C.anHolMap cxPt).lineMap (p_C.lineMap B₀) =
      (π_C.anHolMap cxPt).lineMap (p_ψ.lineMap (p_k.lineMap (1 / B₀))) := by
    simp only [one_div, map_inv, hpψ_B]
  have hsub_an : Subsingleton (((π_C.anHolMap cxPt).lineMap (p_ψ.lineMap (p_k.lineMap (1 / B₀)))).toMod.H 1) := by
    rw [← hinv_C]
    exact subsingleton_H_one_inv_of_setting hcm t_C
  have : Analytic.RungeVanishing := rungeVanishing_holds
  have : QC.GAGA := QC.GAGA.assemblyStep
  have hsub_C : Subsingleton ((p_ψ.lineMap (p_k.lineMap (1 / B₀))).toMod.H 1) := by
    let Lk := p_ψ.lineMap (p_k.lineMap (1 / B₀))
    let Lk_an := (π_C.anHolMap cxPt).lineMap Lk
    let sM0 : (AbSh.single 0 Lk.toMod.ab).Scalar ℂ :=
      @AbSh.instScalarSingleOfScalar (TopSite X_C.X) ℂ Complex.commRing.toRing 0 Lk.toMod.ab
        (Lk.toMod.scalar π_C.spSections)
    let sM : ((AbSh.single 0 Lk.toMod.ab).cochains (Sh.const (TopSite X_C.X) Unit)).Scalar ℂ :=
      @CxSh.instScalarSectionCx (TopSite X_C.X) ℂ Complex.commRing.toRing _
        (@CxSh.scalarGod (TopSite X_C.X) ℂ Complex.commRing.toRing (AbSh.single 0 Lk.toMod.ab) sM0)
        (Sh.const (TopSite X_C.X) Unit)
    let sN0 : (AbSh.single 0 Lk_an.toMod.ab).Scalar ℂ :=
      @AbSh.instScalarSingleOfScalar (TopSite (π_C.An cxPt)) ℂ Complex.commRing.toRing 0
        Lk_an.toMod.ab (Lk_an.toMod.scalar (Analytic.HolSheaf (π_C.An cxPt)).holScalar)
    let sN : ((AbSh.single 0 Lk_an.toMod.ab).cochains
        (Sh.const (TopSite (π_C.An cxPt)) Unit)).Scalar ℂ :=
      @CxSh.instScalarSectionCx (TopSite (π_C.An cxPt)) ℂ Complex.commRing.toRing _
        (@CxSh.scalarGod (TopSite (π_C.An cxPt)) ℂ Complex.commRing.toRing
          (AbSh.single 0 Lk_an.toMod.ab) sN0)
        (Sh.const (TopSite (π_C.An cxPt)) Unit)
    let hbc_raw := (PeriodRelations.Picard.comparison X_C cxPt).module
      ((π_C.anHolMap cxPt).mapLine Lk) Lk.fp ((π_C.anHolMap cxPt).isBC_mapLine Lk) 1
    have hid_eq : cxPt.toRingHom = RingHom.id ℂ := by
      dsimp only [cxPt, PeriodRelations.Picard.cxPt]
      exact Sp.toRingHom_pt (RingHom.id ℂ)
    let hbc_C : IsBC (RingHom.id ℂ) (((π_C.anHolMap cxPt).mapLine Lk).H 1) := hid_eq ▸ hbc_raw
    let instM : Module ℂ (Lk.toMod.H 1) := @Cx.moduleH _ 1 ℂ Complex.commRing.toRing sM
    let instN : Module ℂ (Lk_an.toMod.H 1) := @Cx.moduleH _ 1 ℂ Complex.commRing.toRing sN
    obtain ⟨e, he⟩ := hbc_C.exists_equiv (show algebraMap ℂ ℂ = RingHom.id ℂ from rfl)
    refine ⟨fun a b => ?_⟩
    have h0 : (((π_C.anHolMap cxPt).mapLine Lk).H 1) a =
        (((π_C.anHolMap cxPt).mapLine Lk).H 1) b := @Subsingleton.elim _ hsub_an _ _
    have hab := e.injective ((he a).trans (h0.trans (he b).symm))
    have h2 := congrArg (@TensorProduct.lid ℂ _ (Lk.toMod.H 1) _ instM) hab
    simpa using h2
  have hsub_k : Subsingleton ((p_k.lineMap (1 / B₀)).toMod.H 1) :=
    subsingleton_of_field_ext ψ hpb_ψ (p_k.lineMap (1 / B₀)) hsub_C
  have hsp₀ : Sp.map val ≫ Sp.map incl = Sp.map A.val.toRingHom := by
    rw [← Sp.map_comp, hcomp]
  let p_val : X ⟶ (pullback f₀ (Sp.map incl) : Scheme.{0}) :=
    pullback.lift p₀ (π ≫ Sp.map val) (by rw [Category.assoc, hsp₀]; exact hpb₀.w)
  have hp_val_k : p_val ≫ p_k = p₀ := pullback.lift_fst _ _ _
  have hpb_val : IsPullback p_val π f_k (Sp.map val) :=
    IsPullback.of_right (by rw [hp_val_k, hsp₀]; exact hpb₀)
      (pullback.lift_snd _ _ _) hpb_k
  have hsub_X : Subsingleton ((p_val.lineMap (p_k.lineMap (1 / B₀))).toMod.H 1) :=
    subsingleton_of_flat_baseChange_field hflat_val hpb_val (p_k.lineMap (1 / B₀)) hsub_k
  have hsub_p0 : Subsingleton ((p₀.lineMap (1 / B₀)).toMod.H 1) := by
    have hL_eq : p_val.lineMap (p_k.lineMap (1 / B₀)) = p₀.lineMap (1 / B₀) := by
      have h1 : (p_val ≫ p_k).lineMap (1 / B₀) = p_val.lineMap (p_k.lineMap (1 / B₀)) :=
        congrArg (fun m : LineBundle X₀.𝒪 →* LineBundle X.𝒪 => m (1 / B₀))
          (Scheme.Hom.comp_lineMap p_val p_k)
      rw [← h1, hp_val_k]
    rw [← hL_eq]
    exact hsub_X
  obtain ⟨u, hu⟩ := hBe.symm
  have heq_line : p₀.lineMap (1 / B₀) =
      LineBundle.principal X.𝒪 u⁻¹ * (1 / B) := by
    calc p₀.lineMap (1 / B₀) = (p₀.lineMap B₀)⁻¹ := by rw [one_div, map_inv]
      _ = ((p₀ ≫ g₀).lineMap (PSpace.O1 σ))⁻¹ := by rw [Scheme.Hom.comp_lineMap]; rfl
      _ = (g.lineMap (PSpace.O1 σ))⁻¹ := by rw [hpg₀]
      _ = (LineBundle.principal X.𝒪 u * B)⁻¹ := by rw [hu]
      _ = LineBundle.principal X.𝒪 u⁻¹ * B⁻¹ := by rw [mul_inv, map_inv]
      _ = LineBundle.principal X.𝒪 u⁻¹ * (1 / B) := by rw [one_div]
  let eL : (1 / B).toMod.Equiv (p₀.lineMap (1 / B₀)).toMod :=
    LineBundle.equivOfPrincipal u⁻¹ heq_line.symm
  have hbij : ∀ x, Function.Bijective (eL.toHom x) := fun x => (eL.stalk x).bijective
  have hbijH : Function.Bijective (eL.toHom.H 1) := eL.toHom.bijective_H hbij 1
  have : Subsingleton ((p₀.lineMap (1 / B₀)).toMod.H 1) := hsub_p0
  exact ⟨fun a b => hbijH.1 (Subsingleton.elim _ _)⟩

end GAGAKodaira

end DML.KodairaHOneVanish
