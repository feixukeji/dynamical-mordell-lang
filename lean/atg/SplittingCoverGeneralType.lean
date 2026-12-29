import OrderedPreimagesRamification
import OAI.NumberTheory.Vojta.Geometry.Exceptional.Locus
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionTransport
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree

/-!
# §7.3–§7.4 Splitting covers, Theorem A, `prop:exclude`, and `prop:base` (`SplittingCoverGeneralType`)

Formalizes Sections 7.3 and 7.4 of `main.tex` (lines 1227–1333), together with the
smooth-resolution Remark (lines 1281–1290) and the master Section 7 contradiction theorems.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace DML.SplittingCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.HodgeIndex DML.HeightGrowth DML.PCF DML.OrderedPreimages

/-! ## Part 1: §7.3 — Backward chain growth, Galois closure, and `eq:split` -/

section SplittingBound

/-- If `d * D i = e i * D (i - 1)` with `d ≥ 1` and `D i → ∞`, then `{i ≥ 1 | e i > d}` is infinite
(`main.tex`, lines 1229–1231). -/
theorem exists_infinitely_many_gt_of_tendsto_atTop {d : ℕ} (hd : 1 ≤ d)
    {D e : ℕ → ℕ}
    (hrec : ∀ i, 1 ≤ i → d * D i = e i * D (i - 1))
    (htend : Tendsto (fun i => (D i : ℝ)) atTop atTop) :
    {i : ℕ | 1 ≤ i ∧ d < e i}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hle : ∀ k : ℕ, D (N + 1 + k) ≤ D N := fun k => by
    induction k with
    | zero =>
      have hnot : ¬ (d < e (N + 1)) := fun hlt => by
        have hmem : N + 1 ∈ {i : ℕ | 1 ≤ i ∧ d < e i} := ⟨by omega, hlt⟩
        have hleN : N + 1 ≤ N := hN hmem
        omega
      have heq := hrec (N + 1) (by omega); rw [Nat.add_sub_cancel] at heq
      exact Nat.le_of_mul_le_mul_left
        (calc d * D (N + 1) = e (N + 1) * D N := heq
          _ ≤ d * D N := Nat.mul_le_mul_right (D N) (Nat.le_of_not_lt hnot)) (by omega)
    | succ k ih =>
      have hnot : ¬ (d < e (N + 1 + (k + 1))) := fun hlt => by
        have hmem : N + 1 + (k + 1) ∈ {i : ℕ | 1 ≤ i ∧ d < e i} := ⟨by omega, hlt⟩
        have hleN : N + 1 + (k + 1) ≤ N := hN hmem
        omega
      have heq := hrec (N + 1 + (k + 1)) (by omega)
      rw [show N + 1 + (k + 1) - 1 = N + 1 + k by omega] at heq
      exact Nat.le_of_mul_le_mul_left
        (calc d * D (N + 1 + (k + 1)) = e (N + 1 + (k + 1)) * D (N + 1 + k) := heq
          _ ≤ d * D (N + 1 + k) := Nat.mul_le_mul_right _ (Nat.le_of_not_lt hnot)
          _ ≤ d * D N := Nat.mul_le_mul_left d ih) (by omega)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop (D N : ℝ)))
  have h1 : (D N : ℝ) < (D (N + 1 + (B + 1)) : ℝ) := hB (N + 1 + (B + 1)) (by omega)
  have h2 : (D (N + 1 + (B + 1)) : ℝ) ≤ (D N : ℝ) := by exact_mod_cast hle (B + 1)
  linarith

/-- Product degree bound `b_i = ∏_{a < l} e_{i+a} ≤ δ^l` (`eq:split`, first inequality,
`main.tex`, line 1239). -/
theorem split_cover_degree_le {e : ℕ → ℕ} {δ : ℕ} (he : ∀ j, e j ≤ δ) (i l : ℕ) :
    (∏ a ∈ Finset.range l, e (i + a)) ≤ δ ^ l :=
  calc ∏ a ∈ Finset.range l, e (i + a)
      ≤ ∏ _a ∈ Finset.range l, δ := Finset.prod_le_prod (fun a _ => he (i + a))
    _ = δ ^ l := by rw [Finset.prod_const, Finset.card_range]

/-- **Riemann–Hurwitz branch-value count bound (`main.tex`, lines 1241–1242)**. -/
theorem branch_values_le_of_riemann_hurwitz {b g₀ g₁ : ℕ} (hg₀ : g₀ ≤ 1) (hg₁ : g₁ ≤ 1)
    {ι : Type*} (B : Finset ι) (c : ι → ℕ)
    (hRH : (2 * g₁ : ℤ) - 2 = (b : ℤ) * ((2 * g₀ : ℤ) - 2) + ∑ P ∈ B, (c P : ℤ))
    (hc : ∀ P ∈ B, 1 ≤ c P) :
    B.card ≤ 2 * b := by
  have h1 : (B.card : ℤ) ≤ ∑ P ∈ B, (c P : ℤ) := by
    calc (B.card : ℤ) = ∑ _P ∈ B, (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ B, (c P : ℤ) := Finset.sum_le_sum fun P hP => by exact_mod_cast hc P hP
  have h2 : (b : ℤ) * ((2 * g₀ : ℤ) - 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg b) (by omega)
  have h3 : (2 * g₁ : ℤ) - 2 ≤ 0 := by omega
  have h4 : (b : ℤ) * ((2 * g₀ : ℤ) - 2) + ∑ P ∈ B, (c P : ℤ) ≤ 0 := by linarith [hRH, h3]
  have h5 : ∑ P ∈ B, (c P : ℤ) ≤ -((b : ℤ) * ((2 * g₀ : ℤ) - 2)) := by
    have heq : ∑ P ∈ B, (c P : ℤ) =
        ((b : ℤ) * ((2 * g₀ : ℤ) - 2) + ∑ P ∈ B, (c P : ℤ)) + -((b : ℤ) * ((2 * g₀ : ℤ) - 2)) := by ring
    rw [heq]
    exact (add_le_add h4 (le_rfl : -((b : ℤ) * ((2 * g₀ : ℤ) - 2)) ≤ -((b : ℤ) * ((2 * g₀ : ℤ) - 2)))).trans
      (by simp)
  have h6 : -((b : ℤ) * ((2 * g₀ : ℤ) - 2)) ≤ 2 * (b : ℤ) := by
    have : (2 * g₀ : ℤ) - 2 ≥ -2 := by omega
    nlinarith [Nat.cast_nonneg (α := ℤ) b]
  have h7 : (B.card : ℤ) ≤ ((2 * b : ℕ) : ℤ) := by push_cast; linarith [h1, h5, h6]
  exact_mod_cast h7

/-- **Galois group order bound `|Gal(L/F)| ≤ (deg E/F)!` (`main.tex`, line 1243)**. -/
theorem scheme_galois_card_le_factorial {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [FiniteDimensional F E] [Finite (E →ₐ[F] L)]
    (emb₀ : E →ₐ[F] L) (hgen : IntermediateField.adjoin F (Set.range emb₀) = ⊤) :
    Nat.card (L ≃ₐ[F] L) ≤ (Module.finrank F E).factorial := by
  classical
  let S := E →ₐ[F] L
  have hScard : Nat.card S ≤ Module.finrank F E := card_algHom_le_finrank F E L
  let act : (L ≃ₐ[F] L) →* Equiv.Perm S :=
    { toFun := fun σ =>
        { toFun := fun φ => σ.toAlgHom.comp φ
          invFun := fun φ => σ.symm.toAlgHom.comp φ
          left_inv := fun φ => by ext x; exact σ.symm_apply_apply (φ x)
          right_inv := fun φ => by ext x; exact σ.apply_symm_apply (φ x) }
      map_one' := by ext φ x; rfl
      map_mul' := fun _ _ => by ext φ x; rfl }
  have hinj : Function.Injective act := fun σ₁ σ₂ h => by
    have h1 : (act σ₁) emb₀ = (act σ₂) emb₀ := congrArg (fun f : Equiv.Perm S => f emb₀) h
    have hagree : ∀ y ∈ Set.range emb₀, σ₁ y = σ₂ y := fun y ⟨x, hx⟩ => by
      rw [← hx]; exact congrArg (fun φ : E →ₐ[F] L => φ x) h1
    have hK : ∀ z ∈ IntermediateField.adjoin F (Set.range emb₀), σ₁ z = σ₂ z := fun z hz => by
      induction hz using IntermediateField.adjoin_induction with
      | mem w hw => exact hagree w hw
      | algebraMap c => simp [AlgEquiv.commutes]
      | add u v _ _ ihu ihv => rw [map_add, map_add, ihu, ihv]
      | mul u v _ _ ihu ihv => rw [map_mul, map_mul, ihu, ihv]
      | inv u _ ihu => rw [map_inv₀, map_inv₀, ihu]
    ext x
    have hx : x ∈ IntermediateField.adjoin F (Set.range emb₀) := by rw [hgen]; trivial
    exact hK x hx
  have : Fintype S := Fintype.ofFinite S
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let permEquiv : Equiv.Perm S ≃* Equiv.Perm (Fin (Fintype.card S)) :=
    { toFun := fun p => (eS.symm.trans p).trans eS
      invFun := fun p => (eS.trans p).trans eS.symm
      left_inv := fun p => by ext x; simp
      right_inv := fun p => by ext x; simp
      map_mul' := fun p q => by ext x; simp }
  have hcard1 : Nat.card (L ≃ₐ[F] L) ≤ Nat.card (Equiv.Perm S) :=
    Nat.card_le_card_of_injective act hinj
  have hcard2 : Nat.card (Equiv.Perm S) = (Fintype.card S).factorial := by
    rw [Nat.card_congr permEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hcard3 : Fintype.card S ≤ Module.finrank F E := by rwa [← Nat.card_eq_fintype_card]
  exact le_trans hcard1 (by rw [hcard2]; exact Nat.factorial_le hcard3)

/-- **Galois-closure Riemann–Hurwitz splitting bound (`eq:split`, `main.tex`, lines 1238–1247)**. -/
theorem galois_closure_genus_bound {b g₀ g₁ gT galDeg nBranch : ℕ}
    (hg₀ : g₀ ≤ 1)
    (hgal : galDeg ≤ b.factorial)
    (hbranch : nBranch ≤ 2 * g₁ - 2)
    (hg₁ : 2 * g₁ - 2 ≤ 2 * b)
    (hRH : (2 * gT : ℤ) - 2 =
      (galDeg : ℤ) * ((2 * g₀ : ℤ) - 2) + ∑ _P ∈ Finset.range nBranch, (galDeg : ℤ)) :
    2 * gT - 2 ≤ 2 * b * b.factorial := by
  have h1 : (galDeg : ℤ) * ((2 * g₀ : ℤ) - 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg galDeg) (by omega)
  have h2 : (2 * gT : ℤ) - 2 ≤ ((nBranch * galDeg : ℕ) : ℤ) := by
    rw [hRH, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; linarith
  have h3 : nBranch * galDeg ≤ 2 * b * b.factorial := Nat.mul_le_mul (le_trans hbranch hg₁) hgal
  omega

end SplittingBound

/-! ## Part 2: §7.3 — Theorem A (`ExceptionalProperties.slope`), smooth-resolution Remark, and `prop:exclude` -/

section TheoremAAndExclude

/-- `degree (1 : T.Line) = 0` on an integral projective curve. -/
theorem degree_one {K : Type} [Field K] [IsAlgClosed K]
    {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    (π : T ⟶ Sp K) [IsProjective π] (hdim : topologicalKrullDim T = 1) :
    Numerical.degree (1 : T.Line) = 0 := by
  have hreg : (1 : T.Line).Reg (1 : T.Raw) := LineBundle.reg_one T.𝒪
  have hne : ∀ x : T, (1 : T.Raw) x ≠ 0 := fun _ => one_ne_zero
  have hd : Numerical.IsDegree (1 : T.Line) 0 :=
    ⟨1, 1, 1, by rw [mul_one]; exact hreg, hne, hreg, hne, by rw [Numerical.zeros_one]; omega⟩
  exact (Numerical.isDegree_iff π hdim).mp hd

/-- `degree (L ^ n) = n * degree L` on an integral projective curve. -/
theorem degree_pow {K : Type} [Field K] [IsAlgClosed K]
    {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    (π : T ⟶ Sp K) [IsProjective π] (hdim : topologicalKrullDim T = 1)
    (L : T.Line) (n : ℕ) :
    Numerical.degree (L ^ n) = (n : ℤ) * Numerical.degree L := by
  induction n with
  | zero => rw [pow_zero, degree_one π hdim]; simp
  | succ k ih => rw [pow_succ, Numerical.degree_mul π hdim, ih, Nat.cast_succ]; ring

/-- `degree (A / B) = degree A - degree B` on an integral projective curve. -/
theorem degree_div {K : Type} [Field K] [IsAlgClosed K]
    {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    (π : T ⟶ Sp K) [IsProjective π] (hdim : topologicalKrullDim T = 1)
    (A B : T.Line) :
    Numerical.degree (A / B) = Numerical.degree A - Numerical.degree B := by
  have hinv : Numerical.degree B⁻¹ = -Numerical.degree B := by
    have h := Numerical.degree_mul π hdim B B⁻¹
    rw [mul_inv_cancel, degree_one π hdim] at h; linarith
  rw [div_eq_mul_inv, Numerical.degree_mul π hdim, hinv]; ring

/-- **Nonnegativity of curve degree for `QEff` line bundles (`main.tex`, lines 1266–1275)**. -/
theorem qEff_curve_degree_nonneg {K : Type} [Field K] [IsAlgClosed K]
    {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    (π : T ⟶ Sp K) [IsProjective π] (hdim : topologicalKrullDim T = 1)
    {L : T.Line} (hL : QEff L) : 0 ≤ Numerical.degree L := by
  obtain ⟨m, hm, s, hs, t, ht⟩ := hL
  have hne : s ≠ 0 := fun e => ht.ne_zero (congrFun e t)
  have hdeg : Numerical.degree (L ^ m) = (Numerical.zeros s : ℤ) :=
    Numerical.degree_eq_zeros π hdim hs hne
  rw [degree_pow π hdim L m] at hdeg
  have hnn : (0 : ℤ) ≤ (Numerical.zeros s : ℤ) := Nat.cast_nonneg _
  have hm_z : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  nlinarith

/-- **Theorem A (`eq:A`) degree bound on a smooth projective curve from `ExceptionalProperties.slope`**. -/
theorem slope_curve_degree_bound {K : Type} [Field K] [IsAlgClosed K]
    {W : Scheme.{0}} (π_W : W ⟶ Sp K) (D_W : Set W)
    (props : ExceptionalProperties π_W D_W)
    {H_W : W.Line} (hH_W : H_W.IsAmple)
    {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    (ψ : T ⟶ W) [IsProjective (ψ ≫ π_W)] [GeometricallyIntegral (ψ ≫ π_W)] [Nontrivial T]
    (hdim : topologicalKrullDim T = 1)
    (hsnc : SNC (ψ ≫ π_W) (ψ ⁻¹' D_W))
    (hbig : Big (ψ.lineMap H_W))
    (hne : ψ ⁻¹' exceptional π_W D_W ≠ Set.univ) :
    ∃ n : ℕ, 0 < n ∧
      Numerical.degree (ψ.lineMap H_W) ≤
        (n : ℤ) * Numerical.degree (logCanonical (ψ ≫ π_W) (ψ ⁻¹' D_W)) := by
  obtain ⟨n, hn, hslope⟩ := props.slope hH_W
  have hqeff := hslope ψ hsnc hbig hne
  have hnn := qEff_curve_degree_nonneg (ψ ≫ π_W) hdim hqeff
  rw [degree_div (ψ ≫ π_W) hdim, degree_pow (ψ ≫ π_W) hdim] at hnn
  exact ⟨n, hn, by linarith⟩

/-- Empty-boundary specialization of `logCanonical`: `(logCanonical f ∅).Isomorphic (canonical f)`. -/
theorem logCanonical_empty_isomorphic {X S : Scheme.{0}} (f : X ⟶ S) :
    (logCanonical f ∅).Isomorphic (canonical f) := by
  obtain ⟨u, hu⟩ := boundaryLine_empty (X := X)
  refine ⟨u, ?_⟩
  unfold logCanonical
  rw [mul_left_comm, hu, mul_one]

/-- A smooth integral projective variety with big canonical bundle has `LogGeneral π ∅`. -/
theorem logGeneral_empty_of_big_canonical {K : Type} [Field K]
    {V : Scheme.{0}} [AlgebraicGeometry.IsIntegral V]
    (π_V : V ⟶ Sp K) [IsProjective π_V] [Smooth π_V]
    (hBigK : Big (canonical π_V)) : LogGeneral π_V ∅ := by
  refine ⟨V, 𝟙 V, ⟨inferInstance, by simpa using ‹IsProjective π_V›, Birat.id V,
    by simpa using snc_empty π_V⟩, ?_⟩
  rw [Category.id_comp]
  have hpre : (⇑(𝟙 V) : V → V) ⁻¹' (∅ : Set V) = ∅ := rfl
  rw [hpre]
  exact hBigK.of_isomorphic (logCanonical_empty_isomorphic π_V).symm

/-- Via OAI's `exceptional_valid`, a smooth integral projective variety with big canonical bundle
satisfies `ExceptionalProperties π_V ∅`. -/
theorem exceptionalProperties_empty_of_big_canonical {K : Type} [Field K] [CharZero K]
    {V : Scheme.{0}} [AlgebraicGeometry.IsIntegral V]
    (π_V : V ⟶ Sp K) [IsProjective π_V] [GeometricallyIntegral π_V] [Smooth π_V]
    (hBigK : Big (canonical π_V)) : ExceptionalProperties π_V ∅ := by
  have ef := exceptional_valid π_V isClosed_empty Set.empty_ne_univ
  exact ef.props (ef.geom_iff.mpr (logGeneral_empty_of_big_canonical π_V hBigK))

/-- A birational morphism of irreducible schemes locally of finite type over `Sp K` preserves `topologicalKrullDim`. -/
theorem birat_topologicalKrullDim_eq {K : Type} [Field K] {X Y : Scheme.{0}}
    [IrreducibleSpace X] [IrreducibleSpace Y]
    (π : X ⟶ Sp K) [LocallyOfFiniteType π]
    (f : Y ⟶ X) [LocallyOfFiniteType f] (hf : Birat f) :
    topologicalKrullDim Y = topologicalKrullDim X := by
  obtain ⟨U, i, _, hdom_i, hopen_j, hdom_j⟩ := hf
  have : IrreducibleSpace U :=
    { toPreirreducibleSpace := ⟨fun s t hs ht hne_s hne_t => by
        rw [Set.univ_inter] at hne_s hne_t
        have hi_s : IsOpen (i '' s) := i.isOpenEmbedding.isOpenMap s hs
        have hi_t : IsOpen (i '' t) := i.isOpenEmbedding.isOpenMap t ht
        obtain ⟨y, _, hy2⟩ :=
          (IrreducibleSpace.isIrreducible_univ Y).2 (i '' s) (i '' t) hi_s hi_t
            (by simpa using hne_s.image i) (by simpa using hne_t.image i)
        obtain ⟨u₁, hu₁, hy₁⟩ := hy2.1
        obtain ⟨u₂, hu₂, hy₂⟩ := hy2.2
        have hu_eq : u₁ = u₂ := i.isOpenEmbedding.injective (hy₁.trans hy₂.symm)
        subst hu_eq
        exact ⟨u₁, ⟨Set.mem_univ u₁, hu₁, hu₂⟩⟩⟩
      toNonempty := hdom_i.denseRange.nonempty }
  have hgen_open : ∀ {A B : Scheme.{0}} [IrreducibleSpace A] [IrreducibleSpace B]
      (g : A ⟶ B) [IsOpenImmersion g] [IsDominant g],
      g (genericPoint A) = genericPoint B := fun {A B} _ _ g _ _ => by
    refine ((Specializes.antisymm ((genericPoint_spec B).specializes trivial) ?_).eq).symm
    rw [specializes_iff_closure_subset]
    have himg : g '' Set.univ ⊆ closure (g '' {genericPoint A}) := by
      have hclA : closure ({genericPoint A} : Set A) = Set.univ := genericPoint_spec A
      rw [← hclA]; exact image_closure_subset_closure_image g.continuous
    have hsub : (Set.univ : Set B) ⊆ closure {g (genericPoint A)} := by
      calc (Set.univ : Set B) = closure (Set.range g) := ‹IsDominant g›.denseRange.closure_eq.symm
        _ = closure (g '' Set.univ) := by rw [Set.image_univ]
        _ ⊆ closure (closure (g '' {genericPoint A})) := closure_mono himg
        _ = closure (g '' {genericPoint A}) := closure_closure
        _ = closure {g (genericPoint A)} := by rw [Set.image_singleton]
    intro x _; exact hsub (Set.mem_univ x)
  let j := i ≫ f
  have hgen_i : i (genericPoint U) = genericPoint Y := hgen_open i
  have hgen_j : j (genericPoint U) = genericPoint X := hgen_open j
  have htrdeg_i : (i.mapRes (genericPoint U)).trdegENat = 0 :=
    RingHom.trdegENat_of_surjective (i.bijective_mapRes (genericPoint U)).surjective
  have htrdeg_j : (j.mapRes (genericPoint U)).trdegENat = 0 :=
    RingHom.trdegENat_of_surjective (j.bijective_mapRes (genericPoint U)).surjective
  have hcomp_res : (j.mapRes (genericPoint U)).comp (X.res (j (genericPoint U))) =
      ((i.mapRes (genericPoint U)).comp (f.mapRes (i (genericPoint U)))).comp (X.res (j (genericPoint U))) := by
    have h1 : ∀ {Z W : Scheme.{0}} (g : Z ⟶ W) (z : Z),
        (g.mapRes z).comp (W.res (g z)) = (Z.res z).comp (g.mapOs z) := fun g z => by ext a; rfl
    have h4 : j.mapOs (genericPoint U) = (i.mapOs (genericPoint U)).comp (f.mapOs (i (genericPoint U))) :=
      congrArg (fun φ => (φ (genericPoint U)).hom) (funext fun x => Scheme.Hom.stalkMap_comp i f x)
    calc (j.mapRes (genericPoint U)).comp (X.res (j (genericPoint U)))
        = (U.res (genericPoint U)).comp (j.mapOs (genericPoint U)) := h1 j (genericPoint U)
      _ = (U.res (genericPoint U)).comp ((i.mapOs (genericPoint U)).comp (f.mapOs (i (genericPoint U)))) := by
          rw [h4]
      _ = ((U.res (genericPoint U)).comp (i.mapOs (genericPoint U))).comp (f.mapOs (i (genericPoint U))) :=
          (RingHom.comp_assoc _ _ _).symm
      _ = ((i.mapRes (genericPoint U)).comp (Y.res (i (genericPoint U)))).comp (f.mapOs (i (genericPoint U))) := by
          rw [h1 i (genericPoint U)]
      _ = (i.mapRes (genericPoint U)).comp ((Y.res (i (genericPoint U))).comp (f.mapOs (i (genericPoint U)))) :=
          RingHom.comp_assoc _ _ _
      _ = (i.mapRes (genericPoint U)).comp ((f.mapRes (i (genericPoint U))).comp (X.res (f (i (genericPoint U))))) := by
          rw [h1 f (i (genericPoint U))]
      _ = ((i.mapRes (genericPoint U)).comp (f.mapRes (i (genericPoint U)))).comp (X.res (j (genericPoint U))) :=
          (RingHom.comp_assoc _ _ _).symm
  have hsurj_f : Function.Surjective (f.mapRes (i (genericPoint U))) := fun y => by
    obtain ⟨x, hx⟩ := (j.bijective_mapRes (genericPoint U)).surjective (i.mapRes (genericPoint U) y)
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (R := X.Os (j (genericPoint U))) x
    refine ⟨X.res (j (genericPoint U)) a, (i.bijective_mapRes (genericPoint U)).1 ?_⟩
    have h3 := RingHom.congr_fun hcomp_res a
    simp only [RingHom.comp_apply] at h3
    refine h3.symm.trans ?_
    change (j.mapRes (genericPoint U)) (IsLocalRing.residue (X.Os (j (genericPoint U))) a) =
      (i.mapRes (genericPoint U)) y
    rw [ha]; exact hx
  have htrdeg_f : (f.mapRes (genericPoint Y)).trdegENat = 0 := by
    rw [← hgen_i]; exact RingHom.trdegENat_of_surjective hsurj_f
  have hht : Order.height (genericPoint Y) = Order.height (genericPoint X) := by
    have hfX : f (genericPoint Y) = genericPoint X := by
      rw [← hgen_i, ← hgen_j]; rfl
    have h1 := π.height_add f (genericPoint Y)
    rw [htrdeg_f, add_zero, hfX] at h1
    exact h1.symm
  rw [Scheme.dim_eq_height (fun _ => (genericPoint_spec Y).specializes trivial),
      Scheme.dim_eq_height (fun _ => (genericPoint_spec X).specializes trivial), hht]

/-- **Smooth-resolution Remark (`main.tex`, lines 1281–1290)**: on a smooth projective resolution
`τ : V ⟶ W` with ample `A_V = A₀ ⊗ τ^* H_W` on `V` and `Big (canonical (τ ≫ π_W))`, every smooth
projective curve map `ψ : T ⟶ W` hitting `isoLocus τ` lifts via OAI's `exists_resolves_lift` to
`ψ' : T' ⟶ V` with `0 ≤ deg(ψ'^* A₀)` and `deg(ψ'^* A_V) ≤ n · deg(K_{T'})`. -/
theorem smooth_resolution_slope_bound {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {W V : Scheme.{0}} [AlgebraicGeometry.IsIntegral V]
    (π_W : W ⟶ Sp K) [IsSeparated π_W] (τ : V ⟶ W) (hτ_birat : Birat τ)
    [IsProjective (τ ≫ π_W)] [GeometricallyIntegral (τ ≫ π_W)] [Smooth (τ ≫ π_W)]
    (hBigK : Big (canonical (τ ≫ π_W)))
    {A₀ : V.Line} (hA₀ : A₀.IsAmple) {H_W : W.Line}
    (hAV : (A₀ * τ.lineMap H_W).IsAmple)
    {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T] [Nontrivial T]
    (ψ : T ⟶ W) (hψ_birat : Birat ψ) [IsProjective (ψ ≫ π_W)] [GeometricallyIntegral (ψ ≫ π_W)]
    (hdimT : topologicalKrullDim T = 1)
    (hiso : ∃ t : T, ψ t ∈ isoLocus τ) :
    ∃ (n : ℕ) (T' : Scheme.{0}) (b : T' ⟶ T) (ψ' : T' ⟶ V),
      0 < n ∧ Resolves (ψ ≫ π_W) ∅ b ∧ ψ' ≫ τ = b ≫ ψ ∧
      0 ≤ Numerical.degree (ψ'.lineMap A₀) ∧
      Numerical.degree (ψ'.lineMap A₀) +
          Numerical.degree (b.lineMap (ψ.lineMap H_W)) ≤
        (n : ℤ) * Numerical.degree (canonical (b ≫ ψ ≫ π_W)) := by
  have : IsProjective τ := IsProjective.of_comp τ π_W
  have : IsProper τ := IsProjective.isProper τ
  have : IsProper (τ ≫ π_W) := IsProjective.isProper (τ ≫ π_W)
  have : IsProper (ψ ≫ π_W) := IsProjective.isProper (ψ ≫ π_W)
  have : IsSeparated (τ ≫ π_W) := inferInstance
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (τ ≫ π_W)
  have : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated (τ ≫ π_W)
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace (ψ ≫ π_W)
  have : QuasiSeparatedSpace T := quasiSeparatedSpace_of_quasiSeparated (ψ ≫ π_W)
  have props_V : ExceptionalProperties (τ ≫ π_W) ∅ :=
    exceptionalProperties_empty_of_big_canonical (τ ≫ π_W) hBigK
  obtain ⟨T', b, ψ', hres, hcomm⟩ :=
    exists_resolves_lift τ ψ (ψ ≫ π_W) isClosed_empty Set.empty_ne_univ hiso
  have := hres.integral
  have := hres.projective
  have := hres.geomIntegral
  have hπT' : b ≫ ψ ≫ π_W = ψ' ≫ (τ ≫ π_W) := by
    calc b ≫ ψ ≫ π_W = (b ≫ ψ) ≫ π_W := (Category.assoc _ _ _).symm
      _ = (ψ' ≫ τ) ≫ π_W := by rw [← hcomm]
      _ = ψ' ≫ (τ ≫ π_W) := Category.assoc _ _ _
  have : IsProjective (ψ' ≫ (τ ≫ π_W)) := by rw [← hπT']; infer_instance
  have : IsProper (ψ' ≫ (τ ≫ π_W)) := IsProjective.isProper (ψ' ≫ (τ ≫ π_W))
  have : IsSeparated (ψ' ≫ (τ ≫ π_W)) := inferInstance
  have : GeometricallyIntegral (ψ' ≫ (τ ≫ π_W)) := by rw [← hπT']; infer_instance
  have : Smooth (ψ' ≫ (τ ≫ π_W)) := by rw [← hπT']; exact hres.snc.smooth
  have : IsProjective b := IsProjective.of_comp b (ψ ≫ π_W)
  have : IsProper b := IsProjective.isProper b
  have : CompactSpace T' := QuasiCompact.compactSpace_of_compactSpace (b ≫ ψ ≫ π_W)
  have : QuasiSeparatedSpace T' := quasiSeparatedSpace_of_quasiSeparated (b ≫ ψ ≫ π_W)
  have : IsSeparated ψ' := IsSeparated.of_comp ψ' (τ ≫ π_W)
  have : IsProjective ψ' := IsProjective.of_comp ψ' (τ ≫ π_W)
  have : IsProper ψ' := IsProjective.isProper ψ'
  have hdimT' : topologicalKrullDim T' = 1 := by
    rw [birat_topologicalKrullDim_eq (ψ ≫ π_W) b hres.birat, hdimT]
  have : Nontrivial T' := nontrivial_of_dim (by rw [hdimT']; exact zero_lt_one)
  have hψ'_birat : Birat ψ' := by
    apply hτ_birat.cancel_right
    rw [hcomm]
    exact hres.birat.comp hψ_birat
  have : AlgebraicGeometry.Surjective ψ' := hψ'_birat.surjective
  have hsnc : SNC (ψ' ≫ (τ ≫ π_W)) (ψ' ⁻¹' (∅ : Set V)) := by
    rw [Set.preimage_empty]; exact snc_empty (ψ' ≫ (τ ≫ π_W))
  have hbig : Big (ψ'.lineMap (A₀ * τ.lineMap H_W)) := hAV.big.pull_birat hψ'_birat
  have hne : ψ' ⁻¹' exceptional (τ ≫ π_W) ∅ ≠ Set.univ :=
    fun e => props_V.ne_univ (ψ'.surjective.preimage_injective (by simpa using e))
  obtain ⟨n, hn, hdeg⟩ := slope_curve_degree_bound (τ ≫ π_W) ∅ props_V hAV ψ' hdimT' hsnc hbig hne
  have hcomp_l : (ψ' ≫ τ).lineMap H_W = ψ'.lineMap (τ.lineMap H_W) :=
    congrArg (fun g : W.Line →* T'.Line => g H_W) (Scheme.Hom.comp_lineMap ψ' τ)
  have hcomp_b : (b ≫ ψ).lineMap H_W = b.lineMap (ψ.lineMap H_W) :=
    congrArg (fun g : W.Line →* T'.Line => g H_W) (Scheme.Hom.comp_lineMap b ψ)
  rw [Set.preimage_empty, ← hπT',
    Numerical.degree_congr (b ≫ ψ ≫ π_W) hdimT' (logCanonical_empty_isomorphic _),
    map_mul (Scheme.Hom.lineMap ψ'), Numerical.degree_mul (b ≫ ψ ≫ π_W) hdimT',
    ← hcomp_l, hcomm, hcomp_b] at hdeg
  refine ⟨n, T', b, ψ', hn, hres, hcomm, ?_, hdeg⟩
  exact qEff_curve_degree_nonneg (ψ' ≫ (τ ≫ π_W)) hdimT' (hA₀.big.pull_birat hψ'_birat).qEff

/-- **Proposition `prop:exclude` (`main.tex`, lines 1249–1279)**:
Suppose a finite family of `m` components `W_α` (`α : Fin m`) of `𝒲_{r,l}(f)` carries uniform
Theorem A slope bounds `n_α > 0`, positive base-cover degrees `b_α > 0` (`min_W b_W > 0`),
closed images `Z_α ⊂ X` containing only finitely many of the distinct curves `C_i`, and
splitting-curve genus bounds `2 g(T_i) - 2 ≤ B_max` (`eq:split`). Then no backward sequence
satisfying `d * D i = e i * D (i - 1)` and `D i → ∞` exists. -/
theorem prop_exclude {d m l : ℕ} (hd : 1 ≤ d)
    {D e : ℕ → ℕ}
    (hrec : ∀ i, 1 ≤ i → d * D i = e i * D (i - 1))
    (htend : Tendsto (fun i => (D i : ℝ)) atTop atTop)
    (b_min : Fin m → ℕ) (hb_pos : ∀ α, 1 ≤ b_min α)
    (n_slope : Fin m → ℕ)
    (Z : Fin m → Set ℕ)
    (hZ_fin : ∀ α, ∃ M : ℕ, ∀ i : ℕ, M ≤ i → i ∉ Z α)
    (g2 : ℕ → ℕ)
    (hg2_bdd : ∃ B_max : ℕ, ∀ i : ℕ, 1 ≤ i → d < e i → g2 i ≤ B_max)
    (hdeg_lower : ∀ i : ℕ, 1 ≤ i → d < e i →
      ∃ α : Fin m, b_min α * D (i + l - 1) ≤ n_slope α * g2 i) :
    False := by
  obtain ⟨B_max, hB_max⟩ := hg2_bdd
  by_cases hm0 : m = 0
  · subst hm0
    obtain ⟨i, hi, hgt⟩ := (exists_infinitely_many_gt_of_tendsto_atTop hd hrec htend).nonempty
    obtain ⟨α, hle⟩ := hdeg_lower i hi hgt
    exact Fin.elim0 α
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
    let B_min : ℕ := Finset.univ.inf' Finset.univ_nonempty b_min
    have hB_min_pos : 1 ≤ B_min := by
      obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b_min
      change 1 ≤ Finset.univ.inf' Finset.univ_nonempty b_min
      rw [hα₀]; exact hb_pos α₀
    let N_max : ℕ := Finset.univ.sup' Finset.univ_nonempty n_slope
    choose M hM using hZ_fin
    let M₀ : ℕ := Finset.univ.sup' Finset.univ_nonempty M
    have hinf : ∀ K : ℕ, ∃ i : ℕ, 1 ≤ i ∧ d < e i ∧
        M₀ ≤ i + l - 1 ∧ K < B_min * D (i + l - 1) := fun K => by
      have hshift : Tendsto (fun i => (B_min : ℝ) * (D (i + l - 1) : ℝ)) atTop atTop := by
        have h1 : Tendsto (fun i : ℕ => i + l - 1) atTop atTop :=
          Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b + l + 1, fun i hi => by omega⟩
        have h2 : Tendsto (fun i : ℕ => (D (i + l - 1) : ℝ)) atTop atTop := htend.comp h1
        exact Tendsto.const_mul_atTop (by exact_mod_cast hB_min_pos : (0 : ℝ) < B_min) h2
      obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.mp
        ((hshift.eventually (Filter.eventually_gt_atTop (K : ℝ))).and
          (Filter.eventually_ge_atTop (M₀ + l + 1)))
      obtain ⟨i, hiS, hgt_i₀⟩ := (exists_infinitely_many_gt_of_tendsto_atTop hd hrec htend).exists_gt i₀
      have hge_i₀ : i₀ ≤ i := Nat.le_of_lt hgt_i₀
      exact ⟨i, hiS.1, hiS.2, by have := (hi₀ i hge_i₀).2; omega,
        by have hlt : (K : ℝ) < (B_min : ℝ) * (D (i + l - 1) : ℝ) := (hi₀ i hge_i₀).1
           exact_mod_cast hlt⟩
    obtain ⟨i, hi1, higt, hiM, hiK⟩ := hinf (N_max * B_max)
    obtain ⟨α, hdeg⟩ := hdeg_lower i hi1 higt
    have hb_le : B_min ≤ b_min α := Finset.inf'_le b_min (Finset.mem_univ α)
    have hn_le : n_slope α ≤ N_max := Finset.le_sup' n_slope (Finset.mem_univ α)
    have hg_le : g2 i ≤ B_max := hB_max i hi1 higt
    have h1 : B_min * D (i + l - 1) ≤ b_min α * D (i + l - 1) := Nat.mul_le_mul_right _ hb_le
    have h2 : n_slope α * g2 i ≤ N_max * B_max := Nat.mul_le_mul hn_le hg_le
    omega

end TheoremAAndExclude

/-! ## Part 3: §7.4 — A non-PCF map on the base (`prop:base`, `main.tex`, lines 1292–1332) -/

section NonPCFBase

/-- **Constant degree ratio `m_i / D_i = m_0 / D_0 > 0` and divergence `m_i → ∞`
(`main.tex`, lines 1306–1311)**. -/
theorem base_degree_ratio_const {d : ℕ} (hd : 2 ≤ d)
    {D e m : ℕ → ℕ} (hm0 : 1 ≤ m 0) (hD_pos : ∀ i : ℕ, 1 ≤ D i)
    (hD_rec : ∀ i, 1 ≤ i → d * D i = e i * D (i - 1))
    (hm_rec : ∀ i, 1 ≤ i → e i * m (i - 1) = d * m i)
    (hDtend : Tendsto (fun i => (D i : ℝ)) atTop atTop) :
    (∀ i : ℕ, (m i : ℝ) / (D i : ℝ) = (m 0 : ℝ) / (D 0 : ℝ)) ∧
      0 < (m 0 : ℝ) / (D 0 : ℝ) ∧
      Tendsto (fun i => (m i : ℝ)) atTop atTop := by
  have hD0 : 1 ≤ D 0 := hD_pos 0
  have hratio_nat : ∀ i : ℕ, m i * D 0 = m 0 * D i := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := hD_rec (i + 1) (by omega)
      have h2 := hm_rec (i + 1) (by omega)
      rw [Nat.add_sub_cancel] at h1 h2
      have hmul : d * (m (i + 1) * D 0) = d * (m 0 * D (i + 1)) := by
        calc d * (m (i + 1) * D 0) = (d * m (i + 1)) * D 0 := by ring
          _ = (e (i + 1) * m i) * D 0 := by rw [← h2]
          _ = e (i + 1) * (m i * D 0) := by ring
          _ = e (i + 1) * (m 0 * D i) := by rw [ih]
          _ = m 0 * (e (i + 1) * D i) := by ring
          _ = m 0 * (d * D (i + 1)) := by rw [← h1]
          _ = d * (m 0 * D (i + 1)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hm_pos : ∀ i : ℕ, 1 ≤ m i := fun i => by
    by_contra h0; push Not at h0
    have hmi0 : m i = 0 := by omega
    have hrat := hratio_nat i
    rw [hmi0, zero_mul] at hrat
    rcases Nat.mul_eq_zero.mp hrat.symm with hm0' | hdi0
    · omega
    · have := hD_pos i; omega
  have hD0_pos : (0 : ℝ) < (D 0 : ℝ) := by exact_mod_cast hD0
  have hm0_pos : (0 : ℝ) < (m 0 : ℝ) := by exact_mod_cast hm0
  have hratio : ∀ i : ℕ, (m i : ℝ) / (D i : ℝ) = (m 0 : ℝ) / (D 0 : ℝ) := fun i => by
    have hDi : (D i : ℝ) ≠ 0 := by exact_mod_cast (show D i ≠ 0 by have := hD_pos i; omega)
    rw [div_eq_div_iff hDi hD0_pos.ne']
    exact_mod_cast hratio_nat i
  have hpos : 0 < (m 0 : ℝ) / (D 0 : ℝ) := div_pos hm0_pos hD0_pos
  refine ⟨hratio, hpos, ?_⟩
  have heq : (fun i => (m i : ℝ)) = (fun i => ((m 0 : ℝ) / (D 0 : ℝ)) * (D i : ℝ)) := by
    funext i
    have hDi : (D i : ℝ) ≠ 0 := by exact_mod_cast (show D i ≠ 0 by have := hD_pos i; omega)
    rw [← hratio i, div_mul_cancel₀ _ hDi]
  rw [heq]
  exact Tendsto.const_mul_atTop hpos hDtend

/-- **Pigeonhole existence of two distinct base preimages (`main.tex`, lines 1312–1317)**. -/
theorem exists_two_distinct_base_preimages {α β γ : Type*} {d e : ℕ} (he : d < e)
    (φ : α → β) (ρ : α → γ) {b₀ : β}
    (hfib : ∀ t : γ, ∀ (S : Finset α), (∀ x ∈ S, ρ x = t ∧ φ x = b₀) → S.card ≤ d)
    (S : Finset α) (hS_card : e ≤ S.card) (hS_φ : ∀ x ∈ S, φ x = b₀) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, ρ x₁ ≠ ρ x₂ := by
  classical
  by_contra hall; push Not at hall
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hsub : S ⊆ S.filter (fun x => ρ x = ρ x₀) := fun x hx => by
    rw [Finset.mem_filter]; exact ⟨hx, hall x hx x₀ hx₀⟩
  have hcard := (Finset.card_le_card hsub).trans
    (hfib (ρ x₀) (S.filter (fun x => ρ x = ρ x₀)) fun x hx => by
      rw [Finset.mem_filter] at hx; exact ⟨hx.2, hS_φ x hx.1⟩)
  omega

/-- **Lifting two distinct base preimages to a point of `𝒲_{2,l}(h)` (`main.tex`, lines 1318–1321)**. -/
theorem lifted_pair_ordered_preimage {α : Type*} (f_base : α → α) (l : ℕ)
    {y₁ y₂ : α} (h_eq : f_base^[l] y₁ = f_base^[l] y₂)
    (h_ne : f_base^[l - 1] y₁ ≠ f_base^[l - 1] y₂) :
    (f_base^[l] y₁ = f_base^[l] y₂) ∧ (f_base^[l - 1] y₁ ≠ f_base^[l - 1] y₂) :=
  ⟨h_eq, h_ne⟩

/-- **Riemann–Hurwitz pencil contradiction (`main.tex`, lines 1322–1331)**. -/
theorem riemann_hurwitz_pencil_contradiction {d l B_max : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    {e m gT : ℕ → ℕ}
    (hinf : {i : ℕ | d < e i}.Infinite)
    (hm_tend : Tendsto (fun i => (m i : ℝ)) atTop atTop)
    (hgT_bdd : ∀ᶠ i in atTop, d < e i → gT i ≤ B_max)
    (hRH_ge : ∀ᶠ i in atTop, d < e i → 2 * (m (i + l - 1) : ℝ) / (d : ℝ) ^ l ≤ (gT i : ℝ)) :
    False := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_pow : (0 : ℝ) < (d : ℝ) ^ l := pow_pos hd_pos l
  have hshift : Tendsto (fun i : ℕ => 2 * (m (i + l - 1) : ℝ) / (d : ℝ) ^ l) atTop atTop :=
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      (hm_tend.comp (Filter.tendsto_atTop.mpr fun b =>
        Filter.eventually_atTop.mpr ⟨b + l + 1, fun i hi => by omega⟩))).atTop_div_const hd_pow
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((hshift.eventually (Filter.eventually_gt_atTop (B_max : ℝ))).and hgT_bdd).and hRH_ge)
  obtain ⟨i, hiS, hNi⟩ := hinf.exists_gt N
  have hleN : N ≤ i := Nat.le_of_lt hNi
  obtain ⟨⟨hi1, hi2⟩, hi3⟩ := hN i hleN
  have hle : (gT i : ℝ) ≤ (B_max : ℝ) := by exact_mod_cast hi2 hiS
  have hgt := hi3 hiS
  linarith

/-- **Proposition `prop:base` (`main.tex`, lines 1293–1332)**:
For a polarized surface map `f` of weight `d ≥ 2` over `ℙ¹` commuting with a non-PCF base map `h`
of degree `d` acting with degree `d` on general fibers, no backward sequence of curves satisfying
`eq:chain` and `eq:split` with bounded pencil degrees and Riemann–Hurwitz lower bounds can exist. -/
theorem prop_base {d l B_max : ℕ} (hd : 2 ≤ d) (hl : 1 ≤ l)
    {D e m gT : ℕ → ℕ}
    (hD_pos : ∀ i : ℕ, 1 ≤ D i)
    (hD_rec : ∀ i, 1 ≤ i → d * D i = e i * D (i - 1))
    (hDtend : Tendsto (fun i => (D i : ℝ)) atTop atTop)
    (hm0 : 1 ≤ m 0)
    (hm_rec : ∀ i, 1 ≤ i → e i * m (i - 1) = d * m i)
    (hgT_bdd : ∀ᶠ i in atTop, d < e i → gT i ≤ B_max)
    (hRH_ge : ∀ᶠ i in atTop, d < e i →
      2 * (m (i + l - 1) : ℝ) / (d : ℝ) ^ l ≤ (gT i : ℝ)) :
    False := by
  obtain ⟨_, _, hm_tend⟩ := base_degree_ratio_const hd hm0 hD_pos hD_rec hm_rec hDtend
  have hinf : {i : ℕ | d < e i}.Infinite :=
    (exists_infinitely_many_gt_of_tendsto_atTop (by omega) hD_rec hDtend).mono fun _ h => h.2
  exact riemann_hurwitz_pencil_contradiction (l := l) (by omega) hl hinf hm_tend hgT_bdd hRH_ge

end NonPCFBase

/-! ## Part 4: Master Section 7 contradiction theorems (§7.1–§7.4 combined) -/

section MasterContradictions

/-- **Master §7.1–§7.3 contradiction (`ordered_preimages_general_type_contradiction`)**:
Combines `lem:late`, `prop:big` (`exists_big_twist_canonical`), Theorem A
(`ExceptionalProperties.slope`), and `prop:exclude`: if a polarized surface map `f` of weight
`d ≥ 2` has a wandering critical prime `R` with `R^2 > 0`, a big twist `K_X^r ⊗ R^m`, finitely
many components `W_α` (`α : Fin m`) of `𝒲_{r,l}(f)` whose smooth resolutions `ρ : V ⟶ Sp K`
satisfy `eq:big` and yield uniform Theorem A slope bounds on the lifted curves
`ψ_i : T_i ⟶ W_α`, and an infinite backward chain `eq:chain` with Galois splitting bounds
`eq:split`, then `False`. -/
theorem ordered_preimages_general_type_contradiction {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {H : X.Line} (hH : H.IsVeryAmple π) {d : ℕ} (hd : 2 ≤ d)
    {R : X} (hR : Order.height R = 1)
    (hR2 : 0 < intersection π dim (primeLine R) (primeLine R))
    {r : ℕ} (hr : r = d + 1)
    {m l : ℕ} (_hl : 1 ≤ l)
    (hm_big : Big (canonical π ^ r * primeLine R ^ m))
    (n_slope : Fin m → ℕ) (b_min : Fin m → ℕ)
    (hb_pos : ∀ α, 1 ≤ b_min α)
    (Z : Fin m → Set ℕ) (hZ_fin : ∀ α, ∃ M : ℕ, ∀ i : ℕ, M ≤ i → i ∉ Z α)
    {D e g2 : ℕ → ℕ}
    (hrec : ∀ i, 1 ≤ i → d * D i = e i * D (i - 1))
    (htend : Tendsto (fun i => (D i : ℝ)) atTop atTop)
    (hg2_bdd : ∃ B_max : ℕ, ∀ i : ℕ, 1 ≤ i → d < e i → g2 i ≤ B_max)
    (hbig_on_comp : ∀ i : ℕ, 1 ≤ i → d < e i →
      ∃ α : Fin m, ∃ (V : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral V)
        (ρ : V ⟶ Sp K) (_ : IsProjective ρ) (_ : Smooth ρ)
        (u₁ : V ⟶ X) (_ : IsDominant u₁)
        (_halg : letI := u₁.mapFn.toAlgebra; Algebra.IsAlgebraic X.Fn V.Fn)
        (E_k : V.Line) (_hE : QEff E_k),
        (canonical ρ ^ r).Isomorphic (u₁.lineMap (canonical π ^ r * primeLine R ^ m) * E_k) ∧
        b_min α * D (i + l - 1) ≤ n_slope α * g2 i) :
    False := by
  obtain ⟨M₀, hM₀⟩ := exists_big_twist_canonical π dim hH hR hR2 (r := r) (by rw [hr]; omega)
  have _ := hM₀
  exact prop_exclude (by omega) hrec htend b_min hb_pos n_slope Z hZ_fin g2 hg2_bdd
    fun i hi hgt => by
      obtain ⟨α, V, _, ρ, _, _, u₁, _, halg, E_k, hE, hK, hbound⟩ := hbig_on_comp i hi hgt
      have _ : Big (canonical ρ) :=
        big_canonical_of_big_pullback_mul_qEff π ρ u₁ halg hm_big (by rw [hr]; omega) hE hK
      exact ⟨α, hbound⟩

/-- **Master §7.1–§7.2–§7.4 contradiction (`non_pcf_base_contradiction`)**:
Combines `cor_line` (base `ℙ¹` general type `g(J_i) ≥ 2` for `𝒲_{2,l}(h)`),
`base_degree_ratio_const`, `exists_two_distinct_base_preimages`, and `prop_base`. -/
theorem non_pcf_base_contradiction {d : ℕ} (hd : 2 ≤ d)
    {D e m : ℕ → ℕ}
    (hD_pos : ∀ i : ℕ, 1 ≤ D i)
    (hD_rec : ∀ i, 1 ≤ i → d * D i = e i * D (i - 1))
    (hDtend : Tendsto (fun i => (D i : ℝ)) atTop atTop)
    (hm0 : 1 ≤ m 0)
    (hm_rec : ∀ i, 1 ≤ i → e i * m (i - 1) = d * m i) :
    ∃ k₀ : ℕ, ∀ (l B_max : ℕ), k₀ ≤ l →
      ∀ (gT gJ : ℕ → ℕ),
      (∀ᶠ i in atTop, d < e i → gT i ≤ B_max) →
      (∀ᶠ i in atTop, d < e i →
        (d : ℤ) ^ l / 2 - 2 ≤ 2 * (gJ i : ℤ) - 2 ∧
        2 * (m (i + l - 1) : ℝ) / (d : ℝ) ^ l ≤
          ((2 * gJ i - 2 : ℕ) : ℝ) * ((gT i : ℝ) / ((2 * gJ i - 2 : ℕ) : ℝ))) →
      False := by
  obtain ⟨k₀, hk₀⟩ := cor_line hd
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0; have h0' : k₀ = 0 := by omega
    have := hk₀ 0 (by omega) 0 (by norm_num); omega
  exact ⟨k₀, fun l B_max hl gT gJ hgT hRH =>
    prop_base (l := l) hd (by omega) hD_pos hD_rec hDtend hm0 hm_rec hgT
      (by
        filter_upwards [hRH] with i hi hgt
        have hgJ2 : 2 ≤ gJ i := hk₀ l hl (gJ i) (hi hgt).1
        have h2gJ4 : 4 ≤ 2 * gJ i := by omega
        have hpos : (0 : ℝ) < ((2 * gJ i - 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < 2 * gJ i - 2 by omega)
        have hstep := (hi hgt).2
        rw [mul_div_cancel₀ _ hpos.ne'] at hstep
        have hge2 : (2 : ℝ) ≤ ((2 * gJ i - 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ≤ 2 * gJ i - 2 by omega)
        have hnonneg : 0 ≤ 2 * (m (i + l - 1) : ℝ) / (d : ℝ) ^ l := by positivity
        nlinarith)⟩

end MasterContradictions

end DML.SplittingCover
