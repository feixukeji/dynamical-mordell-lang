import FiniteGroupActionLos
open Filter
namespace DML.PlaneModelsCover.FiniteGroupAction
section ChooseRep
lemma choose_q1_ne_zero {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    Classical.choose (Classical.choose_spec h) ≠ 0 := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).1
lemma choose_q2_ne_zero {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))) ≠ 0 := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.1
lemma choose_p1_deg {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    (Classical.choose h).totalDegree ≤ D := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.1
lemma choose_q1_deg {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    (Classical.choose (Classical.choose_spec h)).totalDegree ≤ D := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.2.1
lemma choose_p2_deg {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    (Classical.choose (Classical.choose_spec (Classical.choose_spec h))).totalDegree ≤ D := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.2.2.1
lemma choose_q2_deg {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).totalDegree ≤ D := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.2.2.2.1
lemma choose_f1 {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    f.1 = ofFrac (Classical.choose h) (Classical.choose (Classical.choose_spec h)) := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.2.2.2.2.1
lemma choose_f2 {k : Type*} [Field k] {D : ℕ} {f : PlaneRatMap k} (h : HasRatDegLe k D f) :
    f.2 = ofFrac
      (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
      (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))) := by
  unfold HasRatDegLe at h
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2.2.2.2.2.2.2
lemma aevalRat_div_ofFrac_mul_den_of_le {k : Type*} [Field k] {D_a : ℕ}
    (P N₀ M₀ N₁ M₁ Dd : PlanePoly k) (hP : P.totalDegree ≤ D_a)
    (hM₀ : M₀ ≠ 0) (hM₁ : M₁ ≠ 0) (hDd : Dd ≠ 0) :
    aevalRat (ofFrac N₀ Dd / ofFrac M₀ Dd, ofFrac N₁ Dd / ofFrac M₁ Dd) P *
      toFunc (M₀ ^ D_a * M₁ ^ D_a) =
    toFunc (compPolyNum D_a P N₀ M₀ N₁ M₁) := by
  have hDdF : toFunc Dd ≠ 0 := toFunc_ne_zero_iff.mpr hDd
  have h0 : ofFrac N₀ Dd / ofFrac M₀ Dd = ofFrac N₀ M₀ := by
    unfold ofFrac; rw [div_div_div_cancel_right₀ hDdF]
  have h1 : ofFrac N₁ Dd / ofFrac M₁ Dd = ofFrac N₁ M₁ := by
    unfold ofFrac; rw [div_div_div_cancel_right₀ hDdF]
  rw [h0, h1, aevalRat_ofFrac_eq_compPoly hP hM₀ hM₁]
  unfold ofFrac
  change toFunc (compPolyNum D_a P N₀ M₀ N₁ M₁) / toFunc (compPolyDen D_a M₀ M₁) *
      toFunc (compPolyDen D_a M₀ M₁) = toFunc (compPolyNum D_a P N₀ M₀ N₁ M₁)
  exact div_mul_cancel₀ _ (toFunc_ne_zero_iff.mpr (compPolyDen_ne_zero D_a hM₀ hM₁))
lemma liftRatMap_eq_ofFrac (𝒰 : Ultrafilter ℕ) (D : ℕ) (f : ℕ → PlaneRatMap ℂ) (hf : ∀ n, HasRatDegLe ℂ D (f n)) :
    liftRatMap 𝒰 D f hf =
      (ofFrac (liftPolySeq 𝒰 D (fun n => Classical.choose (hf n)))
              (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (hf n)))),
       ofFrac (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf n)))))
              (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf n))))))) := rfl
lemma eventually_pderiv_ne_zero_of_ultra (𝒰 : Ultrafilter ℕ) {B : ℕ}
    {u : PlaneFunc (UltraField 𝒰)} (hu_nc : ∀ c : UltraField 𝒰, u ≠ toFunc (MvPolynomial.C c))
    {P Q : PlanePoly (UltraField 𝒰)} (hQ : Q ≠ 0) (hu_eq : u = toFunc P / toFunc Q)
    {P_s Q_s : ℕ → PlanePoly ℂ} (hP_d : ∀ n, (P_s n).totalDegree ≤ B)
    (hQ_d : ∀ n, (Q_s n).totalDegree ≤ B)
    (hP_l : liftPolySeq 𝒰 B P_s = P) (hQ_l : liftPolySeq 𝒰 B Q_s = Q) :
    {n : ℕ | MvPolynomial.pderiv 0 (P_s n) * Q_s n - P_s n * MvPolynomial.pderiv 0 (Q_s n) ≠ 0 ∨
      MvPolynomial.pderiv 1 (P_s n) * Q_s n - P_s n * MvPolynomial.pderiv 1 (Q_s n) ≠ 0} ∈ 𝒰 := by
  have hcase : ∀ (i : Fin 2),
      MvPolynomial.pderiv i P * Q - P * MvPolynomial.pderiv i Q ≠ 0 →
      {n : ℕ | MvPolynomial.pderiv i (P_s n) * Q_s n - P_s n * MvPolynomial.pderiv i (Q_s n) ≠ 0} ∈ 𝒰 := by
    intro i hi
    have hpi_d : ∀ n, (MvPolynomial.pderiv i (P_s n)).totalDegree ≤ B := fun n =>
      (pderiv_totalDegree_le i (P_s n)).trans ((Nat.sub_le _ 1).trans (hP_d n))
    have hqi_d : ∀ n, (MvPolynomial.pderiv i (Q_s n)).totalDegree ≤ B := fun n =>
      (pderiv_totalDegree_le i (Q_s n)).trans ((Nat.sub_le _ 1).trans (hQ_d n))
    have h1 : ∀ n, (MvPolynomial.pderiv i (P_s n) * Q_s n).totalDegree ≤ B + B := fun n =>
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hpi_d n) (hQ_d n))
    have h2 : ∀ n, (P_s n * MvPolynomial.pderiv i (Q_s n)).totalDegree ≤ B + B := fun n =>
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP_d n) (hqi_d n))
    have hdeg : ∀ n, (MvPolynomial.pderiv i (P_s n) * Q_s n - P_s n * MvPolynomial.pderiv i (Q_s n)).totalDegree ≤ B + B :=
      fun n => (MvPolynomial.totalDegree_sub _ _).trans (max_le (h1 n) (h2 n))
    have hm : ∀ (A B' : ℕ → PlanePoly ℂ), (∀ n, (A n).totalDegree ≤ B) → (∀ n, (B' n).totalDegree ≤ B) →
        liftPolySeq 𝒰 (B + B) (fun n => A n * B' n) = liftPolySeq 𝒰 B A * liftPolySeq 𝒰 B B' :=
      fun A B' hA hB' => liftPolySeq_mul 𝒰 B B A B' hA hB'
    have hne : liftPolySeq 𝒰 (B + B) (fun n => MvPolynomial.pderiv i (P_s n) * Q_s n - P_s n * MvPolynomial.pderiv i (Q_s n)) ≠ 0 := by
      rw [liftPolySeq_sub 𝒰 (B + B) _ _ h1 h2,
        hm _ _ hpi_d hQ_d, hm _ _ hP_d hqi_d,
        liftPolySeq_pderiv 𝒰 B P_s hP_d i, liftPolySeq_pderiv 𝒰 B Q_s hQ_d i, hP_l, hQ_l]
      exact hi
    exact eventually_liftPolySeq_ne_zero 𝒰 _ hdeg hne
  have hor : ∀ {A B : ℕ → Prop}, A ∈ 𝒰 ∨ B ∈ 𝒰 → {n : ℕ | A n ∨ B n} ∈ 𝒰 := by
    intro A B h
    rcases h with hA | hB
    · exact 𝒰.sets_of_superset hA fun _ hn => Or.inl hn
    · exact 𝒰.sets_of_superset hB fun _ hn => Or.inr hn
  refine hor ?_
  by_cases h0 : MvPolynomial.pderiv 0 P * Q - P * MvPolynomial.pderiv 0 Q ≠ 0
  · exact Or.inl (hcase 0 h0)
  · by_cases h1 : MvPolynomial.pderiv 1 P * Q - P * MvPolynomial.pderiv 1 Q ≠ 0
    · exact Or.inr (hcase 1 h1)
    · exfalso
      push Not at h0 h1
      obtain ⟨c, hc⟩ := planeFunc_pderiv_both_zero_eq_C u
        (by rw [hu_eq]; change pderivFunc 0 (ofFrac P Q) = 0; rw [pderivFunc_ofFrac 0 hQ]; unfold ofFrac; rw [h0, toFunc_zero, zero_div])
        (by rw [hu_eq]; change pderivFunc 1 (ofFrac P Q) = 0; rw [pderivFunc_ofFrac 1 hQ]; unfold ofFrac; rw [h1, toFunc_zero, zero_div])
      exact hu_nc c hc
end ChooseRep
section ExactLosDescent
theorem isCurveProjection_descent (𝒰 : Ultrafilter ℕ) {D : ℕ}
    (f : ℕ → PlaneRatMap ℂ) (hf_deg : ∀ n, HasRatDegLe ℂ D (f n))
    (hf_dom : ∀ n, jacobian (f n) ≠ 0)
    (hcp : IsCurveProjection (liftRatMap 𝒰 D f hf_deg) (liftRatMap_dom 𝒰 D f hf_deg hf_dom)) :
    ∃ n : ℕ, IsCurveProjection (f n) (hf_dom n) := by
  obtain ⟨u, P_g, Q_g, hu_nc, hQg, hcp_eq⟩ := hcp
  obtain ⟨P_u, Q_u, hQu, hu_eq, _⟩ := exists_relPrime_frac u
  let B_u : ℕ := max P_u.totalDegree Q_u.totalDegree
  let B_g : ℕ := max P_g.natDegree Q_g.natDegree
  have hPu_d : P_u.totalDegree ≤ B_u := le_max_left _ _
  have hQu_d : Q_u.totalDegree ≤ B_u := le_max_right _ _
  obtain ⟨Pu_seq, hPu_deg, hPu_eq⟩ := exists_liftPolySeq_of_ultra 𝒰 B_u P_u hPu_d
  obtain ⟨Qu_seq, hQu_deg, hQu_eq⟩ := exists_liftPolySeq_of_ultra 𝒰 B_u Q_u hQu_d
  obtain ⟨Pg_seq, hPg_deg, hPg_coeff⟩ := exists_liftUnivar_of_ultra 𝒰 B_g P_g (le_max_left _ _)
  obtain ⟨Qg_seq, hQg_deg, hQg_coeff⟩ := exists_liftUnivar_of_ultra 𝒰 B_g Q_g (le_max_right _ _)
  have hS_Qu : {n : ℕ | Qu_seq n ≠ 0} ∈ 𝒰 :=
    eventually_liftPolySeq_ne_zero 𝒰 Qu_seq hQu_deg (by rw [hQu_eq]; exact hQu)
  have hS_Qg : {n : ℕ | Qg_seq n ≠ 0} ∈ 𝒰 := by
    have hnot : ¬ (∀ i ∈ Finset.range (B_g + 1), UltraField.mk 𝒰 (fun n => (Qg_seq n).coeff i) = 0) := by
      intro hall; apply hQg; ext i
      rw [Polynomial.coeff_zero]
      by_cases hi : i ≤ B_g
      · exact (hQg_coeff i hi).symm.trans (hall i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    push Not at hnot
    obtain ⟨i, _, hi_ne⟩ := hnot
    exact 𝒰.sets_of_superset (UltraField.mk_ne_zero_iff.mp hi_ne) fun n hn h0 => hn (by rw [h0, Polynomial.coeff_zero])
  have hS_nc := eventually_pderiv_ne_zero_of_ultra 𝒰 hu_nc hQu hu_eq hPu_deg hQu_deg hPu_eq hQu_eq
  let p₁ : ℕ → PlanePoly ℂ := fun n => Classical.choose (hf_deg n)
  let q₁ : ℕ → PlanePoly ℂ := fun n => Classical.choose (Classical.choose_spec (hf_deg n))
  let p₂ : ℕ → PlanePoly ℂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_deg n)))
  let q₂ : ℕ → PlanePoly ℂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_deg n))))
  have hq₁_deg : ∀ n, (q₁ n).totalDegree ≤ D := fun n => choose_q1_deg (hf_deg n)
  have hq₂_deg : ∀ n, (q₂ n).totalDegree ≤ D := fun n => choose_q2_deg (hf_deg n)
  let Ph0_inf : PlanePoly (UltraField 𝒰) := liftPolySeq 𝒰 D p₁
  let Qh0_inf : PlanePoly (UltraField 𝒰) := liftPolySeq 𝒰 D q₁
  let Ph1_inf : PlanePoly (UltraField 𝒰) := liftPolySeq 𝒰 D p₂
  let Qh1_inf : PlanePoly (UltraField 𝒰) := liftPolySeq 𝒰 D q₂
  have hQh0_inf : Qh0_inf ≠ 0 := liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D q₁ hq₁_deg (fun n => choose_q1_ne_zero (hf_deg n))
  have hQh1_inf : Qh1_inf ≠ 0 := liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D q₂ hq₂_deg (fun n => choose_q2_ne_zero (hf_deg n))
  have hcross : compPolyNum B_u P_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf *
      homPolyClear B_g Q_g P_u Q_u =
    compPolyNum B_u Q_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf * homPolyClear B_g P_g P_u Q_u ∧
    homPolyClear B_g Q_g P_u Q_u ≠ 0 := by
    have hfn_inf : liftRatMap 𝒰 D f hf_deg = (ofFrac Ph0_inf Qh0_inf, ofFrac Ph1_inf Qh1_inf) :=
      liftRatMap_eq_ofFrac 𝒰 D f hf_deg
    have h2 : ratPullback (liftRatMap 𝒰 D f hf_deg) (liftRatMap_dom 𝒰 D f hf_deg hf_dom) u =
        ofFrac (compPolyNum B_u P_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf) (compPolyDen B_u Qh0_inf Qh1_inf) /
        ofFrac (compPolyNum B_u Q_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf) (compPolyDen B_u Qh0_inf Qh1_inf) := by
      rw [hu_eq]; change ratPullback (liftRatMap 𝒰 D f hf_deg) (liftRatMap_dom 𝒰 D f hf_deg hf_dom) (ofFrac P_u Q_u) = _
      rw [ratPullback_ofFrac (liftRatMap 𝒰 D f hf_deg) (liftRatMap_dom 𝒰 D f hf_deg hf_dom) P_u Q_u hQu,
        hfn_inf,
        aevalRat_ofFrac_eq_compPoly (r₁ := Ph0_inf) (r₂ := Ph1_inf) hPu_d hQh0_inf hQh1_inf,
        aevalRat_ofFrac_eq_compPoly (r₁ := Ph0_inf) (r₂ := Ph1_inf) hQu_d hQh0_inf hQh1_inf]
    have hden_ne : toFunc (compPolyDen B_u Qh0_inf Qh1_inf) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (compPolyDen_ne_zero B_u hQh0_inf hQh1_inf)
    have hLHS_ne : toFunc (compPolyNum B_u Q_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf) ≠ 0 := by
      intro h0
      have h1 := aevalRat_ofFrac_eq_compPoly (r₁ := Ph0_inf) (s₁ := Qh0_inf) (r₂ := Ph1_inf) (s₂ := Qh1_inf) hQu_d hQh0_inf hQh1_inf
      unfold ofFrac at h1; rw [h0, zero_div] at h1
      exact aevalRat_ne_zero_of_jacobian_ne_zero (hfn_inf ▸ liftRatMap_dom 𝒰 D f hf_deg hf_dom) hQu h1
    have hQgF : Polynomial.aeval u Q_g ≠ 0 := by
      intro hz; rw [hz, div_zero] at hcp_eq
      apply hu_nc 0
      have h0 : ratPullback (liftRatMap 𝒰 D f hf_deg) (liftRatMap_dom 𝒰 D f hf_deg hf_dom)
          (toFunc (MvPolynomial.C 0)) = 0 := by
        rw [ratPullback_toFunc, aevalRat_C, map_zero]
      have hinj := ratPullback_injective (liftRatMap_dom 𝒰 D f hf_deg hf_dom)
      exact hinj (hcp_eq.trans h0.symm)
    have hQBF : toFunc Q_u ^ B_g ≠ 0 := pow_ne_zero B_g (toFunc_ne_zero_iff.mpr hQu)
    have hPg : Polynomial.aeval u P_g * toFunc Q_u ^ B_g = toFunc (homPolyClear B_g P_g P_u Q_u) := by
      rw [hu_eq]; exact aeval_frac_mul_pow_eq_homPolyClear (le_max_left _ _ : P_g.natDegree ≤ B_g) hQu
    have hQg' : Polynomial.aeval u Q_g * toFunc Q_u ^ B_g = toFunc (homPolyClear B_g Q_g P_u Q_u) := by
      rw [hu_eq]; exact aeval_frac_mul_pow_eq_homPolyClear (le_max_right _ _ : Q_g.natDegree ≤ B_g) hQu
    have hQB_ne : toFunc (homPolyClear B_g Q_g P_u Q_u) ≠ 0 := by
      rw [← hQg']; exact mul_ne_zero hQgF hQBF
    have hHQ_poly_ne : homPolyClear B_g Q_g P_u Q_u ≠ 0 := fun h0 => hQB_ne (by rw [h0, toFunc_zero])
    have h2' : ratPullback (liftRatMap 𝒰 D f hf_deg) (liftRatMap_dom 𝒰 D f hf_deg hf_dom) u =
        toFunc (compPolyNum B_u P_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf) /
        toFunc (compPolyNum B_u Q_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf) := by
      rw [h2]; unfold ofFrac; exact div_div_div_cancel_right₀ hden_ne _ _
    have hEqF : toFunc (compPolyNum B_u P_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf) /
        toFunc (compPolyNum B_u Q_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf) =
        toFunc (homPolyClear B_g P_g P_u Q_u) / toFunc (homPolyClear B_g Q_g P_u Q_u) := by
      rw [← h2', hcp_eq, ← hPg, ← hQg', mul_div_mul_right _ _ hQBF]
    rw [div_eq_div_iff hLHS_ne hQB_ne] at hEqF
    have hEqF' : toFunc (compPolyNum B_u P_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf) * toFunc (homPolyClear B_g Q_g P_u Q_u) =
        toFunc (compPolyNum B_u Q_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf) * toFunc (homPolyClear B_g P_g P_u Q_u) := by
      rw [mul_comm (toFunc (compPolyNum B_u Q_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf))]; exact hEqF
    have hmul_eq : toFunc (compPolyNum B_u P_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf * homPolyClear B_g Q_g P_u Q_u) =
        toFunc (compPolyNum B_u Q_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf * homPolyClear B_g P_g P_u Q_u) := by
      rw [toFunc_mul, toFunc_mul]; exact hEqF'
    exact ⟨toFunc_injective hmul_eq, hHQ_poly_ne⟩
  have hS_cross : {n : ℕ |
      compPolyNum B_u (Pu_seq n) (p₁ n) (q₁ n) (p₂ n) (q₂ n) * homPolyClear B_g (Qg_seq n) (Pu_seq n) (Qu_seq n) =
      compPolyNum B_u (Qu_seq n) (p₁ n) (q₁ n) (p₂ n) (q₂ n) * homPolyClear B_g (Pg_seq n) (Pu_seq n) (Qu_seq n)} ∈ 𝒰 :=
    eventually_mul_eq_mul 𝒰 (D₁ := 2 * B_u * D) (D₂ := B_g * max B_u B_u)
      (fun n => compPolyNum B_u (Pu_seq n) (p₁ n) (q₁ n) (p₂ n) (q₂ n))
      (fun n => homPolyClear B_g (Qg_seq n) (Pu_seq n) (Qu_seq n))
      (fun n => compPolyNum B_u (Qu_seq n) (p₁ n) (q₁ n) (p₂ n) (q₂ n))
      (fun n => homPolyClear B_g (Pg_seq n) (Pu_seq n) (Qu_seq n))
      (fun n => compPolyNum_totalDegree_le (D₁ := B_u) (D₂ := D) (choose_p1_deg (hf_deg n)) (hq₁_deg n) (choose_p2_deg (hf_deg n)) (hq₂_deg n))
      (fun n => totalDegree_homPolyClear_le B_g B_u B_u _ _ _ (hPu_deg n) (hQu_deg n))
      (fun n => compPolyNum_totalDegree_le (D₁ := B_u) (D₂ := D) (choose_p1_deg (hf_deg n)) (hq₁_deg n) (choose_p2_deg (hf_deg n)) (hq₂_deg n))
      (fun n => totalDegree_homPolyClear_le B_g B_u B_u _ _ _ (hPu_deg n) (hQu_deg n))
      (by
        have hL1 : liftPolySeq 𝒰 (2 * B_u * D) (fun n => compPolyNum B_u (Pu_seq n) (p₁ n) (q₁ n) (p₂ n) (q₂ n)) =
            compPolyNum B_u P_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf :=
          (liftPolySeq_compPolyNum 𝒰 B_u D Pu_seq p₁ q₁ p₂ q₂ hPu_deg (fun n => choose_p1_deg (hf_deg n)) hq₁_deg (fun n => choose_p2_deg (hf_deg n)) hq₂_deg).trans
            (by rw [hPu_eq])
        have hL2 : liftPolySeq 𝒰 (2 * B_u * D) (fun n => compPolyNum B_u (Qu_seq n) (p₁ n) (q₁ n) (p₂ n) (q₂ n)) =
            compPolyNum B_u Q_u Ph0_inf Qh0_inf Ph1_inf Qh1_inf :=
          (liftPolySeq_compPolyNum 𝒰 B_u D Qu_seq p₁ q₁ p₂ q₂ hQu_deg (fun n => choose_p1_deg (hf_deg n)) hq₁_deg (fun n => choose_p2_deg (hf_deg n)) hq₂_deg).trans
            (by rw [hQu_eq])
        have hL3 : liftPolySeq 𝒰 (B_g * max B_u B_u) (fun n => homPolyClear B_g (Qg_seq n) (Pu_seq n) (Qu_seq n)) =
            homPolyClear B_g Q_g P_u Q_u :=
          (liftPolySeq_homPolyClear 𝒰 B_g B_u B_u Qg_seq Pu_seq Qu_seq hPu_deg hQu_deg Q_g hQg_coeff).trans
            (by rw [hPu_eq, hQu_eq])
        have hL4 : liftPolySeq 𝒰 (B_g * max B_u B_u) (fun n => homPolyClear B_g (Pg_seq n) (Pu_seq n) (Qu_seq n)) =
            homPolyClear B_g P_g P_u Q_u :=
          (liftPolySeq_homPolyClear 𝒰 B_g B_u B_u Pg_seq Pu_seq Qu_seq hPu_deg hQu_deg P_g hPg_coeff).trans
            (by rw [hPu_eq, hQu_eq])
        have hmul_eq : liftPolySeq 𝒰 (2 * B_u * D) (fun n => compPolyNum B_u (Pu_seq n) (p₁ n) (q₁ n) (p₂ n) (q₂ n)) *
            liftPolySeq 𝒰 (B_g * max B_u B_u) (fun n => homPolyClear B_g (Qg_seq n) (Pu_seq n) (Qu_seq n)) =
            liftPolySeq 𝒰 (2 * B_u * D) (fun n => compPolyNum B_u (Qu_seq n) (p₁ n) (q₁ n) (p₂ n) (q₂ n)) *
            liftPolySeq 𝒰 (B_g * max B_u B_u) (fun n => homPolyClear B_g (Pg_seq n) (Pu_seq n) (Qu_seq n)) := by
          rw [hL1, hL2, hL3, hL4]; exact hcross.1
        exact hmul_eq)
  have hS_HQ : {n : ℕ | homPolyClear B_g (Qg_seq n) (Pu_seq n) (Qu_seq n) ≠ 0} ∈ 𝒰 :=
    eventually_liftPolySeq_ne_zero 𝒰 (B := B_g * max B_u B_u) _
      (fun n => totalDegree_homPolyClear_le B_g B_u B_u _ _ _ (hPu_deg n) (hQu_deg n))
      (by rw [liftPolySeq_homPolyClear 𝒰 B_g B_u B_u Qg_seq Pu_seq Qu_seq hPu_deg hQu_deg Q_g hQg_coeff,
              hPu_eq, hQu_eq]; exact hcross.2)
  have hinter : {n : ℕ | Qu_seq n ≠ 0} ∩ ({n : ℕ | Qg_seq n ≠ 0} ∩
      ({n : ℕ | homPolyClear B_g (Qg_seq n) (Pu_seq n) (Qu_seq n) ≠ 0} ∩
      ({n : ℕ | MvPolynomial.pderiv 0 (Pu_seq n) * Qu_seq n - Pu_seq n * MvPolynomial.pderiv 0 (Qu_seq n) ≠ 0 ∨
        MvPolynomial.pderiv 1 (Pu_seq n) * Qu_seq n - Pu_seq n * MvPolynomial.pderiv 1 (Qu_seq n) ≠ 0} ∩
      {n : ℕ | compPolyNum B_u (Pu_seq n) (p₁ n) (q₁ n) (p₂ n) (q₂ n) * homPolyClear B_g (Qg_seq n) (Pu_seq n) (Qu_seq n) =
        compPolyNum B_u (Qu_seq n) (p₁ n) (q₁ n) (p₂ n) (q₂ n) * homPolyClear B_g (Pg_seq n) (Pu_seq n) (Qu_seq n)}))) ∈ 𝒰 :=
    𝒰.inter_mem hS_Qu (𝒰.inter_mem hS_Qg (𝒰.inter_mem hS_HQ (𝒰.inter_mem hS_nc hS_cross)))
  obtain ⟨n, hnQ, hnQg, hnHQ, hnnc, hncr⟩ := 𝒰.nonempty_of_mem hinter
  refine ⟨n, toFunc (Pu_seq n) / toFunc (Qu_seq n), Pg_seq n, Qg_seq n, ?_, hnQg, ?_⟩
  · intro c hc
    have hQF : toFunc (Qu_seq n) ≠ 0 := toFunc_ne_zero_iff.mpr hnQ
    have hd0 : pderivFunc 0 (toFunc (Pu_seq n) / toFunc (Qu_seq n)) = 0 := by rw [hc, pderivFunc_const]
    have hd1 : pderivFunc 1 (toFunc (Pu_seq n) / toFunc (Qu_seq n)) = 0 := by rw [hc, pderivFunc_const]
    rw [pderivFunc_div 0 _ _ hQF, pderivFunc_toFunc, pderivFunc_toFunc, div_eq_zero_iff] at hd0
    rw [pderivFunc_div 1 _ _ hQF, pderivFunc_toFunc, pderivFunc_toFunc, div_eq_zero_iff] at hd1
    have hQ2 : toFunc (Qu_seq n) ^ 2 ≠ 0 := pow_ne_zero 2 hQF
    rcases hnnc with hne | hne
    · exact hne (toFunc_injective (by rw [toFunc_sub, toFunc_mul, toFunc_mul, toFunc_zero]; exact hd0.resolve_right hQ2))
    · exact hne (toFunc_injective (by rw [toFunc_sub, toFunc_mul, toFunc_mul, toFunc_zero]; exact hd1.resolve_right hQ2))
  · have hfn_eq : f n = (ofFrac (p₁ n) (q₁ n), ofFrac (p₂ n) (q₂ n)) :=
      Prod.ext (choose_f1 (hf_deg n)) (choose_f2 (hf_deg n))
    have hq₁_n : q₁ n ≠ 0 := choose_q1_ne_zero (hf_deg n)
    have hq₂_n : q₂ n ≠ 0 := choose_q2_ne_zero (hf_deg n)
    have hden_ne : toFunc (compPolyDen B_u (q₁ n) (q₂ n)) ≠ 0 :=
      toFunc_ne_zero_iff.mpr (compPolyDen_ne_zero B_u hq₁_n hq₂_n)
    have hB_n : toFunc (compPolyNum B_u (Qu_seq n) (p₁ n) (q₁ n) (p₂ n) (q₂ n)) ≠ 0 := by
      intro h0
      have h1 := aevalRat_ofFrac_eq_compPoly (r₁ := p₁ n) (r₂ := p₂ n) (hQu_deg n) hq₁_n hq₂_n
      unfold ofFrac at h1; rw [h0, zero_div] at h1
      exact aevalRat_ne_zero_of_jacobian_ne_zero (hfn_eq ▸ hf_dom n) hnQ h1
    have hD_ne : toFunc (homPolyClear B_g (Qg_seq n) (Pu_seq n) (Qu_seq n)) ≠ 0 :=
      toFunc_ne_zero_iff.mpr hnHQ
    have hQB_ne : toFunc (Qu_seq n) ^ B_g ≠ 0 := pow_ne_zero B_g (toFunc_ne_zero_iff.mpr hnQ)
    have hPg_n := aeval_frac_mul_pow_eq_homPolyClear (U := Pu_seq n) (hPg_deg n) hnQ
    have hQg_n := aeval_frac_mul_pow_eq_homPolyClear (U := Pu_seq n) (hQg_deg n) hnQ
    have hrc : ∀ (g₁ g₂ : PlaneRatMap ℂ) (hg₁ : jacobian g₁ ≠ 0) (hg₂ : jacobian g₂ ≠ 0),
        g₁ = g₂ → ratPullback g₁ hg₁ (toFunc (Pu_seq n) / toFunc (Qu_seq n)) =
          ratPullback g₂ hg₂ (toFunc (Pu_seq n) / toFunc (Qu_seq n)) := by rintro g₁ _ hg₁ hg₂ rfl; rfl
    rw [hrc (f n) (ofFrac (p₁ n) (q₁ n), ofFrac (p₂ n) (q₂ n)) _ _ hfn_eq]
    change ratPullback (ofFrac (p₁ n) (q₁ n), ofFrac (p₂ n) (q₂ n)) (hfn_eq ▸ hf_dom n) (ofFrac (Pu_seq n) (Qu_seq n)) = _
    rw [ratPullback_ofFrac (ofFrac (p₁ n) (q₁ n), ofFrac (p₂ n) (q₂ n)) (hfn_eq ▸ hf_dom n) (Pu_seq n) (Qu_seq n) hnQ,
      aevalRat_ofFrac_eq_compPoly (hPu_deg n) hq₁_n hq₂_n,
      aevalRat_ofFrac_eq_compPoly (hQu_deg n) hq₁_n hq₂_n]
    change ofFrac _ _ / ofFrac _ _ = Polynomial.aeval (toFunc (Pu_seq n) / toFunc (Qu_seq n)) (Pg_seq n) /
      Polynomial.aeval (toFunc (Pu_seq n) / toFunc (Qu_seq n)) (Qg_seq n)
    unfold ofFrac
    rw [div_div_div_cancel_right₀ hden_ne]
    have hcrossF := congr_arg toFunc hncr
    simp only [toFunc_mul] at hcrossF
    have hdiv : ∀ {K : Type} [Field K] (A B P_a Q_a qB C D : K),
        B ≠ 0 → D ≠ 0 → qB ≠ 0 → A * D = B * C → P_a * qB = C → Q_a * qB = D → A / B = P_a / Q_a := by
      intro K _ A B P_a Q_a qB C D hB hD hqB hcr hP hQ
      have hQa : Q_a ≠ 0 := fun h0 => hD (by rw [← hQ, h0, zero_mul])
      rw [div_eq_div_iff hB hQa]
      refine mul_right_cancel₀ hqB ?_
      calc A * Q_a * qB = A * (Q_a * qB) := mul_assoc _ _ _
        _ = A * D := by rw [hQ]
        _ = B * C := hcr
        _ = B * (P_a * qB) := by rw [hP]
        _ = P_a * B * qB := by ring
    exact hdiv (K := PlaneFunc ℂ) _ _ _ _ _ _ _ hB_n hD_ne hQB_ne hcrossF hPg_n hQg_n
private lemma eventually_compPolyNum_eq_mul_X (𝒰 : Ultrafilter ℕ) (D_a D_c : ℕ)
    (r s a₁ b₁ a₂ b₂ : ℕ → PlanePoly ℂ) (i : Fin 2)
    (hr : ∀ n, (r n).totalDegree ≤ D_a) (hs : ∀ n, (s n).totalDegree ≤ D_a)
    (ha₁ : ∀ n, (a₁ n).totalDegree ≤ D_c) (hb₁ : ∀ n, (b₁ n).totalDegree ≤ D_c)
    (ha₂ : ∀ n, (a₂ n).totalDegree ≤ D_c) (hb₂ : ∀ n, (b₂ n).totalDegree ≤ D_c)
    (R_inf S_inf A₁ B₁ A₂ B₂ : PlanePoly (UltraField 𝒰))
    (hr_l : liftPolySeq 𝒰 D_a r = R_inf) (hs_l : liftPolySeq 𝒰 D_a s = S_inf)
    (ha₁_l : liftPolySeq 𝒰 D_c a₁ = A₁) (hb₁_l : liftPolySeq 𝒰 D_c b₁ = B₁)
    (ha₂_l : liftPolySeq 𝒰 D_c a₂ = A₂) (hb₂_l : liftPolySeq 𝒰 D_c b₂ = B₂)
    (heq : compPolyNum D_a R_inf A₁ B₁ A₂ B₂ = compPolyNum D_a S_inf A₁ B₁ A₂ B₂ * MvPolynomial.X i) :
    {n : ℕ | compPolyNum D_a (r n) (a₁ n) (b₁ n) (a₂ n) (b₂ n) =
      compPolyNum D_a (s n) (a₁ n) (b₁ n) (a₂ n) (b₂ n) * MvPolynomial.X i} ∈ 𝒰 := by
  have hdeg1 : ∀ n, (compPolyNum D_a (r n) (a₁ n) (b₁ n) (a₂ n) (b₂ n)).totalDegree ≤ 2 * D_a * D_c := fun n =>
    compPolyNum_totalDegree_le (P := r n) (D₁ := D_a) (D₂ := D_c) (ha₁ n) (hb₁ n) (ha₂ n) (hb₂ n)
  have hdeg1s : ∀ n, (compPolyNum D_a (s n) (a₁ n) (b₁ n) (a₂ n) (b₂ n)).totalDegree ≤ 2 * D_a * D_c := fun n =>
    compPolyNum_totalDegree_le (P := s n) (D₁ := D_a) (D₂ := D_c) (ha₁ n) (hb₁ n) (ha₂ n) (hb₂ n)
  have hdeg2 : ∀ n, (compPolyNum D_a (s n) (a₁ n) (b₁ n) (a₂ n) (b₂ n) * MvPolynomial.X i).totalDegree ≤ 2 * D_a * D_c + 1 := fun n => by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]; have := hdeg1s n; omega
  exact 𝒰.sets_of_superset
    (eventually_liftPolySeq_eq_zero 𝒰 (B := 2 * D_a * D_c + 1)
      (fun n => compPolyNum D_a (r n) (a₁ n) (b₁ n) (a₂ n) (b₂ n) -
        compPolyNum D_a (s n) (a₁ n) (b₁ n) (a₂ n) (b₂ n) * MvPolynomial.X i)
      (fun n => (MvPolynomial.totalDegree_sub _ _).trans (max_le ((hdeg1 n).trans (Nat.le_succ _)) (hdeg2 n)))
      (by
        rw [liftPolySeq_sub 𝒰 (2 * D_a * D_c + 1) _ _ (fun n => (hdeg1 n).trans (Nat.le_succ _)) hdeg2,
          liftPolySeq_eq_of_le 𝒰 (Nat.le_succ _) _ hdeg1,
          liftPolySeq_mul 𝒰 (2 * D_a * D_c) 1 _ _ hdeg1s (fun _ => by simp),
          liftPolySeq_X 𝒰 1 le_rfl i,
          liftPolySeq_compPolyNum 𝒰 D_a D_c r a₁ b₁ a₂ b₂ hr ha₁ hb₁ ha₂ hb₂,
          liftPolySeq_compPolyNum 𝒰 D_a D_c s a₁ b₁ a₂ b₂ hs ha₁ hb₁ ha₂ hb₂,
          hr_l, hs_l, ha₁_l, hb₁_l, ha₂_l, hb₂_l, heq, sub_self]))
    fun n hn => sub_eq_zero.mp hn
private lemma coord_eq_of_conj {k : Type*} [Field k] [CharZero k] {Dφ : ℕ}
    {H' : PlaneRatMap k} (hH'_dom : jacobian H' ≠ 0)
    {N₀ M₀ N₁ M₁ Dd Q_TE : PlanePoly k}
    (hH'_eq : H' = (ofFrac N₀ Dd / ofFrac M₀ Dd, ofFrac N₁ Dd / ofFrac M₁ Dd))
    (hM₀_ne : M₀ ≠ 0) (hM₁_ne : M₁ ≠ 0) (hDd : Dd ≠ 0) (hQ_ne : Q_TE ≠ 0)
    (P Q P_TE : PlanePoly k)
    (hP : P.totalDegree ≤ Dφ) (hQ : Q.totalDegree ≤ Dφ) (hQ0 : Q ≠ 0)
    (hS_ne : compPolyNum Dφ Q N₀ M₀ N₁ M₁ ≠ 0)
    (heq : ratPullback H' hH'_dom (ofFrac P Q) = ofFrac P_TE Q_TE) :
    compPolyNum Dφ P N₀ M₀ N₁ M₁ * Q_TE = compPolyNum Dφ Q N₀ M₀ N₁ M₁ * P_TE := by
  have hEeF : toFunc (M₀ ^ Dφ * M₁ ^ Dφ) ≠ 0 :=
    toFunc_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ hM₀_ne) (pow_ne_zero _ hM₁_ne))
  have hQTF : toFunc Q_TE ≠ 0 := toFunc_ne_zero_iff.mpr hQ_ne
  have hSF : toFunc (compPolyNum Dφ Q N₀ M₀ N₁ M₁) ≠ 0 := toFunc_ne_zero_iff.mpr hS_ne
  have hP_m : aevalRat H' P * toFunc (M₀ ^ Dφ * M₁ ^ Dφ) = toFunc (compPolyNum Dφ P N₀ M₀ N₁ M₁) := by
    have hcl := aevalRat_div_ofFrac_mul_den_of_le P N₀ M₀ N₁ M₁ Dd hP hM₀_ne hM₁_ne hDd
    have hrc : ∀ (g₁ g₂ : PlaneRatMap k), g₁ = g₂ → aevalRat g₁ P = aevalRat g₂ P := by rintro g₁ _ rfl; rfl
    rw [hrc H' _ hH'_eq]; exact hcl
  have hQ_m : aevalRat H' Q * toFunc (M₀ ^ Dφ * M₁ ^ Dφ) = toFunc (compPolyNum Dφ Q N₀ M₀ N₁ M₁) := by
    have hcl := aevalRat_div_ofFrac_mul_den_of_le Q N₀ M₀ N₁ M₁ Dd hQ hM₀_ne hM₁_ne hDd
    have hrc : ∀ (g₁ g₂ : PlaneRatMap k), g₁ = g₂ → aevalRat g₁ Q = aevalRat g₂ Q := by rintro g₁ _ rfl; rfl
    rw [hrc H' _ hH'_eq]; exact hcl
  have hH'Q : aevalRat H' Q ≠ 0 := fun hz => hSF (by rw [← hQ_m, hz, zero_mul])
  rw [ratPullback_ofFrac H' hH'_dom P Q hQ0] at heq
  change aevalRat H' P / aevalRat H' Q = toFunc P_TE / toFunc Q_TE at heq
  rw [div_eq_div_iff hH'Q hQTF] at heq
  have hmulF : toFunc (compPolyNum Dφ P N₀ M₀ N₁ M₁ * Q_TE) = toFunc (compPolyNum Dφ Q N₀ M₀ N₁ M₁ * P_TE) := by
    rw [toFunc_mul, toFunc_mul, ← hP_m, ← hQ_m, mul_right_comm, heq, mul_assoc, mul_comm]
  exact toFunc_injective hmulF
private lemma coord_eq_of_conj_rev {k : Type*} [Field k] [CharZero k] {Dφ : ℕ}
    {H' : PlaneRatMap k} (hH'_dom : jacobian H' ≠ 0)
    {N₀ M₀ N₁ M₁ Dd Q_TE : PlanePoly k}
    (hH'_eq : H' = (ofFrac N₀ Dd / ofFrac M₀ Dd, ofFrac N₁ Dd / ofFrac M₁ Dd))
    (hM₀_ne : M₀ ≠ 0) (hM₁_ne : M₁ ≠ 0) (hDd : Dd ≠ 0) (hQ_ne : Q_TE ≠ 0)
    (P Q P_TE : PlanePoly k)
    (hP : P.totalDegree ≤ Dφ) (hQ : Q.totalDegree ≤ Dφ) (hQ0 : Q ≠ 0)
    (hS_ne : compPolyNum Dφ Q N₀ M₀ N₁ M₁ ≠ 0)
    (hcr : compPolyNum Dφ P N₀ M₀ N₁ M₁ * Q_TE = compPolyNum Dφ Q N₀ M₀ N₁ M₁ * P_TE) :
    ratPullback H' hH'_dom (ofFrac P Q) = ofFrac P_TE Q_TE := by
  have hEeF : toFunc (M₀ ^ Dφ * M₁ ^ Dφ) ≠ 0 :=
    toFunc_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ hM₀_ne) (pow_ne_zero _ hM₁_ne))
  have hQTF : toFunc Q_TE ≠ 0 := toFunc_ne_zero_iff.mpr hQ_ne
  have hP_m : aevalRat H' P * toFunc (M₀ ^ Dφ * M₁ ^ Dφ) = toFunc (compPolyNum Dφ P N₀ M₀ N₁ M₁) := by
    have hcl := aevalRat_div_ofFrac_mul_den_of_le P N₀ M₀ N₁ M₁ Dd hP hM₀_ne hM₁_ne hDd
    have hrc : ∀ (g₁ g₂ : PlaneRatMap k), g₁ = g₂ → aevalRat g₁ P = aevalRat g₂ P := by rintro g₁ _ rfl; rfl
    rw [hrc H' _ hH'_eq]; exact hcl
  have hQ_m : aevalRat H' Q * toFunc (M₀ ^ Dφ * M₁ ^ Dφ) = toFunc (compPolyNum Dφ Q N₀ M₀ N₁ M₁) := by
    have hcl := aevalRat_div_ofFrac_mul_den_of_le Q N₀ M₀ N₁ M₁ Dd hQ hM₀_ne hM₁_ne hDd
    have hrc : ∀ (g₁ g₂ : PlaneRatMap k), g₁ = g₂ → aevalRat g₁ Q = aevalRat g₂ Q := by rintro g₁ _ rfl; rfl
    rw [hrc H' _ hH'_eq]; exact hcl
  have hH'Q : aevalRat H' Q ≠ 0 := fun hz => toFunc_ne_zero_iff.mpr hS_ne (by rw [← hQ_m, hz, zero_mul])
  have hcrF := congrArg toFunc hcr
  simp only [toFunc_mul] at hcrF
  rw [ratPullback_ofFrac H' hH'_dom P Q hQ0]
  change aevalRat H' P / aevalRat H' Q = toFunc P_TE / toFunc Q_TE
  rw [div_eq_div_iff hH'Q hQTF]
  refine mul_right_cancel₀ hEeF ?_
  rw [mul_right_comm, hP_m, hcrF, ← hQ_m, mul_comm (aevalRat H' Q * toFunc (M₀ ^ Dφ * M₁ ^ Dφ)), mul_assoc]
private lemma eventually_jacobianNumPoly_ne_zero (𝒰 : Ultrafilter ℕ) {D : ℕ}
    {p₁ q₁ p₂ q₂ : ℕ → PlanePoly ℂ}
    (hp₁ : ∀ n, (p₁ n).totalDegree ≤ D) (hq₁ : ∀ n, (q₁ n).totalDegree ≤ D)
    (hp₂ : ∀ n, (p₂ n).totalDegree ≤ D) (hq₂ : ∀ n, (q₂ n).totalDegree ≤ D)
    (hjac : jacobian (ofFrac (liftPolySeq 𝒰 D p₁) (liftPolySeq 𝒰 D q₁),
      ofFrac (liftPolySeq 𝒰 D p₂) (liftPolySeq 𝒰 D q₂)) ≠ 0) :
    {n : ℕ | jacobianNumPoly (p₁ n) (q₁ n) (p₂ n) (q₂ n) ≠ 0} ∈ 𝒰 := by
  have hq1 : liftPolySeq 𝒰 D q₁ ≠ 0 := fun h0 => hjac (by
    have hz : ofFrac (liftPolySeq 𝒰 D p₁) (liftPolySeq 𝒰 D q₁) = 0 := by rw [ofFrac, h0, toFunc_zero, div_zero]
    unfold jacobian; dsimp only [ratTuple]; rw [hz, pderivFunc_zero, pderivFunc_zero]; ring)
  have hq2 : liftPolySeq 𝒰 D q₂ ≠ 0 := fun h0 => hjac (by
    have hz : ofFrac (liftPolySeq 𝒰 D p₂) (liftPolySeq 𝒰 D q₂) = 0 := by rw [ofFrac, h0, toFunc_zero, div_zero]
    unfold jacobian; dsimp only [ratTuple]; rw [hz, pderivFunc_zero, pderivFunc_zero]; ring)
  refine eventually_liftPolySeq_ne_zero 𝒰 (B := 6 * D) _
    (fun n => jacobianNumPoly_totalDegree_le (hp₁ n) (hq₁ n) (hp₂ n) (hq₂ n)) ?_
  have hl := liftPolySeq_jacobianNumPoly 𝒰 D p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂
  rw [show (6 * D : ℕ) = 4 * D + 2 * D from by ring, hl]
  exact (jacobian_ne_zero_iff_jacobianNumPoly_ne_zero hq1 hq2).mp hjac
private lemma eventually_compPolyNum_ne_zero (𝒰 : Ultrafilter ℕ) {D₁ D₂ : ℕ}
    {r a₁ b₁ a₂ b₂ : ℕ → PlanePoly ℂ}
    (hr : ∀ n, (r n).totalDegree ≤ D₁)
    (ha₁ : ∀ n, (a₁ n).totalDegree ≤ D₂) (hb₁ : ∀ n, (b₁ n).totalDegree ≤ D₂)
    (ha₂ : ∀ n, (a₂ n).totalDegree ≤ D₂) (hb₂ : ∀ n, (b₂ n).totalDegree ≤ D₂)
    (hne : compPolyNum D₁ (liftPolySeq 𝒰 D₁ r) (liftPolySeq 𝒰 D₂ a₁) (liftPolySeq 𝒰 D₂ b₁)
      (liftPolySeq 𝒰 D₂ a₂) (liftPolySeq 𝒰 D₂ b₂) ≠ 0) :
    {n : ℕ | compPolyNum D₁ (r n) (a₁ n) (b₁ n) (a₂ n) (b₂ n) ≠ 0} ∈ 𝒰 :=
  eventually_liftPolySeq_ne_zero 𝒰 _
    (fun n => compPolyNum_totalDegree_le (D₁ := D₁) (D₂ := D₂) (ha₁ n) (hb₁ n) (ha₂ n) (hb₂ n))
    (by rw [liftPolySeq_compPolyNum 𝒰 D₁ D₂ r a₁ b₁ a₂ b₂ hr ha₁ hb₁ ha₂ hb₂]; exact hne)
private lemma eventually_conj_mul_eq (𝒰 : Ultrafilter ℕ) {D_a D_b D_E : ℕ}
    (P_s Q_s B_s P_TE_s : ℕ → PlanePoly ℂ) (N₀_s M₀_s N₁_s M₁_s : ℕ → PlanePoly ℂ)
    (P_inf Q_inf P_TE_inf Q_TE_inf : PlanePoly (UltraField 𝒰))
    (hP_d : ∀ n, (P_s n).totalDegree ≤ D_a) (hQ_d : ∀ n, (Q_s n).totalDegree ≤ D_a)
    (hP_l : liftPolySeq 𝒰 D_a P_s = P_inf) (hQ_l : liftPolySeq 𝒰 D_a Q_s = Q_inf)
    (hB_d : ∀ n, (B_s n).totalDegree ≤ D_E) (hB_l : liftPolySeq 𝒰 D_E B_s = Q_TE_inf)
    (hPTE_d : ∀ n, (P_TE_s n).totalDegree ≤ D_E) (hPTE_l : liftPolySeq 𝒰 D_E P_TE_s = P_TE_inf)
    (hN₀_d : ∀ n, (N₀_s n).totalDegree ≤ D_b) (hM₀_d : ∀ n, (M₀_s n).totalDegree ≤ D_b)
    (hN₁_d : ∀ n, (N₁_s n).totalDegree ≤ D_b) (hM₁_d : ∀ n, (M₁_s n).totalDegree ≤ D_b)
    {N₀ M₀ N₁ M₁ : PlanePoly (UltraField 𝒰)}
    (hN₀_eq : liftPolySeq 𝒰 D_b N₀_s = N₀) (hM₀_eq : liftPolySeq 𝒰 D_b M₀_s = M₀)
    (hN₁_eq : liftPolySeq 𝒰 D_b N₁_s = N₁) (hM₁_eq : liftPolySeq 𝒰 D_b M₁_s = M₁)
    (heq : compPolyNum D_a P_inf N₀ M₀ N₁ M₁ * Q_TE_inf = compPolyNum D_a Q_inf N₀ M₀ N₁ M₁ * P_TE_inf) :
    {n : ℕ | compPolyNum D_a (P_s n) (N₀_s n) (M₀_s n) (N₁_s n) (M₁_s n) * B_s n =
      compPolyNum D_a (Q_s n) (N₀_s n) (M₀_s n) (N₁_s n) (M₁_s n) * P_TE_s n} ∈ 𝒰 :=
  eventually_mul_eq_mul 𝒰 (D₁ := 2 * D_a * D_b) (D₂ := D_E) _ B_s _ P_TE_s
    (fun n => compPolyNum_totalDegree_le (P := P_s n) (D₁ := D_a) (D₂ := D_b) (hN₀_d n) (hM₀_d n) (hN₁_d n) (hM₁_d n))
    hB_d
    (fun n => compPolyNum_totalDegree_le (P := Q_s n) (D₁ := D_a) (D₂ := D_b) (hN₀_d n) (hM₀_d n) (hN₁_d n) (hM₁_d n))
    hPTE_d
    (by rw [liftPolySeq_compPolyNum 𝒰 D_a D_b P_s N₀_s M₀_s N₁_s M₁_s hP_d hN₀_d hM₀_d hN₁_d hM₁_d,
            liftPolySeq_compPolyNum 𝒰 D_a D_b Q_s N₀_s M₀_s N₁_s M₁_s hQ_d hN₀_d hM₀_d hN₁_d hM₁_d,
            hP_l, hQ_l, hN₀_eq, hM₀_eq, hN₁_eq, hM₁_eq, hB_l, hPTE_l]; exact heq)
private structure DescentLiftedSeq (𝒰 : Ultrafilter ℕ) (Dφ Dψ : ℕ) where
  Pφ0_s : ℕ → PlanePoly ℂ
  Qφ0_s : ℕ → PlanePoly ℂ
  Pφ1_s : ℕ → PlanePoly ℂ
  Qφ1_s : ℕ → PlanePoly ℂ
  Pψ0_s : ℕ → PlanePoly ℂ
  Qψ0_s : ℕ → PlanePoly ℂ
  Pψ1_s : ℕ → PlanePoly ℂ
  Qψ1_s : ℕ → PlanePoly ℂ
  hPφ0_d : ∀ n, (Pφ0_s n).totalDegree ≤ Dφ
  hQφ0_d : ∀ n, (Qφ0_s n).totalDegree ≤ Dφ
  hPφ1_d : ∀ n, (Pφ1_s n).totalDegree ≤ Dφ
  hQφ1_d : ∀ n, (Qφ1_s n).totalDegree ≤ Dφ
  hPψ0_d : ∀ n, (Pψ0_s n).totalDegree ≤ Dψ
  hQψ0_d : ∀ n, (Qψ0_s n).totalDegree ≤ Dψ
  hPψ1_d : ∀ n, (Pψ1_s n).totalDegree ≤ Dψ
  hQψ1_d : ∀ n, (Qψ1_s n).totalDegree ≤ Dψ
private structure DescentGoodIdx {𝒰 : Ultrafilter ℕ} (D : ℕ) {Dφ Dψ : ℕ}
    (S_param : Set ℕ) (mkTE : ℕ → PlanePoly ℂ × PlanePoly ℂ × PlanePoly ℂ)
    (p₁ q₁ p₂ q₂ : ℕ → PlanePoly ℂ) (S : DescentLiftedSeq 𝒰 Dφ Dψ) where
  n : ℕ
  hparam : n ∈ S_param
  hTEQ : (mkTE n).2.1 ≠ 0
  hQφ0 : S.Qφ0_s n ≠ 0
  hQφ1 : S.Qφ1_s n ≠ 0
  hQψ0 : S.Qψ0_s n ≠ 0
  hQψ1 : S.Qψ1_s n ≠ 0
  hM0 : compPolyNum D (q₁ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n) ≠ 0
  hM1 : compPolyNum D (q₂ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n) ≠ 0
  hJφ : jacobianNumPoly (S.Pφ0_s n) (S.Qφ0_s n) (S.Pφ1_s n) (S.Qφ1_s n) ≠ 0
  hJψ : jacobianNumPoly (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n) ≠ 0
  hidΨΦ : compPolyNum Dψ (S.Pψ0_s n) (S.Pφ0_s n) (S.Qφ0_s n) (S.Pφ1_s n) (S.Qφ1_s n) =
      compPolyNum Dψ (S.Qψ0_s n) (S.Pφ0_s n) (S.Qφ0_s n) (S.Pφ1_s n) (S.Qφ1_s n) * MvPolynomial.X 0 ∧
    compPolyNum Dψ (S.Qψ0_s n) (S.Pφ0_s n) (S.Qφ0_s n) (S.Pφ1_s n) (S.Qφ1_s n) ≠ 0 ∧
    compPolyNum Dψ (S.Pψ1_s n) (S.Pφ0_s n) (S.Qφ0_s n) (S.Pφ1_s n) (S.Qφ1_s n) =
      compPolyNum Dψ (S.Qψ1_s n) (S.Pφ0_s n) (S.Qφ0_s n) (S.Pφ1_s n) (S.Qφ1_s n) * MvPolynomial.X 1 ∧
    compPolyNum Dψ (S.Qψ1_s n) (S.Pφ0_s n) (S.Qφ0_s n) (S.Pφ1_s n) (S.Qφ1_s n) ≠ 0
  hidΦΨ : compPolyNum Dφ (S.Pφ0_s n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n) =
      compPolyNum Dφ (S.Qφ0_s n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n) * MvPolynomial.X 0 ∧
    compPolyNum Dφ (S.Qφ0_s n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n) ≠ 0 ∧
    compPolyNum Dφ (S.Pφ1_s n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n) =
      compPolyNum Dφ (S.Qφ1_s n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n) * MvPolynomial.X 1 ∧
    compPolyNum Dφ (S.Qφ1_s n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n) ≠ 0
  hnc0 : compPolyNum Dφ (S.Pφ0_s n) (compPolyNum D (p₁ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (q₁ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (p₂ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (q₂ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n)) * (mkTE n).2.1 =
    compPolyNum Dφ (S.Qφ0_s n) (compPolyNum D (p₁ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (q₁ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (p₂ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (q₂ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n)) * (mkTE n).1
  hnc1 : compPolyNum Dφ (S.Pφ1_s n) (compPolyNum D (p₁ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (q₁ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (p₂ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (q₂ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n)) * (mkTE n).2.1 =
    compPolyNum Dφ (S.Qφ1_s n) (compPolyNum D (p₁ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (q₁ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (p₂ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n))
      (compPolyNum D (q₂ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n)) * (mkTE n).2.2

private lemma descent_good_birat_dir (𝒰 : Ultrafilter ℕ) {D_a D_c : ℕ}
    {r₀ s₀ r₁ s₁ a₀ b₀ a₁ b₁ : ℕ → PlanePoly ℂ}
    (hr₀ : ∀ n, (r₀ n).totalDegree ≤ D_a) (hs₀ : ∀ n, (s₀ n).totalDegree ≤ D_a)
    (hr₁ : ∀ n, (r₁ n).totalDegree ≤ D_a) (hs₁ : ∀ n, (s₁ n).totalDegree ≤ D_a)
    (ha₀ : ∀ n, (a₀ n).totalDegree ≤ D_c) (hb₀ : ∀ n, (b₀ n).totalDegree ≤ D_c)
    (ha₁ : ∀ n, (a₁ n).totalDegree ≤ D_c) (hb₁ : ∀ n, (b₁ n).totalDegree ≤ D_c)
    {R₀ S₀ R₁ S₁ A₀ B₀ A₁ B₁ : PlanePoly (UltraField 𝒰)}
    (hr₀_l : liftPolySeq 𝒰 D_a r₀ = R₀) (hs₀_l : liftPolySeq 𝒰 D_a s₀ = S₀)
    (hr₁_l : liftPolySeq 𝒰 D_a r₁ = R₁) (hs₁_l : liftPolySeq 𝒰 D_a s₁ = S₁)
    (ha₀_l : liftPolySeq 𝒰 D_c a₀ = A₀) (hb₀_l : liftPolySeq 𝒰 D_c b₀ = B₀)
    (ha₁_l : liftPolySeq 𝒰 D_c a₁ = A₁) (hb₁_l : liftPolySeq 𝒰 D_c b₁ = B₁)
    (hid : compPolyNum D_a R₀ A₀ B₀ A₁ B₁ = compPolyNum D_a S₀ A₀ B₀ A₁ B₁ * MvPolynomial.X 0 ∧
      compPolyNum D_a S₀ A₀ B₀ A₁ B₁ ≠ 0 ∧
      compPolyNum D_a R₁ A₀ B₀ A₁ B₁ = compPolyNum D_a S₁ A₀ B₀ A₁ B₁ * MvPolynomial.X 1 ∧
      compPolyNum D_a S₁ A₀ B₀ A₁ B₁ ≠ 0) :
    ({n | compPolyNum D_a (r₀ n) (a₀ n) (b₀ n) (a₁ n) (b₁ n) =
          compPolyNum D_a (s₀ n) (a₀ n) (b₀ n) (a₁ n) (b₁ n) * MvPolynomial.X 0} ∩
     {n | compPolyNum D_a (s₀ n) (a₀ n) (b₀ n) (a₁ n) (b₁ n) ≠ 0}) ∩
    ({n | compPolyNum D_a (r₁ n) (a₀ n) (b₀ n) (a₁ n) (b₁ n) =
          compPolyNum D_a (s₁ n) (a₀ n) (b₀ n) (a₁ n) (b₁ n) * MvPolynomial.X 1} ∩
     {n | compPolyNum D_a (s₁ n) (a₀ n) (b₀ n) (a₁ n) (b₁ n) ≠ 0}) ∈ 𝒰 :=
  𝒰.inter_mem
    (𝒰.inter_mem
      (eventually_compPolyNum_eq_mul_X 𝒰 D_a D_c r₀ s₀ a₀ b₀ a₁ b₁ 0 hr₀ hs₀ ha₀ hb₀ ha₁ hb₁
        R₀ S₀ A₀ B₀ A₁ B₁ hr₀_l hs₀_l ha₀_l hb₀_l ha₁_l hb₁_l hid.1)
      (eventually_compPolyNum_ne_zero 𝒰 hs₀ ha₀ hb₀ ha₁ hb₁
        (by rw [hs₀_l, ha₀_l, hb₀_l, ha₁_l, hb₁_l]; exact hid.2.1)))
    (𝒰.inter_mem
      (eventually_compPolyNum_eq_mul_X 𝒰 D_a D_c r₁ s₁ a₀ b₀ a₁ b₁ 1 hr₁ hs₁ ha₀ hb₀ ha₁ hb₁
        R₁ S₁ A₀ B₀ A₁ B₁ hr₁_l hs₁_l ha₀_l hb₀_l ha₁_l hb₁_l hid.2.2.1)
      (eventually_compPolyNum_ne_zero 𝒰 hs₁ ha₀ hb₀ ha₁ hb₁
        (by rw [hs₁_l, ha₀_l, hb₀_l, ha₁_l, hb₁_l]; exact hid.2.2.2)))

private lemma isGroupTranslateEndo_descent_los_sets (𝒰 : Ultrafilter ℕ) {D D_E Dφ Dψ : ℕ}
    (S : DescentLiftedSeq 𝒰 Dφ Dψ) (p₁ q₁ p₂ q₂ : ℕ → PlanePoly ℂ)
    (hp₁_d : ∀ n, (p₁ n).totalDegree ≤ D) (hq₁_d : ∀ n, (q₁ n).totalDegree ≤ D)
    (hp₂_d : ∀ n, (p₂ n).totalDegree ≤ D) (hq₂_d : ∀ n, (q₂ n).totalDegree ≤ D)
    {Φ Ψ : PlaneRatMap (UltraField 𝒰)} {hΦ : jacobian Φ ≠ 0} {hΨ : jacobian Ψ ≠ 0}
    {Pφ0 Qφ0 Pφ1 Qφ1 Pψ0 Qψ0 Pψ1 Qψ1 : PlanePoly (UltraField 𝒰)}
    (hΦ_eq : Φ = (ofFrac Pφ0 Qφ0, ofFrac Pφ1 Qφ1)) (hΨ_eq : Ψ = (ofFrac Pψ0 Qψ0, ofFrac Pψ1 Qψ1))
    (hPφ0_ll : liftPolySeq 𝒰 Dφ S.Pφ0_s = Pφ0) (hQφ0_ll : liftPolySeq 𝒰 Dφ S.Qφ0_s = Qφ0)
    (hPφ1_ll : liftPolySeq 𝒰 Dφ S.Pφ1_s = Pφ1) (hQφ1_ll : liftPolySeq 𝒰 Dφ S.Qφ1_s = Qφ1)
    (hPψ0_ll : liftPolySeq 𝒰 Dψ S.Pψ0_s = Pψ0) (hQψ0_ll : liftPolySeq 𝒰 Dψ S.Qψ0_s = Qψ0)
    (hPψ1_ll : liftPolySeq 𝒰 Dψ S.Pψ1_s = Pψ1) (hQψ1_ll : liftPolySeq 𝒰 Dψ S.Qψ1_s = Qψ1)
    (hQφ0 : Qφ0 ≠ 0) (hQφ1 : Qφ1 ≠ 0) (hQψ0 : Qψ0 ≠ 0) (hQψ1 : Qψ1 ≠ 0)
    {D_b : ℕ} (hD₁_le_Db : 2 * D * Dψ ≤ D_b)
    {N₀ M₀ N₁ M₁ P_TE0 Q_TE P_TE1 : PlanePoly (UltraField 𝒰)}
    (hM₀_ne : M₀ ≠ 0) (hM₁_ne : M₁ ≠ 0) (hQ_ne : Q_TE ≠ 0)
    (S_param : Set ℕ) (hS_param : S_param ∈ 𝒰)
    (mkTE : ℕ → PlanePoly ℂ × PlanePoly ℂ × PlanePoly ℂ)
    (hmk_deg : ∀ n, (mkTE n).1.totalDegree ≤ D_E ∧ (mkTE n).2.1.totalDegree ≤ D_E ∧ (mkTE n).2.2.totalDegree ≤ D_E)
    (hmk_lift : liftPolySeq 𝒰 D_E (fun n => (mkTE n).1) = P_TE0 ∧
      liftPolySeq 𝒰 D_E (fun n => (mkTE n).2.1) = Q_TE ∧
      liftPolySeq 𝒰 D_E (fun n => (mkTE n).2.2) = P_TE1)
    (hN₀_eq : N₀ = compPolyNum D (liftPolySeq 𝒰 D p₁) Pψ0 Qψ0 Pψ1 Qψ1)
    (hM₀_eq : M₀ = compPolyNum D (liftPolySeq 𝒰 D q₁) Pψ0 Qψ0 Pψ1 Qψ1)
    (hN₁_eq : N₁ = compPolyNum D (liftPolySeq 𝒰 D p₂) Pψ0 Qψ0 Pψ1 Qψ1)
    (hM₁_eq : M₁ = compPolyNum D (liftPolySeq 𝒰 D q₂) Pψ0 Qψ0 Pψ1 Qψ1)
    (hΨΦ_id : compPolyNum Dψ Pψ0 Pφ0 Qφ0 Pφ1 Qφ1 = compPolyNum Dψ Qψ0 Pφ0 Qφ0 Pφ1 Qφ1 * MvPolynomial.X 0 ∧
      compPolyNum Dψ Qψ0 Pφ0 Qφ0 Pφ1 Qφ1 ≠ 0 ∧
      compPolyNum Dψ Pψ1 Pφ0 Qφ0 Pφ1 Qφ1 = compPolyNum Dψ Qψ1 Pφ0 Qφ0 Pφ1 Qφ1 * MvPolynomial.X 1 ∧
      compPolyNum Dψ Qψ1 Pφ0 Qφ0 Pφ1 Qφ1 ≠ 0)
    (hΦΨ_id : compPolyNum Dφ Pφ0 Pψ0 Qψ0 Pψ1 Qψ1 = compPolyNum Dφ Qφ0 Pψ0 Qψ0 Pψ1 Qψ1 * MvPolynomial.X 0 ∧
      compPolyNum Dφ Qφ0 Pψ0 Qψ0 Pψ1 Qψ1 ≠ 0 ∧
      compPolyNum Dφ Pφ1 Pψ0 Qψ0 Pψ1 Qψ1 = compPolyNum Dφ Qφ1 Pψ0 Qψ0 Pψ1 Qψ1 * MvPolynomial.X 1 ∧
      compPolyNum Dφ Qφ1 Pψ0 Qψ0 Pψ1 Qψ1 ≠ 0)
    (hconj0 : compPolyNum Dφ Pφ0 N₀ M₀ N₁ M₁ * Q_TE = compPolyNum Dφ Qφ0 N₀ M₀ N₁ M₁ * P_TE0)
    (hconj1 : compPolyNum Dφ Pφ1 N₀ M₀ N₁ M₁ * Q_TE = compPolyNum Dφ Qφ1 N₀ M₀ N₁ M₁ * P_TE1) :
    Nonempty (DescentGoodIdx D S_param mkTE p₁ q₁ p₂ q₂ S) := by
  have hS_nz : ({n | (mkTE n).2.1 ≠ 0} ∩ ({n | S.Qφ0_s n ≠ 0} ∩ ({n | S.Qφ1_s n ≠ 0} ∩
      ({n | S.Qψ0_s n ≠ 0} ∩ {n | S.Qψ1_s n ≠ 0})))) ∈ 𝒰 :=
    𝒰.inter_mem (eventually_liftPolySeq_ne_zero 𝒰 _ (fun n => (hmk_deg n).2.1) (by rw [hmk_lift.2.1]; exact hQ_ne))
    (𝒰.inter_mem (eventually_liftPolySeq_ne_zero 𝒰 S.Qφ0_s S.hQφ0_d (by rw [hQφ0_ll]; exact hQφ0))
    (𝒰.inter_mem (eventually_liftPolySeq_ne_zero 𝒰 S.Qφ1_s S.hQφ1_d (by rw [hQφ1_ll]; exact hQφ1))
    (𝒰.inter_mem (eventually_liftPolySeq_ne_zero 𝒰 S.Qψ0_s S.hQψ0_d (by rw [hQψ0_ll]; exact hQψ0))
      (eventually_liftPolySeq_ne_zero 𝒰 S.Qψ1_s S.hQψ1_d (by rw [hQψ1_ll]; exact hQψ1)))))
  have hS_jac : ({n | jacobianNumPoly (S.Pφ0_s n) (S.Qφ0_s n) (S.Pφ1_s n) (S.Qφ1_s n) ≠ 0} ∩
      {n | jacobianNumPoly (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n) ≠ 0}) ∈ 𝒰 :=
    𝒰.inter_mem
      (eventually_jacobianNumPoly_ne_zero 𝒰 S.hPφ0_d S.hQφ0_d S.hPφ1_d S.hQφ1_d
        (by rw [hPφ0_ll, hQφ0_ll, hPφ1_ll, hQφ1_ll, ← hΦ_eq]; exact hΦ))
      (eventually_jacobianNumPoly_ne_zero 𝒰 S.hPψ0_d S.hQψ0_d S.hPψ1_d S.hQψ1_d
        (by rw [hPψ0_ll, hQψ0_ll, hPψ1_ll, hQψ1_ll, ← hΨ_eq]; exact hΨ))
  have hS_ΨΦ := descent_good_birat_dir 𝒰 S.hPψ0_d S.hQψ0_d S.hPψ1_d S.hQψ1_d S.hPφ0_d S.hQφ0_d S.hPφ1_d S.hQφ1_d
    hPψ0_ll hQψ0_ll hPψ1_ll hQψ1_ll hPφ0_ll hQφ0_ll hPφ1_ll hQφ1_ll hΨΦ_id
  have hS_ΦΨ := descent_good_birat_dir 𝒰 S.hPφ0_d S.hQφ0_d S.hPφ1_d S.hQφ1_d S.hPψ0_d S.hQψ0_d S.hPψ1_d S.hQψ1_d
    hPφ0_ll hQφ0_ll hPφ1_ll hQφ1_ll hPψ0_ll hQψ0_ll hPψ1_ll hQψ1_ll hΦΨ_id
  let N₀_s : ℕ → PlanePoly ℂ := fun n => compPolyNum D (p₁ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n)
  let M₀_s : ℕ → PlanePoly ℂ := fun n => compPolyNum D (q₁ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n)
  let N₁_s : ℕ → PlanePoly ℂ := fun n => compPolyNum D (p₂ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n)
  let M₁_s : ℕ → PlanePoly ℂ := fun n => compPolyNum D (q₂ n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n)
  have hN₀_dl : ∀ n, (N₀_s n).totalDegree ≤ D_b := fun n =>
    (compPolyNum_totalDegree_le (D₁ := D) (D₂ := Dψ) (S.hPψ0_d n) (S.hQψ0_d n) (S.hPψ1_d n) (S.hQψ1_d n)).trans hD₁_le_Db
  have hM₀_dl : ∀ n, (M₀_s n).totalDegree ≤ D_b := fun n =>
    (compPolyNum_totalDegree_le (D₁ := D) (D₂ := Dψ) (S.hPψ0_d n) (S.hQψ0_d n) (S.hPψ1_d n) (S.hQψ1_d n)).trans hD₁_le_Db
  have hN₁_dl : ∀ n, (N₁_s n).totalDegree ≤ D_b := fun n =>
    (compPolyNum_totalDegree_le (D₁ := D) (D₂ := Dψ) (S.hPψ0_d n) (S.hQψ0_d n) (S.hPψ1_d n) (S.hQψ1_d n)).trans hD₁_le_Db
  have hM₁_dl : ∀ n, (M₁_s n).totalDegree ≤ D_b := fun n =>
    (compPolyNum_totalDegree_le (D₁ := D) (D₂ := Dψ) (S.hPψ0_d n) (S.hQψ0_d n) (S.hPψ1_d n) (S.hQψ1_d n)).trans hD₁_le_Db
  have hlift_c : ∀ (r_s : ℕ → PlanePoly ℂ) (hr_d : ∀ n, (r_s n).totalDegree ≤ D) (R : PlanePoly (UltraField 𝒰)),
      R = compPolyNum D (liftPolySeq 𝒰 D r_s) Pψ0 Qψ0 Pψ1 Qψ1 →
      liftPolySeq 𝒰 D_b (fun n => compPolyNum D (r_s n) (S.Pψ0_s n) (S.Qψ0_s n) (S.Pψ1_s n) (S.Qψ1_s n)) = R := fun r_s hr_d R hR => by
    rw [hR, liftPolySeq_eq_of_le 𝒰 hD₁_le_Db _ (fun n => compPolyNum_totalDegree_le (D₁ := D) (D₂ := Dψ) (S.hPψ0_d n) (S.hQψ0_d n) (S.hPψ1_d n) (S.hQψ1_d n)),
      liftPolySeq_compPolyNum 𝒰 D Dψ r_s S.Pψ0_s S.Qψ0_s S.Pψ1_s S.Qψ1_s hr_d S.hPψ0_d S.hQψ0_d S.hPψ1_d S.hQψ1_d,
      hPψ0_ll, hQψ0_ll, hPψ1_ll, hQψ1_ll]
  have hN₀_l := hlift_c p₁ hp₁_d N₀ hN₀_eq; have hM₀_l := hlift_c q₁ hq₁_d M₀ hM₀_eq
  have hN₁_l := hlift_c p₂ hp₂_d N₁ hN₁_eq; have hM₁_l := hlift_c q₂ hq₂_d M₁ hM₁_eq
  have hS_c0 := eventually_conj_mul_eq 𝒰 S.Pφ0_s S.Qφ0_s (fun n => (mkTE n).2.1) (fun n => (mkTE n).1) N₀_s M₀_s N₁_s M₁_s
    Pφ0 Qφ0 P_TE0 Q_TE S.hPφ0_d S.hQφ0_d hPφ0_ll hQφ0_ll (fun n => (hmk_deg n).2.1) hmk_lift.2.1
    (fun n => (hmk_deg n).1) hmk_lift.1 hN₀_dl hM₀_dl hN₁_dl hM₁_dl hN₀_l hM₀_l hN₁_l hM₁_l hconj0
  have hS_c1 := eventually_conj_mul_eq 𝒰 S.Pφ1_s S.Qφ1_s (fun n => (mkTE n).2.1) (fun n => (mkTE n).2.2) N₀_s M₀_s N₁_s M₁_s
    Pφ1 Qφ1 P_TE1 Q_TE S.hPφ1_d S.hQφ1_d hPφ1_ll hQφ1_ll (fun n => (hmk_deg n).2.1) hmk_lift.2.1
    (fun n => (hmk_deg n).2.2) hmk_lift.2.2 hN₀_dl hM₀_dl hN₁_dl hM₁_dl hN₀_l hM₀_l hN₁_l hM₁_l hconj1
  have hS_M : {n | M₀_s n ≠ 0} ∩ {n | M₁_s n ≠ 0} ∈ 𝒰 :=
    𝒰.inter_mem (eventually_liftPolySeq_ne_zero 𝒰 M₀_s hM₀_dl (by rw [hM₀_l]; exact hM₀_ne))
      (eventually_liftPolySeq_ne_zero 𝒰 M₁_s hM₁_dl (by rw [hM₁_l]; exact hM₁_ne))
  obtain ⟨n, hn_param, ⟨hn_TEQ, hnQφ0, hnQφ1, hnQψ0, hnQψ1⟩, ⟨hnJφ, hnJψ⟩,
    ⟨⟨h0ΨΦ, hd0ΨΦ⟩, ⟨h1ΨΦ, hd1ΨΦ⟩⟩, ⟨⟨h0ΦΨ, hd0ΦΨ⟩, ⟨h1ΦΨ, hd1ΦΨ⟩⟩, ⟨hnM0, hnM1⟩, ⟨hnc0, hnc1⟩⟩ :=
    𝒰.nonempty_of_mem (𝒰.inter_mem hS_param (𝒰.inter_mem hS_nz (𝒰.inter_mem hS_jac
      (𝒰.inter_mem hS_ΨΦ (𝒰.inter_mem hS_ΦΨ (𝒰.inter_mem hS_M (𝒰.inter_mem hS_c0 hS_c1)))))))
  exact ⟨⟨n, hn_param, hn_TEQ, hnQφ0, hnQφ1, hnQψ0, hnQψ1, hnM0, hnM1, hnJφ, hnJψ,
    ⟨h0ΨΦ, hd0ΨΦ, h1ΨΦ, hd1ΨΦ⟩, ⟨h0ΦΨ, hd0ΦΨ, h1ΦΨ, hd1ΦΨ⟩, hnc0, hnc1⟩⟩
private lemma aevalRat_congr_map {k : Type*} [Field k] {f₁ f₂ : PlaneRatMap k} (hf : f₁ = f₂) (P : PlanePoly k) :
    aevalRat f₁ P = aevalRat f₂ P := by subst hf; rfl
private lemma descent_good_den_ne_zero {k : Type*} [Field k] [CharZero k] {Dφ : ℕ}
    {H' : PlaneRatMap k} (hH'_dom : jacobian H' ≠ 0)
    {N₀ M₀ N₁ M₁ Dd : PlanePoly k}
    (hH'_eq : H' = (ofFrac N₀ Dd / ofFrac M₀ Dd, ofFrac N₁ Dd / ofFrac M₁ Dd))
    (hM₀ : M₀ ≠ 0) (hM₁ : M₁ ≠ 0) (hDd : Dd ≠ 0)
    (Q_s : PlanePoly k) (hQ_d : Q_s.totalDegree ≤ Dφ) (hQ0 : Q_s ≠ 0) :
    compPolyNum Dφ Q_s N₀ M₀ N₁ M₁ ≠ 0 := fun h0 => by
  have hEeF : toFunc (M₀ ^ Dφ * M₁ ^ Dφ) ≠ 0 :=
    toFunc_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ hM₀) (pow_ne_zero _ hM₁))
  have hcl := aevalRat_div_ofFrac_mul_den_of_le Q_s N₀ M₀ N₁ M₁ Dd hQ_d hM₀ hM₁ hDd
  rw [aevalRat_congr_map hH'_eq.symm, h0, toFunc_zero] at hcl
  exact aevalRat_ne_zero_of_jacobian_ne_zero hH'_dom hQ0 ((mul_eq_zero.mp hcl).resolve_right hEeF)
private lemma ratComp_left_eq {k : Type*} [Field k] [CharZero k] {f₁ f₂ g : PlaneRatMap k}
    (hg : jacobian g ≠ 0) (h : f₁ = f₂) :
    ratComp f₁ g hg = ratComp f₂ g hg := by subst h; rfl
private lemma ratComp_both_eq {k : Type*} [Field k] [CharZero k] {f₁ f₂ g₁ g₂ : PlaneRatMap k}
    (hg₁ : jacobian g₁ ≠ 0) (hg₂ : jacobian g₂ ≠ 0) (hf : f₁ = f₂) (hg : g₁ = g₂) :
    ratComp f₁ g₁ hg₁ = ratComp f₂ g₂ hg₂ := by subst hf; subst hg; rfl
private lemma descent_good_build_conj {Dφ : ℕ} {ty : Group2Type}
    {Φ_n Ψ_n H'_n f_n τ_n : PlaneRatMap ℂ} {E_n : Group2Endo ℂ} {TE : PlanePoly ℂ × PlanePoly ℂ × PlanePoly ℂ}
    (hEty : E_n.ty = ty) (hf_n : jacobian f_n ≠ 0) (hΨ_n : jacobian Ψ_n ≠ 0) (hΦ_n : jacobian Φ_n ≠ 0)
    (hinv_n : IsBirationalInv Φ_n Ψ_n) (hH'_def : H'_n = ratComp f_n Ψ_n hΨ_n)
    {N₀ M₀ N₁ M₁ Dd : PlanePoly ℂ}
    (hH'_eq : H'_n = (ofFrac N₀ Dd / ofFrac M₀ Dd, ofFrac N₁ Dd / ofFrac M₁ Dd))
    (hM₀ : M₀ ≠ 0) (hM₁ : M₁ ≠ 0) (hDd : Dd ≠ 0) (hTEQ : TE.2.1 ≠ 0)
    {Pφ0 Qφ0 Pφ1 Qφ1 : PlanePoly ℂ} (hΦ0 : Φ_n.1 = ofFrac Pφ0 Qφ0) (hΦ1 : Φ_n.2 = ofFrac Pφ1 Qφ1)
    (hPφ0 : Pφ0.totalDegree ≤ Dφ) (hQφ0 : Qφ0.totalDegree ≤ Dφ) (hQφ0_nz : Qφ0 ≠ 0)
    (hPφ1 : Pφ1.totalDegree ≤ Dφ) (hQφ1 : Qφ1.totalDegree ≤ Dφ) (hQφ1_nz : Qφ1 ≠ 0)
    (hnc0 : compPolyNum Dφ Pφ0 N₀ M₀ N₁ M₁ * TE.2.1 = compPolyNum Dφ Qφ0 N₀ M₀ N₁ M₁ * TE.1)
    (hnc1 : compPolyNum Dφ Pφ1 N₀ M₀ N₁ M₁ * TE.2.1 = compPolyNum Dφ Qφ1 N₀ M₀ N₁ M₁ * TE.2.2)
    (hTE : ratComp τ_n E_n.toRatMap E_n.jacobian_ne_zero = (toFunc TE.1 / toFunc TE.2.1, toFunc TE.2.2 / toFunc TE.2.1))
    (hτ_n : IsGroupTranslate ty τ_n) :
    IsGroupTranslateEndo f_n := by
  have hH'_dom : jacobian H'_n ≠ 0 := by rw [hH'_def]; exact jacobian_ratComp_ne_zero hΨ_n hf_n
  have hS0_n := descent_good_den_ne_zero hH'_dom hH'_eq hM₀ hM₁ hDd Qφ0 hQφ0 hQφ0_nz
  have hS1_n := descent_good_den_ne_zero hH'_dom hH'_eq hM₀ hM₁ hDd Qφ1 hQφ1 hQφ1_nz
  have h0 := coord_eq_of_conj_rev (Dφ := Dφ) hH'_dom hH'_eq hM₀ hM₁ hDd hTEQ Pφ0 Qφ0 TE.1 hPφ0 hQφ0 hQφ0_nz hS0_n hnc0
  have h1 := coord_eq_of_conj_rev (Dφ := Dφ) hH'_dom hH'_eq hM₀ hM₁ hDd hTEQ Pφ1 Qφ1 TE.2.2 hPφ1 hQφ1 hQφ1_nz hS1_n hnc1
  have hΦ0' : ratComp Φ_n H'_n hH'_dom =
      (ratPullback H'_n hH'_dom (ofFrac Pφ0 Qφ0), ratPullback H'_n hH'_dom (ofFrac Pφ1 Qφ1)) :=
    Prod.ext (congrArg (ratPullback H'_n hH'_dom) hΦ0) (congrArg (ratPullback H'_n hH'_dom) hΦ1)
  have hΦH'_eq : ratComp Φ_n H'_n hH'_dom = ratComp τ_n E_n.toRatMap E_n.jacobian_ne_zero :=
    hΦ0'.trans ((Prod.ext h0 h1).trans hTE.symm)
  have hstep : ratComp Φ_n (ratComp f_n Ψ_n hΨ_n) (jacobian_ratComp_ne_zero hΨ_n hf_n) =
      ratComp τ_n E_n.toRatMap E_n.jacobian_ne_zero := by
    have hcongr : ∀ {g₁ g₂ : PlaneRatMap ℂ} (hg₁ : jacobian g₁ ≠ 0) (hg₂ : jacobian g₂ ≠ 0),
        g₁ = g₂ → ratComp Φ_n g₁ hg₁ = ratComp Φ_n g₂ hg₂ := by rintro g₁ _ hg₁ hg₂ rfl; rfl
    exact (hcongr _ _ hH'_def).symm.trans hΦH'_eq
  have h1' : ratComp Φ_n f_n hf_n =
      ratComp (ratComp Φ_n f_n hf_n) (ratComp Ψ_n Φ_n hΦ_n) (jacobian_ratComp_ne_zero hΦ_n hΨ_n) :=
    (ratComp_planeId_left (ratComp Φ_n f_n hf_n)).symm.trans
      (ratComp_congr_right (jacobian_ratComp_ne_zero hΦ_n hΨ_n) (jacobian_planeId_ne_zero ℂ) hinv_n.2.2.1).symm
  have h2' : ratComp (ratComp Φ_n f_n hf_n) (ratComp Ψ_n Φ_n hΦ_n) (jacobian_ratComp_ne_zero hΦ_n hΨ_n) =
      ratComp (ratComp Φ_n (ratComp f_n Ψ_n hΨ_n) (jacobian_ratComp_ne_zero hΨ_n hf_n)) Φ_n hΦ_n :=
    (ratComp_assoc (ratComp Φ_n f_n hf_n) Ψ_n Φ_n hΨ_n hΦ_n).symm.trans
      (congrArg (fun x => ratComp x Φ_n hΦ_n) (ratComp_assoc Φ_n f_n Ψ_n hf_n hΨ_n))
  have h3' : ratComp (ratComp Φ_n (ratComp f_n Ψ_n hΨ_n) (jacobian_ratComp_ne_zero hΨ_n hf_n)) Φ_n hΦ_n =
      ratComp (ratComp τ_n E_n.toRatMap E_n.jacobian_ne_zero) Φ_n hΦ_n :=
    congrArg (fun x => ratComp x Φ_n hΦ_n) hstep
  exact ⟨E_n, τ_n, Φ_n, Ψ_n, hEty ▸ hτ_n, hΦ_n, hΨ_n, hf_n, hinv_n, h1'.trans (h2'.trans h3')⟩
private lemma descent_good_reconstruct {𝒰 : Ultrafilter ℕ} {D Dφ Dψ : ℕ} {ty : Group2Type}
    (f : ℕ → PlaneRatMap ℂ) (hf_deg : ∀ n, HasRatDegLe ℂ D (f n)) (hf_dom : ∀ n, jacobian (f n) ≠ 0)
    (S_param : Set ℕ) (mkTE : ℕ → PlanePoly ℂ × PlanePoly ℂ × PlanePoly ℂ)
    (hbuild : ∀ n ∈ S_param, ∃ (E_n : Group2Endo ℂ) (τ_n : PlaneRatMap ℂ),
      E_n.ty = ty ∧ IsGroupTranslate ty τ_n ∧ ratComp τ_n E_n.toRatMap E_n.jacobian_ne_zero =
        (toFunc (mkTE n).1 / toFunc (mkTE n).2.1, toFunc (mkTE n).2.2 / toFunc (mkTE n).2.1))
    {S : DescentLiftedSeq 𝒰 Dφ Dψ} (G : DescentGoodIdx D S_param mkTE
      (fun n => Classical.choose (hf_deg n)) (fun n => Classical.choose (Classical.choose_spec (hf_deg n)))
      (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_deg n))))
      (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_deg n))))) S) :
    IsGroupTranslateEndo (f G.n) := by
  let n := G.n
  obtain ⟨E_n, τ_n, hEty, hτ_n, hTE_n⟩ := hbuild n G.hparam
  let Φ_n : PlaneRatMap ℂ := (ofFrac (S.Pφ0_s n) (S.Qφ0_s n), ofFrac (S.Pφ1_s n) (S.Qφ1_s n))
  let Ψ_n : PlaneRatMap ℂ := (ofFrac (S.Pψ0_s n) (S.Qψ0_s n), ofFrac (S.Pψ1_s n) (S.Qψ1_s n))
  have hΦ_n : jacobian Φ_n ≠ 0 := (jacobian_ne_zero_iff_jacobianNumPoly_ne_zero G.hQφ0 G.hQφ1).mpr G.hJφ
  have hΨ_n : jacobian Ψ_n ≠ 0 := (jacobian_ne_zero_iff_jacobianNumPoly_ne_zero G.hQψ0 G.hQψ1).mpr G.hJψ
  have hinv_n : IsBirationalInv Φ_n Ψ_n :=
    ⟨hΦ_n, hΨ_n,
     ratComp_eq_planeId_of_compPoly_eq (S.hPψ0_d n) (S.hQψ0_d n) G.hQψ0 (S.hPψ1_d n) (S.hQψ1_d n) G.hQψ1 G.hQφ0 G.hQφ1 hΦ_n G.hidΨΦ.1 G.hidΨΦ.2.1 G.hidΨΦ.2.2.1 G.hidΨΦ.2.2.2,
     ratComp_eq_planeId_of_compPoly_eq (S.hPφ0_d n) (S.hQφ0_d n) G.hQφ0 (S.hPφ1_d n) (S.hQφ1_d n) G.hQφ1 G.hQψ0 G.hQψ1 hΨ_n G.hidΦΨ.1 G.hidΦΨ.2.1 G.hidΦΨ.2.2.1 G.hidΦΨ.2.2.2⟩
  have hfn_eq : f n = (ofFrac (Classical.choose (hf_deg n)) (Classical.choose (Classical.choose_spec (hf_deg n))),
      ofFrac (Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_deg n))))
        (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_deg n)))))) :=
    Prod.ext (choose_f1 (hf_deg n)) (choose_f2 (hf_deg n))
  have hH'_eq : ratComp (f n) Ψ_n hΨ_n = _ :=
    (ratComp_left_eq hΨ_n hfn_eq).trans
      (ratComp_ofFrac_pair (choose_p1_deg (hf_deg n)) (choose_q1_deg (hf_deg n)) (choose_q1_ne_zero (hf_deg n))
        (choose_p2_deg (hf_deg n)) (choose_q2_deg (hf_deg n)) (choose_q2_ne_zero (hf_deg n)) G.hQψ0 G.hQψ1 hΨ_n)
  exact descent_good_build_conj hEty (hf_dom n) hΨ_n hΦ_n hinv_n rfl hH'_eq G.hM0 G.hM1
    (compPolyDen_ne_zero D G.hQψ0 G.hQψ1) G.hTEQ rfl rfl (S.hPφ0_d n) (S.hQφ0_d n) G.hQφ0
    (S.hPφ1_d n) (S.hQφ1_d n) G.hQφ1 G.hnc0 G.hnc1 hTE_n hτ_n
private lemma isGroupTranslateEndo_descent_reconstruct (𝒰 : Ultrafilter ℕ) {D D_E : ℕ}
    (f : ℕ → PlaneRatMap ℂ) (hf_deg : ∀ n, HasRatDegLe ℂ D (f n))
    (hf_dom : ∀ n, jacobian (f n) ≠ 0)
    {ty : Group2Type} {Φ Ψ : PlaneRatMap (UltraField 𝒰)}
    {hΦ : jacobian Φ ≠ 0} {hΨ : jacobian Ψ ≠ 0}
    {Pφ0 Qφ0 Pφ1 Qφ1 Pψ0 Qψ0 Pψ1 Qψ1 : PlanePoly (UltraField 𝒰)}
    (hΦ_eq : Φ = (ofFrac Pφ0 Qφ0, ofFrac Pφ1 Qφ1))
    (hΨ_eq : Ψ = (ofFrac Pψ0 Qψ0, ofFrac Pψ1 Qψ1))
    {Dφ Dψ : ℕ}
    (hPφ0_d : Pφ0.totalDegree ≤ Dφ) (hQφ0_d : Qφ0.totalDegree ≤ Dφ) (hQφ0 : Qφ0 ≠ 0)
    (hPφ1_d : Pφ1.totalDegree ≤ Dφ) (hQφ1_d : Qφ1.totalDegree ≤ Dφ) (hQφ1 : Qφ1 ≠ 0)
    (hPψ0_d : Pψ0.totalDegree ≤ Dψ) (hQψ0_d : Qψ0.totalDegree ≤ Dψ) (hQψ0 : Qψ0 ≠ 0)
    (hPψ1_d : Pψ1.totalDegree ≤ Dψ) (hQψ1_d : Qψ1.totalDegree ≤ Dψ) (hQψ1 : Qψ1 ≠ 0)
    {D_b : ℕ} (hD₁_le_Db : 2 * D * Dψ ≤ D_b)
    {N₀ M₀ N₁ M₁ P_TE0 Q_TE P_TE1 : PlanePoly (UltraField 𝒰)}
    (hM₀_ne : M₀ ≠ 0) (hM₁_ne : M₁ ≠ 0) (hQ_ne : Q_TE ≠ 0)
    (S_param : Set ℕ) (hS_param : S_param ∈ 𝒰)
    (mkTE : ℕ → PlanePoly ℂ × PlanePoly ℂ × PlanePoly ℂ)
    (hmk_deg : ∀ n, (mkTE n).1.totalDegree ≤ D_E ∧ (mkTE n).2.1.totalDegree ≤ D_E ∧ (mkTE n).2.2.totalDegree ≤ D_E)
    (hmk_lift : liftPolySeq 𝒰 D_E (fun n => (mkTE n).1) = P_TE0 ∧
      liftPolySeq 𝒰 D_E (fun n => (mkTE n).2.1) = Q_TE ∧
      liftPolySeq 𝒰 D_E (fun n => (mkTE n).2.2) = P_TE1)
    (hbuild : ∀ n ∈ S_param,
      ∃ (E_n : Group2Endo ℂ) (τ_n : PlaneRatMap ℂ),
        E_n.ty = ty ∧ IsGroupTranslate ty τ_n ∧
        ratComp τ_n E_n.toRatMap E_n.jacobian_ne_zero =
          (toFunc (mkTE n).1 / toFunc (mkTE n).2.1, toFunc (mkTE n).2.2 / toFunc (mkTE n).2.1))
    (hN₀_eq : N₀ = compPolyNum D (liftPolySeq 𝒰 D (fun n => Classical.choose (hf_deg n))) Pψ0 Qψ0 Pψ1 Qψ1)
    (hM₀_eq : M₀ = compPolyNum D (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (hf_deg n)))) Pψ0 Qψ0 Pψ1 Qψ1)
    (hN₁_eq : N₁ = compPolyNum D (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_deg n))))) Pψ0 Qψ0 Pψ1 Qψ1)
    (hM₁_eq : M₁ = compPolyNum D (liftPolySeq 𝒰 D (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_deg n)))))) Pψ0 Qψ0 Pψ1 Qψ1)
    (hΨΦ_id : compPolyNum Dψ Pψ0 Pφ0 Qφ0 Pφ1 Qφ1 = compPolyNum Dψ Qψ0 Pφ0 Qφ0 Pφ1 Qφ1 * MvPolynomial.X 0 ∧
      compPolyNum Dψ Qψ0 Pφ0 Qφ0 Pφ1 Qφ1 ≠ 0 ∧
      compPolyNum Dψ Pψ1 Pφ0 Qφ0 Pφ1 Qφ1 = compPolyNum Dψ Qψ1 Pφ0 Qφ0 Pφ1 Qφ1 * MvPolynomial.X 1 ∧
      compPolyNum Dψ Qψ1 Pφ0 Qφ0 Pφ1 Qφ1 ≠ 0)
    (hΦΨ_id : compPolyNum Dφ Pφ0 Pψ0 Qψ0 Pψ1 Qψ1 = compPolyNum Dφ Qφ0 Pψ0 Qψ0 Pψ1 Qψ1 * MvPolynomial.X 0 ∧
      compPolyNum Dφ Qφ0 Pψ0 Qψ0 Pψ1 Qψ1 ≠ 0 ∧
      compPolyNum Dφ Pφ1 Pψ0 Qψ0 Pψ1 Qψ1 = compPolyNum Dφ Qφ1 Pψ0 Qψ0 Pψ1 Qψ1 * MvPolynomial.X 1 ∧
      compPolyNum Dφ Qφ1 Pψ0 Qψ0 Pψ1 Qψ1 ≠ 0)
    (hconj0 : compPolyNum Dφ Pφ0 N₀ M₀ N₁ M₁ * Q_TE = compPolyNum Dφ Qφ0 N₀ M₀ N₁ M₁ * P_TE0)
    (hconj1 : compPolyNum Dφ Pφ1 N₀ M₀ N₁ M₁ * Q_TE = compPolyNum Dφ Qφ1 N₀ M₀ N₁ M₁ * P_TE1) :
    ∃ n : ℕ, IsGroupTranslateEndo (f n) := by
  obtain ⟨Pφ0_s, hPφ0_dl, hPφ0_ll⟩ := exists_liftPolySeq_of_ultra 𝒰 Dφ Pφ0 hPφ0_d
  obtain ⟨Qφ0_s, hQφ0_dl, hQφ0_ll⟩ := exists_liftPolySeq_of_ultra 𝒰 Dφ Qφ0 hQφ0_d
  obtain ⟨Pφ1_s, hPφ1_dl, hPφ1_ll⟩ := exists_liftPolySeq_of_ultra 𝒰 Dφ Pφ1 hPφ1_d
  obtain ⟨Qφ1_s, hQφ1_dl, hQφ1_ll⟩ := exists_liftPolySeq_of_ultra 𝒰 Dφ Qφ1 hQφ1_d
  obtain ⟨Pψ0_s, hPψ0_dl, hPψ0_ll⟩ := exists_liftPolySeq_of_ultra 𝒰 Dψ Pψ0 hPψ0_d
  obtain ⟨Qψ0_s, hQψ0_dl, hQψ0_ll⟩ := exists_liftPolySeq_of_ultra 𝒰 Dψ Qψ0 hQψ0_d
  obtain ⟨Pψ1_s, hPψ1_dl, hPψ1_ll⟩ := exists_liftPolySeq_of_ultra 𝒰 Dψ Pψ1 hPψ1_d
  obtain ⟨Qψ1_s, hQψ1_dl, hQψ1_ll⟩ := exists_liftPolySeq_of_ultra 𝒰 Dψ Qψ1 hQψ1_d
  let S : DescentLiftedSeq 𝒰 Dφ Dψ := ⟨Pφ0_s, Qφ0_s, Pφ1_s, Qφ1_s, Pψ0_s, Qψ0_s, Pψ1_s, Qψ1_s,
    hPφ0_dl, hQφ0_dl, hPφ1_dl, hQφ1_dl, hPψ0_dl, hQψ0_dl, hPψ1_dl, hQψ1_dl⟩
  obtain ⟨G⟩ := isGroupTranslateEndo_descent_los_sets (hΦ := hΦ) (hΨ := hΨ) 𝒰 S
    (fun n => Classical.choose (hf_deg n)) (fun n => Classical.choose (Classical.choose_spec (hf_deg n)))
    (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_deg n))))
    (fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_deg n)))))
    (fun n => choose_p1_deg (hf_deg n)) (fun n => choose_q1_deg (hf_deg n))
    (fun n => choose_p2_deg (hf_deg n)) (fun n => choose_q2_deg (hf_deg n))
    hΦ_eq hΨ_eq hPφ0_ll hQφ0_ll hPφ1_ll hQφ1_ll hPψ0_ll hQψ0_ll hPψ1_ll hQψ1_ll
    hQφ0 hQφ1 hQψ0 hQψ1 hD₁_le_Db hM₀_ne hM₁_ne hQ_ne S_param hS_param mkTE hmk_deg hmk_lift
    hN₀_eq hM₀_eq hN₁_eq hM₁_eq hΨΦ_id hΦΨ_id hconj0 hconj1
  exact ⟨G.n, descent_good_reconstruct (𝒰 := 𝒰) f hf_deg hf_dom S_param mkTE hbuild G⟩
lemma isGroupTranslateEndo_descent_core (𝒰 : Ultrafilter ℕ) {D : ℕ}
    (f : ℕ → PlaneRatMap ℂ) (hf_deg : ∀ n, HasRatDegLe ℂ D (f n))
    (hf_dom : ∀ n, jacobian (f n) ≠ 0)
    {E : Group2Endo (UltraField 𝒰)} {τ Φ Ψ : PlaneRatMap (UltraField 𝒰)}
    {hΦ : jacobian Φ ≠ 0} {hΨ : jacobian Ψ ≠ 0}
    (hΦΨ : IsBirationalInv Φ Ψ)
    (hconj : ratComp Φ (liftRatMap 𝒰 D f hf_deg) (liftRatMap_dom 𝒰 D f hf_deg hf_dom) =
      ratComp (ratComp τ E.toRatMap E.jacobian_ne_zero) Φ hΦ)
    (D_E : ℕ) (P_TE0 Q_TE P_TE1 : PlanePoly (UltraField 𝒰))
    (hQ_ne : Q_TE ≠ 0)
    (hTE_eq : ratComp τ E.toRatMap E.jacobian_ne_zero = (ofFrac P_TE0 Q_TE, ofFrac P_TE1 Q_TE))
    (S_param : Set ℕ) (hS_param : S_param ∈ 𝒰)
    (mkTE : ℕ → PlanePoly ℂ × PlanePoly ℂ × PlanePoly ℂ)
    (hmk_deg : ∀ n, (mkTE n).1.totalDegree ≤ D_E ∧ (mkTE n).2.1.totalDegree ≤ D_E ∧ (mkTE n).2.2.totalDegree ≤ D_E)
    (hmk_lift : liftPolySeq 𝒰 D_E (fun n => (mkTE n).1) = P_TE0 ∧
      liftPolySeq 𝒰 D_E (fun n => (mkTE n).2.1) = Q_TE ∧
      liftPolySeq 𝒰 D_E (fun n => (mkTE n).2.2) = P_TE1)
    (hbuild : ∀ n ∈ S_param,
      ∃ (E_n : Group2Endo ℂ) (τ_n : PlaneRatMap ℂ),
        E_n.ty = E.ty ∧ IsGroupTranslate E.ty τ_n ∧
        ratComp τ_n E_n.toRatMap E_n.jacobian_ne_zero =
          (toFunc (mkTE n).1 / toFunc (mkTE n).2.1, toFunc (mkTE n).2.2 / toFunc (mkTE n).2.1)) :
    ∃ n : ℕ, IsGroupTranslateEndo (f n) := by
  let h_inf : PlaneRatMap (UltraField 𝒰) := liftRatMap 𝒰 D f hf_deg
  have hh_inf : jacobian h_inf ≠ 0 := liftRatMap_dom 𝒰 D f hf_deg hf_dom
  have hΦΨ_id_rat : ratComp Φ Ψ hΨ = planeId (UltraField 𝒰) := hΦΨ.2.2.2
  have hconj' : ratComp Φ (ratComp h_inf Ψ hΨ) (jacobian_ratComp_ne_zero hΨ hh_inf) =
      (ofFrac P_TE0 Q_TE, ofFrac P_TE1 Q_TE) := by
    calc ratComp Φ (ratComp h_inf Ψ hΨ) (jacobian_ratComp_ne_zero hΨ hh_inf)
        = ratComp (ratComp Φ h_inf hh_inf) Ψ hΨ := (ratComp_assoc Φ h_inf Ψ hh_inf hΨ).symm
      _ = ratComp (ratComp (ratComp τ E.toRatMap E.jacobian_ne_zero) Φ hΦ) Ψ hΨ := by rw [hconj]
      _ = ratComp (ratComp τ E.toRatMap E.jacobian_ne_zero) (ratComp Φ Ψ hΨ) (jacobian_ratComp_ne_zero hΨ hΦ) :=
          ratComp_assoc _ Φ Ψ hΦ hΨ
      _ = ratComp (ratComp τ E.toRatMap E.jacobian_ne_zero) (planeId (UltraField 𝒰)) (jacobian_planeId_ne_zero _) :=
          ratComp_congr_right (jacobian_ratComp_ne_zero hΨ hΦ) (jacobian_planeId_ne_zero (UltraField 𝒰)) hΦΨ_id_rat
      _ = ratComp τ E.toRatMap E.jacobian_ne_zero := ratComp_planeId_left _
      _ = (ofFrac P_TE0 Q_TE, ofFrac P_TE1 Q_TE) := hTE_eq
  obtain ⟨Pφ0, Qφ0, hQφ0, hφ0, _⟩ := exists_relPrime_frac Φ.1
  obtain ⟨Pφ1, Qφ1, hQφ1, hφ1, _⟩ := exists_relPrime_frac Φ.2
  obtain ⟨Pψ0, Qψ0, hQψ0, hψ0, _⟩ := exists_relPrime_frac Ψ.1
  obtain ⟨Pψ1, Qψ1, hQψ1, hψ1, _⟩ := exists_relPrime_frac Ψ.2
  let Dφ : ℕ := max (max Pφ0.totalDegree Qφ0.totalDegree) (max Pφ1.totalDegree Qφ1.totalDegree)
  let Dψ : ℕ := max (max Pψ0.totalDegree Qψ0.totalDegree) (max Pψ1.totalDegree Qψ1.totalDegree)
  have hPφ0_d : Pφ0.totalDegree ≤ Dφ := (le_max_left _ _).trans (le_max_left _ _)
  have hQφ0_d : Qφ0.totalDegree ≤ Dφ := (le_max_right _ _).trans (le_max_left _ _)
  have hPφ1_d : Pφ1.totalDegree ≤ Dφ := (le_max_left _ _).trans (le_max_right _ _)
  have hQφ1_d : Qφ1.totalDegree ≤ Dφ := (le_max_right _ _).trans (le_max_right _ _)
  have hPψ0_d : Pψ0.totalDegree ≤ Dψ := (le_max_left _ _).trans (le_max_left _ _)
  have hQψ0_d : Qψ0.totalDegree ≤ Dψ := (le_max_right _ _).trans (le_max_left _ _)
  have hPψ1_d : Pψ1.totalDegree ≤ Dψ := (le_max_left _ _).trans (le_max_right _ _)
  have hQψ1_d : Qψ1.totalDegree ≤ Dψ := (le_max_right _ _).trans (le_max_right _ _)
  have hΦ_eq : Φ = (ofFrac Pφ0 Qφ0, ofFrac Pφ1 Qφ1) := Prod.ext hφ0 hφ1
  have hΨ_eq : Ψ = (ofFrac Pψ0 Qψ0, ofFrac Pψ1 Qψ1) := Prod.ext hψ0 hψ1
  let p₁ : ℕ → PlanePoly ℂ := fun n => Classical.choose (hf_deg n)
  let q₁ : ℕ → PlanePoly ℂ := fun n => Classical.choose (Classical.choose_spec (hf_deg n))
  let p₂ : ℕ → PlanePoly ℂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hf_deg n)))
  let q₂ : ℕ → PlanePoly ℂ := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hf_deg n))))
  have hp₁_d : ∀ n, (p₁ n).totalDegree ≤ D := fun n => choose_p1_deg (hf_deg n)
  have hq₁_d : ∀ n, (q₁ n).totalDegree ≤ D := fun n => choose_q1_deg (hf_deg n)
  have hp₂_d : ∀ n, (p₂ n).totalDegree ≤ D := fun n => choose_p2_deg (hf_deg n)
  have hq₂_d : ∀ n, (q₂ n).totalDegree ≤ D := fun n => choose_q2_deg (hf_deg n)
  let Ph0 : PlanePoly (UltraField 𝒰) := liftPolySeq 𝒰 D p₁
  let Qh0 : PlanePoly (UltraField 𝒰) := liftPolySeq 𝒰 D q₁
  let Ph1 : PlanePoly (UltraField 𝒰) := liftPolySeq 𝒰 D p₂
  let Qh1 : PlanePoly (UltraField 𝒰) := liftPolySeq 𝒰 D q₂
  have hPh0_d : Ph0.totalDegree ≤ D := liftPolySeq_totalDegree_le 𝒰 D p₁ hp₁_d
  have hQh0_d : Qh0.totalDegree ≤ D := liftPolySeq_totalDegree_le 𝒰 D q₁ hq₁_d
  have hPh1_d : Ph1.totalDegree ≤ D := liftPolySeq_totalDegree_le 𝒰 D p₂ hp₂_d
  have hQh1_d : Qh1.totalDegree ≤ D := liftPolySeq_totalDegree_le 𝒰 D q₂ hq₂_d
  have hQh0 : Qh0 ≠ 0 := liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D q₁ hq₁_d (fun n => choose_q1_ne_zero (hf_deg n))
  have hQh1 : Qh1 ≠ 0 := liftPolySeq_ne_zero_of_seq_ne_zero 𝒰 D q₂ hq₂_d (fun n => choose_q2_ne_zero (hf_deg n))
  have hh_eq : h_inf = (ofFrac Ph0 Qh0, ofFrac Ph1 Qh1) := rfl
  let D₁ : ℕ := 2 * D * Dψ
  let N₀ : PlanePoly (UltraField 𝒰) := compPolyNum D Ph0 Pψ0 Qψ0 Pψ1 Qψ1
  let M₀ : PlanePoly (UltraField 𝒰) := compPolyNum D Qh0 Pψ0 Qψ0 Pψ1 Qψ1
  let N₁ : PlanePoly (UltraField 𝒰) := compPolyNum D Ph1 Pψ0 Qψ0 Pψ1 Qψ1
  let M₁ : PlanePoly (UltraField 𝒰) := compPolyNum D Qh1 Pψ0 Qψ0 Pψ1 Qψ1
  let H' : PlaneRatMap (UltraField 𝒰) := ratComp h_inf Ψ hΨ
  have hH'_dom : jacobian H' ≠ 0 := jacobian_ratComp_ne_zero hΨ hh_inf
  have hH'_eq : H' = (ofFrac N₀ (compPolyDen D Qψ0 Qψ1) / ofFrac M₀ (compPolyDen D Qψ0 Qψ1),
      ofFrac N₁ (compPolyDen D Qψ0 Qψ1) / ofFrac M₁ (compPolyDen D Qψ0 Qψ1)) :=
    (ratComp_both_eq hΨ (hΨ_eq ▸ hΨ) hh_eq hΨ_eq).trans
      (ratComp_ofFrac_pair hPh0_d hQh0_d hQh0 hPh1_d hQh1_d hQh1 hQψ0 hQψ1 (hΨ_eq ▸ hΨ))
  have hM₀_ne : M₀ ≠ 0 := fun h0 => by
    have h1 := aevalRat_ofFrac_eq_compPoly (r₁ := Pψ0) (r₂ := Pψ1) hQh0_d hQψ0 hQψ1
    rw [show compPolyNum D Qh0 Pψ0 Qψ0 Pψ1 Qψ1 = 0 from h0] at h1
    exact aevalRat_ne_zero_of_jacobian_ne_zero (hΨ_eq ▸ hΨ) hQh0 (h1.trans (by rw [ofFrac, toFunc_zero, zero_div]))
  have hM₁_ne : M₁ ≠ 0 := fun h0 => by
    have h1 := aevalRat_ofFrac_eq_compPoly (r₁ := Pψ0) (r₂ := Pψ1) hQh1_d hQψ0 hQψ1
    rw [show compPolyNum D Qh1 Pψ0 Qψ0 Pψ1 Qψ1 = 0 from h0] at h1
    exact aevalRat_ne_zero_of_jacobian_ne_zero (hΨ_eq ▸ hΨ) hQh1 (h1.trans (by rw [ofFrac, toFunc_zero, zero_div]))
  let D_b : ℕ := Dφ + D₁
  have hD₁_le_Db : D₁ ≤ D_b := by dsimp only [D_b]; omega
  let R₀ : PlanePoly (UltraField 𝒰) := compPolyNum Dφ Pφ0 N₀ M₀ N₁ M₁
  let S₀ : PlanePoly (UltraField 𝒰) := compPolyNum Dφ Qφ0 N₀ M₀ N₁ M₁
  let R₁ : PlanePoly (UltraField 𝒰) := compPolyNum Dφ Pφ1 N₀ M₀ N₁ M₁
  let S₁ : PlanePoly (UltraField 𝒰) := compPolyNum Dφ Qφ1 N₀ M₀ N₁ M₁
  have hS₀_ne : S₀ ≠ 0 := descent_good_den_ne_zero hH'_dom hH'_eq hM₀_ne hM₁_ne (compPolyDen_ne_zero D hQψ0 hQψ1) Qφ0 hQφ0_d hQφ0
  have hS₁_ne : S₁ ≠ 0 := descent_good_den_ne_zero hH'_dom hH'_eq hM₀_ne hM₁_ne (compPolyDen_ne_zero D hQψ0 hQψ1) Qφ1 hQφ1_d hQφ1
  have hΨΦ_id := compPoly_eq_of_ratComp_eq_id hPψ0_d hQψ0_d hQψ0 hPψ1_d hQψ1_d hQψ1 hQφ0 hQφ1
    (hΦ_eq ▸ hΦ) ((ratComp_both_eq hΦ (hΦ_eq ▸ hΦ) hΨ_eq hΦ_eq).symm.trans hΦΨ.2.2.1)
  have hΦΨ_id := compPoly_eq_of_ratComp_eq_id hPφ0_d hQφ0_d hQφ0 hPφ1_d hQφ1_d hQφ1 hQψ0 hQψ1
    (hΨ_eq ▸ hΨ) ((ratComp_both_eq hΨ (hΨ_eq ▸ hΨ) hΦ_eq hΨ_eq).symm.trans hΦΨ.2.2.2)
  have h0_eq : ratPullback H' hH'_dom (ofFrac Pφ0 Qφ0) = ofFrac P_TE0 Q_TE := by
    change ratPullback H' hH'_dom (toFunc Pφ0 / toFunc Qφ0) = _; rw [← hφ0]; exact (congr_arg Prod.fst hconj').trans rfl
  have h1_eq : ratPullback H' hH'_dom (ofFrac Pφ1 Qφ1) = ofFrac P_TE1 Q_TE := by
    change ratPullback H' hH'_dom (toFunc Pφ1 / toFunc Qφ1) = _; rw [← hφ1]; exact (congr_arg Prod.snd hconj').trans rfl
  have hconj0 : R₀ * Q_TE = S₀ * P_TE0 :=
    coord_eq_of_conj (Dφ := Dφ) hH'_dom hH'_eq hM₀_ne hM₁_ne (compPolyDen_ne_zero D hQψ0 hQψ1) hQ_ne Pφ0 Qφ0 P_TE0 hPφ0_d hQφ0_d hQφ0 hS₀_ne h0_eq
  have hconj1 : R₁ * Q_TE = S₁ * P_TE1 :=
    coord_eq_of_conj (Dφ := Dφ) hH'_dom hH'_eq hM₀_ne hM₁_ne (compPolyDen_ne_zero D hQψ0 hQψ1) hQ_ne Pφ1 Qφ1 P_TE1 hPφ1_d hQφ1_d hQφ1 hS₁_ne h1_eq
  exact isGroupTranslateEndo_descent_reconstruct (ty := E.ty) (hΦ := hΦ) (hΨ := hΨ)
    𝒰 f hf_deg hf_dom hΦ_eq hΨ_eq hPφ0_d hQφ0_d hQφ0 hPφ1_d hQφ1_d hQφ1 hPψ0_d hQψ0_d hQψ0 hPψ1_d hQψ1_d hQψ1
    hD₁_le_Db hM₀_ne hM₁_ne hQ_ne S_param hS_param mkTE hmk_deg hmk_lift hbuild rfl rfl rfl rfl hΨΦ_id hΦΨ_id hconj0 hconj1
end ExactLosDescent
end DML.PlaneModelsCover.FiniteGroupAction
