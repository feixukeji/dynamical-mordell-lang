import BoundedFamilyMain
import OAI.NumberTheory.Transcendence.Geo.QC.LineDuality
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Geo.QC.Push
import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
import OAI.NumberTheory.Transcendence.Geo.ModSh.Sub
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleQC
import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing

noncomputable section

namespace DML.BoundedFamilyMain.P1Vanish

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open TopologicalSpace Order
open scoped Topology Classical nonZeroDivisors
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.BoundedFamily
open ModSh

variable (k : Type) [Field k]

/-- Projective line `ℙ¹_k = Sp k ⨯ PSpace (Fin 2)` over `k`. -/
abbrev P1p : Scheme.{0} := Sp k ⨯ PSpace (Fin 2)
abbrev π1p : P1p k ⟶ Sp k := prod.fst
abbrev O1p : (P1p k).Line := PSpace.relO1 (Sp k) (Fin 2)

private theorem plane1IsIntegral_p : AlgebraicGeometry.IsIntegral (P1p k) :=
  (π1p k).isIntegral_of_smooth

attribute [local instance] plane1IsIntegral_p

/-- `H^1(ℙ¹_k, 𝒪(a)) = 0` for all `a ≥ -1`. -/
theorem H1_P1_O1_vanish (a : ℤ) (ha : -1 ≤ a) :
    Subsingleton (((O1p k ^ a).toMod).H 1) := by
  have : IsProjective (π1p k) := inferInstance
  exact (QC.Plane.twist_cohom k (Fin 2)).vanish a 1
    (fun _ h => by omega) (fun _ h => by
      have hcard : Nat.card (Fin 2) = 2 := Nat.card_fin 2
      rw [hcard]
      push_cast
      linarith)

/-- `H^i(ℙ¹_k, M) = 0` for all `i > 1` and any quasi-coherent `M` on `ℙ¹_k`. -/
theorem Hi_P1_vanish {M : ModSh (P1p k).𝒪} (hM : M.QC) (i : ℤ) (hi : 1 < i) :
    Subsingleton (M.H i) :=
  (QC.Plane.good_qc hM).vanish i (by
    have hcard : Nat.card (Fin 2) = 2 := Nat.card_fin 2
    omega)

/-- `h^0(ℙ¹_k, 𝒪(a)) > 0` for all `a ≥ 0`. -/
theorem H0_P1_O1_pos (a : ℤ) (ha : 0 ≤ a) :
    0 < h0 (π1p k) ((O1p k ^ a).toMod) := by
  have : IsProjective (π1p k) := inferInstance
  have : Module.Finite k (S (π1p k) ((O1p k ^ a).toMod)) :=
    finite_S (π1p k) ((O1p k ^ a).fp)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  have hpow : O1p k ^ (n : ℤ) = O1p k ^ n := by rw [zpow_natCast]
  have hreg1 : (O1p k).Reg (PSpace.relX (Sp k) (0 : Fin 2)) :=
    fun x => PSpace.reg_relX (Sp k) (0 : Fin 2) x
  have hregn : (O1p k ^ n).Reg ((PSpace.relX (Sp k) (0 : Fin 2)) ^ n) :=
    hreg1.pow n
  have hreg : (O1p k ^ (n : ℤ)).Reg ((PSpace.relX (Sp k) (0 : Fin 2)) ^ n) := by
    rwa [hpow]
  let hsec : ((O1p k ^ (n : ℤ)).toMod).Sections :=
    LineBundle.sectionOfReg (O1p k ^ (n : ℤ)) _ hreg
  have hne0 : hsec ≠ 0 := by
    intro h0
    let Φ₀ : 𝔸({ j : Fin 2 // j ≠ (0 : Fin 2) }; Sp k) ⟶ P1p k :=
      PSpace.ofAffine (Sp k) (0 : Fin 2)
    let pt0 : P1p k := Φ₀ (genericPoint _)
    have hpt0_mem : pt0 ∈ PSpace.relChart (Sp k) (0 : Fin 2) := by
      rw [← PSpace.opensRange_ofAffine]
      exact ⟨genericPoint _, rfl⟩
    have hunit0 : IsUnit (PSpace.relX (Sp k) (0 : Fin 2) pt0) :=
      (PSpace.isUnit_relX (Sp k) (0 : Fin 2) pt0).mpr hpt0_mem
    have hval : ((PSpace.relX (Sp k) (0 : Fin 2)) ^ n) pt0 = 0 :=
      congrArg (fun s : ((O1p k ^ (n : ℤ)).toMod).Sections => s pt0 ()) h0
    exact (hunit0.pow n).ne_zero hval
  have : Nontrivial (S (π1p k) ((O1p k ^ (n : ℤ)).toMod)) := ⟨⟨hsec, 0, hne0⟩⟩
  exact Nat.cast_pos.mpr Module.finrank_pos

/-- `H^i(ℙ¹_k, F) = 0` for `i > 0` and `n ≫ 0` (Serre vanishing on `ℙ¹_k`). -/
theorem eventually_Hi_P1_vanish {M : ModSh (P1p k).𝒪} (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, (M.twist (O1p k ^ (n : ℤ))).Acyclic := by
  have : IsProjective (π1p k) := inferInstance
  have hcl : IsClosedImmersion (prod.lift (π1p k) (prod.snd : P1p k ⟶ PSpace (Fin 2))) := by
    have heq : prod.lift (π1p k) (prod.snd : P1p k ⟶ PSpace (Fin 2)) = 𝟙 (P1p k) :=
      prod.lift_fst_snd
    rw [heq]
    exact inferInstanceAs (IsClosedImmersion (𝟙 (P1p k)))
  have hvan := PeriodRelations.Proper.Twists.vanishing_affine (π1p k)
    (prod.snd : P1p k ⟶ PSpace (Fin 2)) hM
  obtain ⟨m, hm⟩ := eventually_atTop.mp hvan
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [zpow_natCast]
  exact hm n hn

/-- Helper: rank-nullity identity from a 4-term exact sequence `0 → A → B → C → D → 0`
of finite-dimensional `k`-vector spaces. -/
lemma finrank_four_exact {A B C D : Type*}
    [AddCommGroup A] [Module k A] [Module.Finite k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B]
    [AddCommGroup C] [Module k C] [Module.Finite k C]
    [AddCommGroup D] [Module k D] [Module.Finite k D]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : C →ₗ[k] D)
    (hf : Function.Injective f) (hfg : Exact f g) (hgh : Exact g h) (hh : Function.Surjective h) :
    (Module.finrank k A : ℤ) - Module.finrank k B + Module.finrank k C - Module.finrank k D = 0 := by
  have h1 : Module.finrank k A = Module.finrank k (LinearMap.range f) :=
    (LinearMap.finrank_range_of_inj hf).symm
  have h2 : Module.finrank k B =
      Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.range g) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker g
    have hker : Module.finrank k (LinearMap.ker g) = Module.finrank k (LinearMap.range f) := by
      rw [hfg.linearMap_ker_eq]
    omega
  have h3 : Module.finrank k C =
      Module.finrank k (LinearMap.range g) + Module.finrank k (LinearMap.range h) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker h
    have hker : Module.finrank k (LinearMap.ker h) = Module.finrank k (LinearMap.range g) := by
      rw [hgh.linearMap_ker_eq]
    omega
  have h4 : Module.finrank k (LinearMap.range h) = Module.finrank k D := by
    rw [LinearMap.range_eq_top.mpr hh, finrank_top]
  omega

/-- Twisting preserves `VBOfRank d`. -/
lemma twist_vbOfRank {M : ModSh (P1p k).𝒪} {d : ℕ} (hM : M.VBOfRank d) (a : ℤ) :
    (M.twist (O1p k ^ a)).VBOfRank d :=
  fun x => (hM x).twist (O1p k ^ a)

/-- Helper: if `Q` is quasi-coherent on `ℙ¹_k` and `Q x` is subsingleton for all `x ∈ U_0`,
then `Subsingleton (Q.H 1)`. -/
lemma subsingleton_H1_of_vanish_on_relChart0 [IsAlgClosed k]
    {Q : ModSh (P1p k).𝒪} (hQ : Q.QC)
    (h0 : ∀ x ∈ PSpace.relChart (Sp k) (0 : Fin 2), Subsingleton (Q x)) :
    Subsingleton (Q.H 1) := by
  let U0 : (P1p k).Opens := PSpace.relChart (Sp k) (0 : Fin 2)
  let U1 : (P1p k).Opens := PSpace.relChart (Sp k) (1 : Fin 2)
  have hU1 : IsAffineOpen U1 := PSpace.isAffineOpen_relChart (Sp k) (1 : Fin 2)
  have hQ_ac_le : ∀ (W : (P1p k).Opens), W ≤ U0 → ∀ i : ℤ,
      Subsingleton (((Q.ab.single 0).openCx W).H i) := by
    intro W hW i
    refine (Q.ab.single 0).cochains_H_zero ((TopSite (P1p k)).yon W) i fun p hp j _ => ?_
    rw [Cx.exact_iff]
    intro x _
    have hsub : Subsingleton (((Q.ab.single 0).stalk p).E j) := by
      refine ⟨fun a b => ?_⟩
      apply Cx.single.ext
      have := h0 p (hW hp.down)
      exact Subsingleton.elim (α := Q p) (Cx.single.val a) (Cx.single.val b)
    refine ⟨0, ?_⟩
    exact @Subsingleton.elim _ hsub _ x
  have hU1_H1 : Subsingleton (((Q.ab.single 0).openCx U1).H 1) :=
    hQ.acyclicOn hU1 1 (by decide)
  have hU0_H1 : Subsingleton (((Q.ab.single 0).openCx U0).H 1) :=
    hQ_ac_le U0 le_rfl 1
  have hU01_H0 : Subsingleton (((Q.ab.single 0).openCx (U0 ⊓ U1)).H 0) :=
    hQ_ac_le (U0 ⊓ U1) inf_le_left 0
  have hsup : Subsingleton (((Q.ab.single 0).openCx (U0 ⊔ U1)).H 1) :=
    CxSh.vanishes_sup (Q.ab.single 0) U0 U1 1 hU0_H1 hU1_H1 (by simpa using hU01_H0)
  have htop : (U0 ⊔ U1) = ⊤ := by
    rw [eq_top_iff, ← PSpace.iSup_relChart (Sp k)]
    exact iSup_le fun i => by fin_cases i <;> [exact le_sup_left; exact le_sup_right]
  rw [htop] at hsup
  exact ((Q.ab.single 0).topRes_qiso 1).1.subsingleton

/-- Helper: `MvPolynomial {j : Fin 2 // j ≠ i} k ≃+* k[X]` sending `X (1-i)` to `X`. -/
private def mvPolyToUnivar (i : Fin 2) :
    MvPolynomial { j : Fin 2 // j ≠ i } k ≃+* Polynomial k :=
  { toFun := MvPolynomial.aeval (R := k) (fun _ : { j : Fin 2 // j ≠ i } => Polynomial.X)
    invFun := Polynomial.aeval (R := k) (MvPolynomial.X ⟨1 - i, by fin_cases i <;> decide⟩)
    left_inv := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p j hp =>
        have hj : j = ⟨1 - i, by fin_cases i <;> decide⟩ := by
          rcases j with ⟨j, hj⟩; fin_cases i <;> fin_cases j
          · exact (hj rfl).elim
          · rfl
          · rfl
          · exact (hj rfl).elim
        rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, hj, Polynomial.aeval_X]
    right_inv := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial n a => simp [Polynomial.aeval_monomial, map_pow, Polynomial.C_mul_X_pow_eq_monomial]
    map_mul' := fun _ _ => map_mul _ _ _
    map_add' := fun _ _ => map_add _ _ _ }

/-- Polynomial ring isomorphism `Γ(ℙ¹_k, relChart 0) ≃+* k[X]` sending `relRatio 0 1` to `X`. -/
private def chart0PolyEquiv :
    Γ(P1p k, PSpace.relChart (Sp k) (0 : Fin 2)) ≃+* Polynomial k :=
  (PSpace.relChartSpecEquiv (CommRingCat.of k) (0 : Fin 2)).symm.trans (mvPolyToUnivar k 0)

private lemma chart0PolyEquiv_relRatio :
    chart0PolyEquiv k (PSpace.relRatio (Sp k) (0 : Fin 2) (1 : Fin 2)) = Polynomial.X := by
  dsimp [chart0PolyEquiv, mvPolyToUnivar]
  rw [← PSpace.relChartSpecEquiv_X (CommRingCat.of k) (0 : Fin 2) ⟨(1 : Fin 2), by decide⟩]
  simp

/-- Polynomial ring isomorphism `Γ(ℙ¹_k, relChart 1) ≃+* k[X]` sending `relRatio 1 0` to `X`. -/
private def chart1PolyEquiv :
    Γ(P1p k, PSpace.relChart (Sp k) (1 : Fin 2)) ≃+* Polynomial k :=
  (PSpace.relChartSpecEquiv (CommRingCat.of k) (1 : Fin 2)).symm.trans (mvPolyToUnivar k 1)

private lemma chart1PolyEquiv_relRatio :
    chart1PolyEquiv k (PSpace.relRatio (Sp k) (1 : Fin 2) (0 : Fin 2)) = Polynomial.X := by
  dsimp [chart1PolyEquiv, mvPolyToUnivar]
  rw [← PSpace.relChartSpecEquiv_X (CommRingCat.of k) (1 : Fin 2) ⟨(0 : Fin 2), by decide⟩]
  simp

/-- Polynomial ring isomorphism `Γ(ℙ¹_k, relChart i) ≃+* k[X]` for either chart `i : Fin 2`. -/
private def chartPolyEquiv (i : Fin 2) :
    Γ(P1p k, PSpace.relChart (Sp k) i) ≃+* Polynomial k :=
  match i with
  | ⟨0, _⟩ => chart0PolyEquiv k
  | ⟨1, _⟩ => chart1PolyEquiv k

/-- Helper: for a localization of `k[X]` at a prime ideal `P`, any two nonzero elements are
comparable under divisibility (`a ∣ b ∨ b ∣ a`). -/
private lemma poly_loc_dvd_or_dvd [IsAlgClosed k] (P : Ideal (Polynomial k)) [hP : P.IsPrime]
    (a b : Localization.AtPrime P) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∣ b ∨ b ∣ a := by
  by_cases hPbot : P = ⊥
  · left
    have hunit : IsUnit a := by
      obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
      have hx0 : x ≠ 0 := fun h => ha (by simp [h])
      have hxP : x ∈ P.primeCompl := by
        change x ∉ P
        rw [hPbot]
        exact hx0
      let xP : P.primeCompl := ⟨x, hxP⟩
      refine isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' _ s.1 xP, ?_⟩
      dsimp only
      apply mul_right_cancel₀ (IsLocalization.map_units (Localization.AtPrime P) xP).ne_zero
      have h1 : IsLocalization.mk' (Localization.AtPrime P) x s *
          algebraMap (Polynomial k) (Localization.AtPrime P) s.1 =
          algebraMap (Polynomial k) (Localization.AtPrime P) x :=
        IsLocalization.mk'_spec (Localization.AtPrime P) x s
      have h2 : IsLocalization.mk' (Localization.AtPrime P) s.1 xP *
          algebraMap (Polynomial k) (Localization.AtPrime P) xP.1 =
          algebraMap (Polynomial k) (Localization.AtPrime P) s.1 :=
        IsLocalization.mk'_spec (Localization.AtPrime P) s.1 xP
      rw [mul_assoc, h2, h1]
      simp [xP]
    exact hunit.dvd
  · classical
    obtain ⟨f₀, hf₀P, hf₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPbot
    have hex : ∃ n : ℕ, ∃ f ∈ P, f ≠ 0 ∧ f.natDegree = n := ⟨f₀.natDegree, f₀, hf₀P, hf₀0, rfl⟩
    let n₀ := Nat.find hex
    obtain ⟨fm, hfmP, hfm0, hfm_deg⟩ := Nat.find_spec hex
    have hfmd : fm.degree ≠ 0 := by
      intro hd
      rw [Polynomial.degree_eq_natDegree hfm0, hfm_deg] at hd
      have hn0 : n₀ = 0 := by exact_mod_cast hd
      have hnc : fm.natDegree = 0 := hfm_deg.trans hn0
      have hfm_eq : fm = Polynomial.C (fm.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnc
      have hc0 : fm.coeff 0 ≠ 0 := fun h => hfm0 (by rw [hfm_eq, h, map_zero])
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P (hfm_eq ▸ hfmP)
        (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc0)))
    obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root fm (by
      intro hdeg
      have hnc : fm.natDegree = 0 := by
        by_contra hne
        exact hne (Nat.cast_eq_zero.mp ((Polynomial.degree_eq_natDegree hfm0).symm.trans hdeg))
      exact hfmd (by rw [Polynomial.degree_eq_natDegree hfm0, hnc]; simp))
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hα_root
    have hXα_mem : Polynomial.X - Polynomial.C α ∈ P := by
      have hmulP : (Polynomial.X - Polynomial.C α) * q ∈ P := hq ▸ hfmP
      rcases hP.mem_or_mem hmulP with h1 | h2
      · exact h1
      · exfalso
        have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; exact hfm0 hq
        have hdeg_lt : q.natDegree < n₀ := by
          dsimp [n₀]
          rw [← hfm_deg, hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hq0,
            Polynomial.natDegree_X_sub_C]
          omega
        exact Nat.find_min hex hdeg_lt ⟨q, h2, hq0, rfl⟩
    have hP_eq : P = Ideal.span {Polynomial.X - Polynomial.C α} := by
      have hirr : Irreducible (Polynomial.X - Polynomial.C α) := Polynomial.irreducible_X_sub_C α
      have hmax : (Ideal.span {Polynomial.X - Polynomial.C α}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hirr
      have hle : Ideal.span {Polynomial.X - Polynomial.C α} ≤ P :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hXα_mem)
      exact (hmax.eq_of_le hP.ne_top hle).symm
    have hpow_decomp : ∀ (d : ℕ) (x : Polynomial k), x ≠ 0 → x.natDegree ≤ d →
        ∃ (n : ℕ) (q : Polynomial k), x = (Polynomial.X - Polynomial.C α) ^ n * q ∧ q.eval α ≠ 0 := by
      intro d
      induction d with
      | zero =>
        intro x hx0 hdeg
        have hnc : x.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
        refine ⟨0, x, by simp, ?_⟩
        intro h0
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
        have hq0 : q ≠ 0 := fun h => hx0 (by rw [hq, h, mul_zero])
        have h1 := congrArg Polynomial.natDegree hq
        rw [hnc, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hq0,
          Polynomial.natDegree_X_sub_C] at h1
        omega
      | succ d ih =>
        intro x hx0 hdeg
        by_cases h0 : x.eval α = 0
        · obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
          have hq0 : q ≠ 0 := fun h => hx0 (by rw [hq, h, mul_zero])
          have hdeg_lt : q.natDegree ≤ d := by
            have h1 := congrArg Polynomial.natDegree hq
            rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hq0,
              Polynomial.natDegree_X_sub_C] at h1
            omega
          obtain ⟨n, q', hq', hq'α⟩ := ih q hq0 hdeg_lt
          refine ⟨n + 1, q', ?_, hq'α⟩
          rw [hq, hq', pow_succ]; ring
        · exact ⟨0, x, by simp, h0⟩
    have hdecomp : ∀ z : Localization.AtPrime P, z ≠ 0 →
        ∃ (n : ℕ) (u : (Localization.AtPrime P)ˣ),
          z = u * (algebraMap (Polynomial k) (Localization.AtPrime P) (Polynomial.X - Polynomial.C α)) ^ n := by
      intro z hz
      obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
      have hx0 : x ≠ 0 := fun h => hz (by simp [h])
      obtain ⟨n, q, hq, hqα⟩ := hpow_decomp x.natDegree x hx0 le_rfl
      have hqP : q ∈ P.primeCompl := fun hqP => by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hP_eq ▸ hqP)
        have h0 : q.eval α = 0 := by
          rw [hr, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            sub_self, zero_mul]
        exact hqα h0
      have hq_unit : IsUnit (algebraMap (Polynomial k) (Localization.AtPrime P) q) := by
        refine isUnit_iff_exists_inv.mpr
          ⟨IsLocalization.mk' (Localization.AtPrime P) 1 ⟨q, hqP⟩, ?_⟩
        have h1 : algebraMap (Polynomial k) (Localization.AtPrime P) q =
            IsLocalization.mk' (Localization.AtPrime P) q (1 : P.primeCompl) := by
          have hspec := IsLocalization.mk'_spec (Localization.AtPrime P) q (1 : P.primeCompl)
          rw [OneMemClass.coe_one, map_one, mul_one] at hspec
          exact hspec.symm
        have h2 := IsLocalization.mk'_spec (Localization.AtPrime P) (1 : Polynomial k) ⟨q, hqP⟩
        have h2' : IsLocalization.mk' (Localization.AtPrime P) 1 ⟨q, hqP⟩ *
            algebraMap (Polynomial k) (Localization.AtPrime P) q = 1 := by
          exact h2.trans (by simp)
        rw [mul_comm, h2']
      let u : (Localization.AtPrime P)ˣ := hq_unit.unit *
        (IsLocalization.map_units (Localization.AtPrime P) s).unit⁻¹
      refine ⟨n, u, ?_⟩
      apply mul_right_cancel₀ (IsLocalization.map_units (Localization.AtPrime P) s).unit.ne_zero
      set su : (Localization.AtPrime P)ˣ := (IsLocalization.map_units (Localization.AtPrime P) s).unit
      have hring :
          ((hq_unit.unit : Localization.AtPrime P) * (su⁻¹ : (Localization.AtPrime P)ˣ) *
            (algebraMap (Polynomial k) (Localization.AtPrime P) (Polynomial.X - Polynomial.C α)) ^ n) *
            (su : Localization.AtPrime P) =
          (hq_unit.unit : Localization.AtPrime P) *
            (algebraMap (Polynomial k) (Localization.AtPrime P) (Polynomial.X - Polynomial.C α)) ^ n := by
        rw [mul_assoc ((hq_unit.unit : Localization.AtPrime P) * (su⁻¹ : (Localization.AtPrime P)ˣ)),
          mul_assoc ((hq_unit.unit : Localization.AtPrime P))]
        congr 1
        have hsu_inv : ((su⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) *
            (su : Localization.AtPrime P) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        conv_rhs =>
          rw [← one_mul ((algebraMap (Polynomial k) (Localization.AtPrime P) (Polynomial.X - Polynomial.C α)) ^ n), ← hsu_inv]
        rw [mul_assoc ((su⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P),
          mul_comm (su : Localization.AtPrime P)]
      symm
      dsimp only [u]
      rw [Units.val_mul]
      change ((hq_unit.unit : Localization.AtPrime P) * (su⁻¹ : (Localization.AtPrime P)ˣ) *
            (algebraMap (Polynomial k) (Localization.AtPrime P) (Polynomial.X - Polynomial.C α)) ^ n) *
            (su : Localization.AtPrime P) = _
      rw [hring]
      change algebraMap (Polynomial k) (Localization.AtPrime P) q *
          (algebraMap (Polynomial k) (Localization.AtPrime P) (Polynomial.X - Polynomial.C α)) ^ n =
        IsLocalization.mk' (Localization.AtPrime P) x s *
          algebraMap (Polynomial k) (Localization.AtPrime P) s.1
      rw [← map_pow, ← map_mul, mul_comm, ← hq]
      exact (IsLocalization.mk'_spec (Localization.AtPrime P) x s).symm
    obtain ⟨na, ua, rfl⟩ := hdecomp a ha
    obtain ⟨nb, ub, rfl⟩ := hdecomp b hb
    rcases le_total na nb with hle | hle
    · left
      refine ⟨(ub : Localization.AtPrime P) * (ua⁻¹ : (Localization.AtPrime P)ˣ) *
          (algebraMap (Polynomial k) (Localization.AtPrime P) (Polynomial.X - Polynomial.C α)) ^ (nb - na), ?_⟩
      symm
      calc ((ua : Localization.AtPrime P) * (algebraMap (Polynomial k) _ (Polynomial.X - Polynomial.C α)) ^ na) *
            ((ub : Localization.AtPrime P) * (ua⁻¹ : (Localization.AtPrime P)ˣ) *
              (algebraMap (Polynomial k) _ (Polynomial.X - Polynomial.C α)) ^ (nb - na))
          = ((ua : Localization.AtPrime P) * (ua⁻¹ : (Localization.AtPrime P)ˣ)) *
            ((algebraMap (Polynomial k) _ (Polynomial.X - Polynomial.C α)) ^ na *
              (algebraMap (Polynomial k) _ (Polynomial.X - Polynomial.C α)) ^ (nb - na)) *
            (ub : Localization.AtPrime P) := by ring
        _ = (ub : Localization.AtPrime P) *
            (algebraMap (Polynomial k) _ (Polynomial.X - Polynomial.C α)) ^ nb := by
          rw [Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_cancel' hle, mul_comm]
    · right
      refine ⟨(ua : Localization.AtPrime P) * (ub⁻¹ : (Localization.AtPrime P)ˣ) *
          (algebraMap (Polynomial k) (Localization.AtPrime P) (Polynomial.X - Polynomial.C α)) ^ (na - nb), ?_⟩
      symm
      calc ((ub : Localization.AtPrime P) * (algebraMap (Polynomial k) _ (Polynomial.X - Polynomial.C α)) ^ nb) *
            ((ua : Localization.AtPrime P) * (ub⁻¹ : (Localization.AtPrime P)ˣ) *
              (algebraMap (Polynomial k) _ (Polynomial.X - Polynomial.C α)) ^ (na - nb))
          = ((ub : Localization.AtPrime P) * (ub⁻¹ : (Localization.AtPrime P)ˣ)) *
            ((algebraMap (Polynomial k) _ (Polynomial.X - Polynomial.C α)) ^ nb *
              (algebraMap (Polynomial k) _ (Polynomial.X - Polynomial.C α)) ^ (na - nb)) *
            (ua : Localization.AtPrime P) := by ring
        _ = (ua : Localization.AtPrime P) *
            (algebraMap (Polynomial k) _ (Polynomial.X - Polynomial.C α)) ^ na := by
          rw [Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_cancel' hle, mul_comm]

/-- Helper: transfer `poly_loc_dvd_or_dvd` across a ring equivalence `R ≃+* Polynomial k` and
localization isomorphism `IsLocalization P.primeCompl S`. -/
private lemma loc_poly_dvd_or_dvd_of_equiv [IsAlgClosed k]
    {R S : Type*} [CommRing R] [CommRing S]
    (e : Polynomial k ≃+* R) (P : Ideal R) [P.IsPrime]
    [Algebra R S] [IsLocalization P.primeCompl S]
    (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∣ b ∨ b ∣ a := by
  let Q : Ideal (Polynomial k) := P.comap e.toRingHom
  have hQ : Q.IsPrime := Ideal.comap_isPrime e.toRingHom P
  let : Algebra (Polynomial k) S := ((algebraMap R S).comp e.toRingHom).toAlgebra
  have hmap : Q.primeCompl.map e = P.primeCompl := by
    ext r
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Q, Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hr; exact ⟨e.symm r, by simpa using hr, e.apply_symm_apply r⟩
  have hlocQ : IsLocalization Q.primeCompl S :=
    { map_units := fun ⟨y, hy_mem⟩ => by
        have hy : e y ∈ P.primeCompl := hmap ▸ ⟨y, hy_mem, rfl⟩
        have hu := IsLocalization.map_units (M := P.primeCompl) (S := S) ⟨e y, hy⟩
        have hval : algebraMap (Polynomial k) S y = algebraMap R S (e y) := rfl
        rw [hval]; exact hu
      surj := fun z => by
        obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (M := P.primeCompl) (S := S) z
        refine ⟨(e.symm r, ⟨e.symm s.1, ?_⟩), ?_⟩
        · change e (e.symm s.1) ∈ P.primeCompl
          simp [s.2]
        · change z * algebraMap R S (e (e.symm s.1)) = algebraMap R S (e (e.symm r))
          simp [hs]
      exists_of_eq := fun {x y} hxy => by
        have hxy' : algebraMap R S (e x) = algebraMap R S (e y) := hxy
        obtain ⟨c, hxc⟩ :=
          (IsLocalization.eq_iff_exists P.primeCompl (S := S)).mp hxy'
        refine ⟨⟨e.symm c.1, ?_⟩, e.injective ?_⟩
        · change e (e.symm c.1) ∈ P.primeCompl
          simp [c.2]
        · simp [hxc] }
  let φ : S ≃+* Localization.AtPrime Q :=
    (IsLocalization.algEquiv Q.primeCompl S (Localization.AtPrime Q)).toRingEquiv
  have hφa : φ a ≠ 0 := fun h => ha (φ.injective (h.trans (map_zero φ).symm))
  have hφb : φ b ≠ 0 := fun h => hb (φ.injective (h.trans (map_zero φ).symm))
  rcases poly_loc_dvd_or_dvd k Q (φ a) (φ b) hφa hφb with ⟨c, hc⟩ | ⟨c, hc⟩
  · left; exact ⟨φ.symm c, φ.injective (by rw [map_mul, hc, φ.apply_symm_apply])⟩
  · right; exact ⟨φ.symm c, φ.injective (by rw [map_mul, hc, φ.apply_symm_apply])⟩

/-- Every stalk of `ℙ¹_k` over an algebraically closed field `k` has the valuation property:
any two nonzero elements are comparable under divisibility. -/
theorem valuation_stalk_P1 [IsAlgClosed k] (x : P1p k)
    (a b : (P1p k).𝒪.stalk x) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∣ b ∨ b ∣ a := by
  obtain ⟨i, hi⟩ := PSpace.exists_mem_relChart (Sp k) x
  have hloc : ∀ (U : (P1p k).Opens) (e : Γ(P1p k, U) ≃+* Polynomial k),
      IsAffineOpen U → x ∈ U → a ∣ b ∨ b ∣ a := by
    intro U e hU hxU
    let e' : Γ(P1p k, U) ≃+* (P1p k).𝒪.Sec U := (P1p k).secEquiv U
    let P : Ideal Γ(P1p k, U) := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
    have : P.IsPrime := (hU.primeIdealOf ⟨x, hxU⟩).isPrime
    let : Algebra Γ(P1p k, U) ((P1p k).𝒪.stalk x) :=
      (((P1p k).𝒪.germ U x ⟨hxU⟩).comp e'.toRingHom).toAlgebra
    have hloc0 : IsLocalization P.primeCompl ((P1p k).𝒪.stalk x) :=
      hU.isLocalization_stalk ⟨x, hxU⟩
    exact loc_poly_dvd_or_dvd_of_equiv k e.symm P a b ha hb
  fin_cases i
  · exact hloc _ (chart0PolyEquiv k)
      (PSpace.isAffineOpen_relChart (Sp k) (0 : Fin 2)) hi
  · exact hloc _ (chart1PolyEquiv k)
      (PSpace.isAffineOpen_relChart (Sp k) (1 : Fin 2)) hi

/-- For any closed point `x : ℙ¹_k` over an algebraically closed field `k`, there exists a
global section `ℓ` of `𝒪_{ℙ¹}(1)` whose underlying regular function vanishes ONLY at `x`
and generates the maximal ideal of `𝒪_{ℙ¹, x}`. -/
theorem exists_closed_hyperplane_P1 [IsAlgClosed k] (x : P1p k)
    (hx : IsClosed ({x} : Set (P1p k))) :
    ∃ ℓ : (O1p k).toMod.Sections,
      let r : (P1p k).𝒪.Raw := fun y => ℓ.app y ()
      (O1p k).Reg r ∧
      r x ∈ IsLocalRing.maximalIdeal ((P1p k).Os x) ∧
      Ideal.span ({r x} : Set ((P1p k).Os x)) =
        IsLocalRing.maximalIdeal ((P1p k).Os x) ∧
      ∀ y : P1p k, y ≠ x → IsUnit (r y) := by
  obtain ⟨i, hxi⟩ := PSpace.exists_mem_relChart (Sp k) x
  let j : Fin 2 := 1 - i
  have hij : j ≠ i := by fin_cases i <;> decide
  let U : (P1p k).Opens := PSpace.relChart (Sp k) i
  have hU : IsAffineOpen U := PSpace.isAffineOpen_relChart (Sp k) i
  let e : Γ(P1p k, U) ≃+* Polynomial k := chartPolyEquiv k i
  let P : Ideal Γ(P1p k, U) := (hU.primeIdealOf ⟨x, hxi⟩).asIdeal
  have hP_prime : P.IsPrime := (hU.primeIdealOf ⟨x, hxi⟩).isPrime
  have hP_max : P.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr
      ⟨fun h1 => hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one), fun M g hPM hgP hgM => ?_⟩
    by_contra h1
    have hMne : M ≠ ⊤ := fun htop => h1 (htop ▸ Submodule.mem_top)
    obtain ⟨N, hN_max, hM_le_N⟩ := Ideal.exists_le_maximal M hMne
    have hspec : (⟨P, hP_prime⟩ : Spec Γ(P1p k, U)) ⤳ ⟨N, hN_max.isPrime⟩ :=
      (PrimeSpectrum.le_iff_specializes ⟨P, hP_prime⟩ ⟨N, hN_max.isPrime⟩).mp (hPM.trans hM_le_N)
    have hspec_x : x ⤳ hU.fromSpec ⟨N, hN_max.isPrime⟩ := by
      have h' := hspec.map hU.fromSpec.continuous
      rwa [hU.fromSpec_primeIdealOf ⟨x, hxi⟩] at h'
    have hx_eq : hU.fromSpec ⟨N, hN_max.isPrime⟩ = x :=
      Set.mem_singleton_iff.mp (hx.closure_eq ▸ specializes_iff_mem_closure.mp hspec_x)
    have hPN : P = N := congrArg PrimeSpectrum.asIdeal
      (hU.fromSpec.injective ((hU.fromSpec_primeIdealOf ⟨x, hxi⟩).trans hx_eq.symm))
    have hPM_eq : P = M := le_antisymm hPM (hPN ▸ hM_le_N)
    exact hgP (hPM_eq ▸ hgM)
  let Q : Ideal (Polynomial k) := P.comap e.symm.toRingHom
  have hmem_P_iff : ∀ g : Γ(P1p k, U), g ∈ P ↔ e g ∈ Q := fun g => by
    simp [Q, Ideal.mem_comap]
  have hQ_prime : Q.IsPrime := Ideal.comap_isPrime e.symm.toRingHom P
  have hQ_max : Q.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr
      ⟨fun h1 => hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one), fun J f hQJ hfQ hfJ => ?_⟩
    by_contra h1
    have hJne : J ≠ ⊤ := fun htop => h1 (htop ▸ Submodule.mem_top)
    obtain ⟨N, hN_max, hJ_le_N⟩ := Ideal.exists_le_maximal J hJne
    have hPN : P ≤ N.comap e.toRingHom := fun g hg => by
      change e g ∈ N
      exact hJ_le_N (hQJ ((hmem_P_iff g).mp hg))
    have hspec : (⟨P, hP_prime⟩ : Spec Γ(P1p k, U)) ⤳
        ⟨N.comap e.toRingHom, Ideal.comap_isPrime e.toRingHom N⟩ :=
      (PrimeSpectrum.le_iff_specializes _ _).mp hPN
    have hspec_x : x ⤳ hU.fromSpec ⟨N.comap e.toRingHom, Ideal.comap_isPrime e.toRingHom N⟩ := by
      have h' := hspec.map hU.fromSpec.continuous
      rwa [hU.fromSpec_primeIdealOf ⟨x, hxi⟩] at h'
    have hx_eq : hU.fromSpec ⟨N.comap e.toRingHom, Ideal.comap_isPrime e.toRingHom N⟩ = x :=
      Set.mem_singleton_iff.mp (hx.closure_eq ▸ specializes_iff_mem_closure.mp hspec_x)
    have hPeqN : P = N.comap e.toRingHom := congrArg PrimeSpectrum.asIdeal
      (hU.fromSpec.injective ((hU.fromSpec_primeIdealOf ⟨x, hxi⟩).trans hx_eq.symm))
    have hf_P : e.symm f ∈ P := by
      rw [hPeqN]
      change e (e.symm f) ∈ N
      rw [e.apply_symm_apply]
      exact hJ_le_N hfJ
    exact hfQ hf_P
  have hQ_ne_bot : Q ≠ ⊥ := fun hbot => by
    have hP_bot : P = ⊥ := by
      ext g
      have hbot' : ∀ f : Polynomial k, e.symm f ∈ P ↔ f = 0 := fun f => by
        have := Ideal.ext_iff.mp hbot f
        simpa [Q, Ideal.mem_comap, Ideal.mem_bot] using this
      exact ⟨fun hg => e.injective (by rw [map_zero]; exact (hbot' (e g)).mp (by simpa using hg)),
        fun hg => by rw [hg]; exact P.zero_mem⟩
    let M : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
    have hM_prime : M.IsPrime := (PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X).isPrime
    let M' : Ideal Γ(P1p k, U) := M.comap e.toRingHom
    have hM'_prime : M'.IsPrime := Ideal.comap_isPrime e.toRingHom M
    have hbot_prime : (⊥ : Ideal Γ(P1p k, U)).IsPrime := hP_bot ▸ hP_prime
    have hspec : (⟨⊥, hbot_prime⟩ : Spec Γ(P1p k, U)) ⤳ ⟨M', hM'_prime⟩ :=
      (PrimeSpectrum.le_iff_specializes ⟨⊥, hbot_prime⟩ ⟨M', hM'_prime⟩).mp
        (show (⟨⊥, hbot_prime⟩ : PrimeSpectrum Γ(P1p k, U)) ≤ ⟨M', hM'_prime⟩ from
          fun g hg => by rw [Ideal.mem_bot] at hg; rw [hg]; exact M'.zero_mem)
    have hspec_P : (⟨P, hP_prime⟩ : Spec Γ(P1p k, U)) ⤳ ⟨M', hM'_prime⟩ := by
      have hEq : (⟨⊥, hbot_prime⟩ : Spec Γ(P1p k, U)) = ⟨P, hP_prime⟩ := PrimeSpectrum.ext hP_bot.symm
      rwa [hEq] at hspec
    have hspec_x : x ⤳ hU.fromSpec ⟨M', hM'_prime⟩ := by
      have h' := hspec_P.map hU.fromSpec.continuous
      rwa [hU.fromSpec_primeIdealOf ⟨x, hxi⟩] at h'
    have hx_eq : hU.fromSpec ⟨M', hM'_prime⟩ = x :=
      Set.mem_singleton_iff.mp (hx.closure_eq ▸ specializes_iff_mem_closure.mp hspec_x)
    have hPM_spec : (⟨P, hP_prime⟩ : Spec Γ(P1p k, U)) = ⟨M', hM'_prime⟩ :=
      hU.fromSpec.injective ((hU.fromSpec_primeIdealOf ⟨x, hxi⟩).trans hx_eq.symm)
    have hM'_bot : M' = ⊥ := (congrArg PrimeSpectrum.asIdeal hPM_spec).symm.trans hP_bot
    have hX_in : e.symm Polynomial.X ∈ M' := by
      change e (e.symm Polynomial.X) ∈ M
      rw [e.apply_symm_apply]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hM'_bot, Ideal.mem_bot] at hX_in
    exact Polynomial.X_ne_zero (e.symm.injective (hX_in.trans (map_zero e.symm).symm))
  obtain ⟨f₀, hf₀Q, hf₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ_ne_bot
  have hex : ∃ n : ℕ, ∃ f ∈ Q, f ≠ 0 ∧ f.natDegree = n := ⟨f₀.natDegree, f₀, hf₀Q, hf₀0, rfl⟩
  obtain ⟨fm, hfmQ, hfm0, hfm_deg⟩ := Nat.find_spec hex
  have hfmd : fm.degree ≠ 0 := by
    intro hd
    rw [Polynomial.degree_eq_natDegree hfm0, hfm_deg] at hd
    have hn0 : Nat.find hex = 0 := by exact_mod_cast hd
    have hnc : fm.natDegree = 0 := hfm_deg.trans hn0
    have hfm_eq : fm = Polynomial.C (fm.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnc
    have hc0 : fm.coeff 0 ≠ 0 := fun h => hfm0 (by rw [hfm_eq, h, map_zero])
    exact hQ_max.ne_top (Ideal.eq_top_of_isUnit_mem Q (hfm_eq ▸ hfmQ)
      (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc0)))
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root fm (by
    intro hdeg
    have hnc : fm.natDegree = 0 := by
      by_contra hne
      exact hne (Nat.cast_eq_zero.mp ((Polynomial.degree_eq_natDegree hfm0).symm.trans hdeg))
    exact hfmd (by rw [Polynomial.degree_eq_natDegree hfm0, hnc]; simp))
  have hQ_eq : Q = Ideal.span {Polynomial.X - Polynomial.C α} := by
    have hirr : Irreducible (Polynomial.X - Polynomial.C α) := Polynomial.irreducible_X_sub_C α
    have hmax : (Ideal.span {Polynomial.X - Polynomial.C α}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hirr
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hα_root
    have hXα_Q : Polynomial.X - Polynomial.C α ∈ Q := by
      have hmulQ : (Polynomial.X - Polynomial.C α) * q ∈ Q := hq ▸ hfmQ
      rcases hQ_max.isPrime.mem_or_mem hmulQ with h1 | h2
      · exact h1
      · exfalso
        have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; exact hfm0 hq
        have hdeg_lt : q.natDegree < Nat.find hex := by
          rw [← hfm_deg, hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hq0,
            Polynomial.natDegree_X_sub_C]
          omega
        exact Nat.find_min hex hdeg_lt ⟨q, h2, hq0, rfl⟩
    exact (hmax.eq_of_le hQ_max.ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hXα_Q))).symm
  let c : (P1p k).𝒪.Sections := (π1p k).spSections α
  let c_raw : (P1p k).Raw := fun y => c.app y ()
  let s_j : (O1p k).toMod.Sections :=
    LineBundle.sectionOfReg (O1p k) (PSpace.relX (Sp k) j) (PSpace.reg_relX (Sp k) j)
  let s_i : (O1p k).toMod.Sections :=
    LineBundle.sectionOfReg (O1p k) (PSpace.relX (Sp k) i) (PSpace.reg_relX (Sp k) i)
  let ℓ : (O1p k).toMod.Sections := s_j - c • s_i
  let r : (P1p k).Raw := fun y => ℓ.app y ()
  have hr_eq : ∀ y : P1p k,
      r y = PSpace.relX (Sp k) j y - c_raw y * PSpace.relX (Sp k) i y := fun y => by
    change s_j.app y () - (c.app y () • s_i.app y ()) = _
    simp only [s_j, s_i, LineBundle.sectionOfReg_apply, smul_eq_mul]
    rfl
  have hr_reg : (O1p k).Reg r := (O1p k).reg_sections ℓ
  have hgerm_mem_max : ∀ (y : P1p k) (hyU : y ∈ U) (g : Γ(P1p k, U)),
      (P1p k).germOs U y hyU g ∈ IsLocalRing.maximalIdeal ((P1p k).Os y) ↔
        g ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    intro y hyU g
    let Py : Ideal Γ(P1p k, U) := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
    let : Algebra Γ(P1p k, U) ((P1p k).Os y) := ((P1p k).germOs U y hyU).toAlgebra
    have hloc : IsLocalization Py.primeCompl ((P1p k).Os y) :=
      hU.isLocalization_stalk ⟨y, hyU⟩
    have halg : algebraMap Γ(P1p k, U) ((P1p k).Os y) g = (P1p k).germOs U y hyU g := rfl
    change algebraMap Γ(P1p k, U) ((P1p k).Os y) g ∈ IsLocalRing.maximalIdeal ((P1p k).Os y) ↔
      g ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
    have hunit_of_not_mem : ∀ h ∉ Py, IsUnit (algebraMap Γ(P1p k, U) ((P1p k).Os y) h) :=
      fun _ hh => IsLocalization.map_units (M := Py.primeCompl) (S := (P1p k).Os y) ⟨_, hh⟩
    constructor
    · intro hmem
      by_contra hgP
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem (hunit_of_not_mem g hgP))
    · intro hgP
      have hmap_ne_top :
          Ideal.map (algebraMap Γ(P1p k, U) ((P1p k).Os y)) Py ≠ ⊤ := by
        intro htop
        have h1 : (1 : (P1p k).Os y) ∈ Ideal.map (algebraMap Γ(P1p k, U) ((P1p k).Os y)) Py :=
          htop ▸ Submodule.mem_top
        have hclear : ∀ x ∈ Ideal.map (algebraMap Γ(P1p k, U) ((P1p k).Os y)) Py,
            ∃ s ∈ Py.primeCompl, ∃ a ∈ Py,
              x * algebraMap Γ(P1p k, U) ((P1p k).Os y) s =
                algebraMap Γ(P1p k, U) ((P1p k).Os y) a := by
          intro x hx
          refine Submodule.span_induction (p := fun x _ =>
              ∃ s ∈ Py.primeCompl, ∃ a ∈ Py,
                x * algebraMap Γ(P1p k, U) ((P1p k).Os y) s =
                  algebraMap Γ(P1p k, U) ((P1p k).Os y) a) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨a, ha, rfl⟩
            exact ⟨1, Py.primeCompl.one_mem, a, ha, by rw [map_one, mul_one]⟩
          · exact ⟨1, Py.primeCompl.one_mem, 0, Py.zero_mem, by rw [zero_mul, map_zero]⟩
          · rintro x₁ x₂ _ _ ⟨s₁, hs₁, a₁, ha₁, eq₁⟩ ⟨s₂, hs₂, a₂, ha₂, eq₂⟩
            refine ⟨s₁ * s₂, Py.primeCompl.mul_mem hs₁ hs₂, a₁ * s₂ + a₂ * s₁,
              Py.add_mem (Ideal.mul_mem_right _ Py ha₁) (Ideal.mul_mem_right _ Py ha₂), ?_⟩
            calc (x₁ + x₂) * algebraMap Γ(P1p k, U) ((P1p k).Os y) (s₁ * s₂)
                = (x₁ * algebraMap Γ(P1p k, U) ((P1p k).Os y) s₁) *
                    algebraMap Γ(P1p k, U) ((P1p k).Os y) s₂ +
                  (x₂ * algebraMap Γ(P1p k, U) ((P1p k).Os y) s₂) *
                    algebraMap Γ(P1p k, U) ((P1p k).Os y) s₁ := by rw [map_mul]; ring
              _ = algebraMap Γ(P1p k, U) ((P1p k).Os y) (a₁ * s₂ + a₂ * s₁) := by
                    rw [eq₁, eq₂, map_add, map_mul, map_mul]
          · rintro c x _ ⟨s, hs, a, ha, eqx⟩
            obtain ⟨⟨b, sc⟩, hbc⟩ := IsLocalization.surj Py.primeCompl c
            refine ⟨s * sc.1, Py.primeCompl.mul_mem hs sc.2, b * a,
              Ideal.mul_mem_left _ b ha, ?_⟩
            calc (c • x) * algebraMap Γ(P1p k, U) ((P1p k).Os y) (s * sc.1)
                = (c * algebraMap Γ(P1p k, U) ((P1p k).Os y) sc.1) *
                    (x * algebraMap Γ(P1p k, U) ((P1p k).Os y) s) := by
                      rw [smul_eq_mul, map_mul]; ring
              _ = algebraMap Γ(P1p k, U) ((P1p k).Os y) (b * a) := by
                    rw [hbc, eqx, map_mul]
        obtain ⟨s, hs, a, ha, heq⟩ := hclear 1 h1
        rw [one_mul] at heq
        obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists Py.primeCompl (S := (P1p k).Os y)).mp heq
        have htsPy : t.1 * s ∈ Py := by
          have ht' : t.1 * s = t.1 * a := ht
          rw [ht']
          exact Ideal.mul_mem_left _ t.1 ha
        rcases (hU.primeIdealOf ⟨y, hyU⟩).isPrime.mem_or_mem htsPy with htP | hsP
        · exact t.2 htP
        · exact hs hsP
      have hmap_le : Ideal.map (algebraMap Γ(P1p k, U) ((P1p k).Os y)) Py ≤
          IsLocalRing.maximalIdeal ((P1p k).Os y) := by
        intro x hx
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact hmap_ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)
      exact hmap_le (Ideal.mem_map_of_mem _ hgP)
  let c_sec : (P1p k).𝒪.Sec ⊤ := (P1p k).𝒪.toSec ⊤ c
  let c_U : Γ(P1p k, U) :=
    (P1p k).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ((P1p k).fromSec ⊤ c_sec)
  have hc_U_germ : ∀ (y : P1p k) (hyU : y ∈ U), (P1p k).germOs U y hyU c_U = c_raw y := fun y hyU => by
    have h1 := (P1p k).germOs_res (homOfLE (le_top : U ≤ ⊤)) y hyU ((P1p k).fromSec ⊤ c_sec)
    have h2 : (P1p k).germOs ⊤ y trivial ((P1p k).fromSec ⊤ c_sec) = c_raw y :=
      (P1p k).germOs_fromSec ⊤ c_sec y trivial
    exact h1.trans h2
  have hc_U_eq : e c_U = Polynomial.C α := by
    apply e.symm.injective
    have : Nonempty U := ⟨⟨x, hxi⟩⟩
    have : AlgebraicGeometry.IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    have : IsAffine U := hU
    have : AlgebraicGeometry.IsIntegral (Spec Γ(P1p k, U)) :=
      isIntegral_of_isOpenImmersion hU.isoSpec.inv
    have : IsDomain Γ(P1p k, U) := (affine_isIntegral_iff Γ(P1p k, U)).mp inferInstance
    let : Algebra Γ(P1p k, U) ((P1p k).Os x) := ((P1p k).germOs U x hxi).toAlgebra
    have hloc : IsLocalization P.primeCompl ((P1p k).Os x) :=
      hU.isLocalization_stalk ⟨x, hxi⟩
    have hinj : Function.Injective (algebraMap Γ(P1p k, U) ((P1p k).Os x)) :=
      IsLocalization.injective (M := P.primeCompl) (S := (P1p k).Os x) P.primeCompl_le_nonZeroDivisors
    apply hinj
    rw [e.symm_apply_apply]
    change (P1p k).germOs U x hxi c_U = (P1p k).germOs U x hxi (e.symm (Polynomial.C α))
    rw [hc_U_germ x hxi]
    have hC : (P1p k).germOs U x hxi (e.symm (Polynomial.C α)) = (π1p k).spStalk x α := by
      have h1 : e.symm (Polynomial.C α) =
          PSpace.relChartSpecEquiv (CommRingCat.of k) i (MvPolynomial.C α) := by
        apply e.injective
        rw [e.apply_symm_apply]
        dsimp only [e, chartPolyEquiv]
        fin_cases i
        · dsimp only [chart0PolyEquiv]
          rw [RingEquiv.trans_apply]
          have h0 := ((PSpace.relChartSpecEquiv (CommRingCat.of k) (0 : Fin 2)).symm_apply_apply (MvPolynomial.C α))
          change Polynomial.C α = (mvPolyToUnivar k 0)
            ((PSpace.relChartSpecEquiv (CommRingCat.of k) (0 : Fin 2)).symm
              ((PSpace.relChartSpecEquiv (CommRingCat.of k) (0 : Fin 2)) (MvPolynomial.C α)))
          rw [h0]; simp [mvPolyToUnivar]
        · dsimp only [chart1PolyEquiv]
          rw [RingEquiv.trans_apply]
          have h1' := ((PSpace.relChartSpecEquiv (CommRingCat.of k) (1 : Fin 2)).symm_apply_apply (MvPolynomial.C α))
          change Polynomial.C α = (mvPolyToUnivar k 1)
            ((PSpace.relChartSpecEquiv (CommRingCat.of k) (1 : Fin 2)).symm
              ((PSpace.relChartSpecEquiv (CommRingCat.of k) (1 : Fin 2)) (MvPolynomial.C α)))
          rw [h1']; simp [mvPolyToUnivar]
      rw [h1, PSpace.relChartSpecEquiv_C (CommRingCat.of k) i α]
      have hres := (P1p k).germOs_res (homOfLE (le_top : U ≤ (π1p k) ⁻¹ᵁ ⊤)) x hxi
        ((π1p k).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv α))
      change (P1p k).germOs U x hxi
        ((P1p k).presheaf.map (homOfLE (le_top : U ≤ (π1p k) ⁻¹ᵁ ⊤)).op
          ((π1p k).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv α))) = (π1p k).spStalk x α
      rw [hres]
      have hsp : (π1p k).spStalk x α =
          (P1p k).germOs ((π1p k) ⁻¹ᵁ ⊤) x trivial ((π1p k).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv α)) := by
        change (π1p k).mapOs x (Sp.raw α (π1p k x)) = _
        rw [Sp.raw_eq_germ]
        exact (π1p k).mapOs_germOs ⊤ x trivial _
      exact hsp.symm
    exact hC.symm
  let gU : Γ(P1p k, U) := PSpace.relRatio (Sp k) i j - c_U
  have he_gU : e gU = Polynomial.X - Polynomial.C α := by
    rw [map_sub, hc_U_eq]
    congr 1
    fin_cases i
    · exact chart0PolyEquiv_relRatio k
    · exact chart1PolyEquiv_relRatio k
  have hr_germ_U : ∀ (y : P1p k) (hyU : y ∈ U),
      r y = PSpace.relX (Sp k) i y * (P1p k).germOs U y hyU gU := fun y hyU => by
    rw [hr_eq y]
    have hmul := PSpace.relX_mul_relRatio (Sp k) i j y hyU
    dsimp only [gU]
    rw [map_sub, hc_U_germ y hyU, mul_sub, hmul, mul_comm (PSpace.relX (Sp k) i y) (c_raw y)]
  have hP_eq_span : P = Ideal.span {gU} := by
    ext g
    rw [Ideal.mem_span_singleton, hmem_P_iff g]
    constructor
    · intro hmem
      rw [hQ_eq, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      refine ⟨e.symm q, e.injective ?_⟩
      rw [map_mul, he_gU, e.apply_symm_apply, hq]
    · rintro ⟨g₀, rfl⟩
      rw [map_mul, he_gU, hQ_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hQ_eq_comap : ∀ (y : P1p k) (hyU : y ∈ U),
      ((hU.primeIdealOf ⟨y, hyU⟩).asIdeal).comap e.symm.toRingHom =
        Ideal.span {Polynomial.X - Polynomial.C α} ↔ y = x := by
    intro y hyU
    have h1 : ((hU.primeIdealOf ⟨y, hyU⟩).asIdeal).comap e.symm.toRingHom =
        Ideal.span {Polynomial.X - Polynomial.C α} ↔
        (hU.primeIdealOf ⟨y, hyU⟩).asIdeal = P := by
      rw [show Ideal.span {Polynomial.X - Polynomial.C α} = Q from hQ_eq.symm]
      constructor
      · intro h
        ext z
        have hz := Ideal.ext_iff.mp h (e z)
        rw [Ideal.mem_comap] at hz
        change e.symm (e z) ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal ↔ e z ∈ Q at hz
        rw [e.symm_apply_apply] at hz
        exact hz.trans (hmem_P_iff z).symm
      · intro h
        ext z
        have hz := Ideal.ext_iff.mp h (e.symm z)
        rw [Ideal.mem_comap]
        exact hz.trans ((hmem_P_iff (e.symm z)).trans (by rw [e.apply_symm_apply]))
    rw [h1]
    constructor
    · intro h
      have hspec : (⟨y, hyU⟩ : U) = ⟨x, hxi⟩ := by
        apply hU.isoSpec.hom.injective
        exact PrimeSpectrum.ext h
      exact congrArg Subtype.val hspec
    · rintro rfl; rfl
  have hr_mem_max : r x ∈ IsLocalRing.maximalIdeal ((P1p k).Os x) := by
    rw [hr_germ_U x hxi]
    have hgx : (P1p k).germOs U x hxi gU ∈ IsLocalRing.maximalIdeal ((P1p k).Os x) :=
      (hgerm_mem_max x hxi gU).mpr (by
        change gU ∈ P
        rw [hP_eq_span]
        exact Ideal.subset_span (Set.mem_singleton _))
    exact Ideal.mul_mem_left _ _ hgx
  have hr_span : Ideal.span ({r x} : Set ((P1p k).Os x)) =
      IsLocalRing.maximalIdeal ((P1p k).Os x) := by
    apply le_antisymm
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr_mem_max)
    · intro z hz
      rw [Ideal.mem_span_singleton]
      let : Algebra Γ(P1p k, U) ((P1p k).Os x) := ((P1p k).germOs U x hxi).toAlgebra
      have hloc : IsLocalization P.primeCompl ((P1p k).Os x) :=
        hU.isLocalization_stalk ⟨x, hxi⟩
      obtain ⟨⟨g, s⟩, hgs⟩ := IsLocalization.surj P.primeCompl z
      have hg_mem : g ∈ P := by
        rw [← hgerm_mem_max x hxi g]
        change algebraMap Γ(P1p k, U) ((P1p k).Os x) g ∈ IsLocalRing.maximalIdeal ((P1p k).Os x)
        rw [← hgs]
        exact Ideal.mul_mem_right _ _ hz
      rw [hP_eq_span, Ideal.mem_span_singleton] at hg_mem
      obtain ⟨g₀, rfl⟩ := hg_mem
      have hXi_u : IsUnit (PSpace.relX (Sp k) i x) := (PSpace.isUnit_relX (Sp k) i x).mpr hxi
      let u_inv : (P1p k).Os x := ((hXi_u.unit⁻¹ : ((P1p k).Os x)ˣ) : (P1p k).Os x)
      let s_inv : (P1p k).Os x :=
        (((IsLocalization.map_units (M := P.primeCompl) (S := (P1p k).Os x) s).unit⁻¹ :
          ((P1p k).Os x)ˣ) : (P1p k).Os x)
      let q : (P1p k).Os x := algebraMap Γ(P1p k, U) ((P1p k).Os x) g₀ * u_inv * s_inv
      refine ⟨q, ?_⟩
      have h1 : r x * q = (u_inv * PSpace.relX (Sp k) i x) *
          (algebraMap Γ(P1p k, U) ((P1p k).Os x) gU * algebraMap Γ(P1p k, U) ((P1p k).Os x) g₀ * s_inv) := by
        dsimp only [q, u_inv, s_inv]
        rw [hr_germ_U x hxi]
        change PSpace.relX (Sp k) i x * algebraMap Γ(P1p k, U) ((P1p k).Os x) gU *
          (algebraMap Γ(P1p k, U) ((P1p k).Os x) g₀ * u_inv * s_inv) = _
        ring
      have hu1 : u_inv * PSpace.relX (Sp k) i x = 1 := Units.inv_mul hXi_u.unit
      have hs1 : (algebraMap Γ(P1p k, U) ((P1p k).Os x) s.1) * s_inv = 1 :=
        Units.mul_inv (IsLocalization.map_units (M := P.primeCompl) (S := (P1p k).Os x) s).unit
      symm
      calc r x * q
          = (algebraMap Γ(P1p k, U) ((P1p k).Os x) gU * algebraMap Γ(P1p k, U) ((P1p k).Os x) g₀) * s_inv := by
            rw [h1, hu1, one_mul]
        _ = (algebraMap Γ(P1p k, U) ((P1p k).Os x) (gU * g₀)) * s_inv := by rw [← map_mul]
        _ = (z * algebraMap Γ(P1p k, U) ((P1p k).Os x) s.1) * s_inv := by rw [← hgs]
        _ = z * (algebraMap Γ(P1p k, U) ((P1p k).Os x) s.1 * s_inv) := by ring
        _ = z := by rw [hs1, mul_one]
  have hr_unit_ne : ∀ y : P1p k, y ≠ x → IsUnit (r y) := by
    intro y hyne
    by_cases hyU : y ∈ U
    · rw [hr_germ_U y hyU]
      have hXi : IsUnit (PSpace.relX (Sp k) i y) := (PSpace.isUnit_relX (Sp k) i y).mpr hyU
      suffices hgu : IsUnit ((P1p k).germOs U y hyU gU) from hXi.mul hgu
      by_contra hnu
      have hmem_max : (P1p k).germOs U y hyU gU ∈ IsLocalRing.maximalIdeal ((P1p k).Os y) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hgU_Py : gU ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
        (hgerm_mem_max y hyU gU).mp hmem_max
      let Qy : Ideal (Polynomial k) := ((hU.primeIdealOf ⟨y, hyU⟩).asIdeal).comap e.symm.toRingHom
      have hQy_prime : Qy.IsPrime := Ideal.comap_isPrime e.symm.toRingHom _
      have hXα_Qy : Polynomial.X - Polynomial.C α ∈ Qy := by
        rw [← he_gU]
        rw [Ideal.mem_comap]
        change e.symm (e gU) ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
        rw [e.symm_apply_apply]
        exact hgU_Py
      have hmax : (Ideal.span {Polynomial.X - Polynomial.C α}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C α)
      have hQy_eq : Ideal.span {Polynomial.X - Polynomial.C α} = Qy :=
        hmax.eq_of_le hQy_prime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hXα_Qy))
      exact hyne ((hQ_eq_comap y hyU).mp hQy_eq.symm)
    · have hyj : y ∈ PSpace.relChart (Sp k) j := by
        have htop : PSpace.relChart (Sp k) i ⊔ PSpace.relChart (Sp k) j = ⊤ := by
          rw [eq_top_iff, ← PSpace.iSup_relChart (Sp k)]
          refine iSup_le fun l => ?_
          fin_cases l
          · fin_cases i
            · exact le_sup_left
            · exact le_sup_right
          · fin_cases i
            · exact le_sup_right
            · exact le_sup_left
        have hmem : y ∈ (⊤ : (P1p k).Opens) := trivial
        rw [← htop] at hmem
        exact (hmem.resolve_left hyU)
      have hXj_u : IsUnit (PSpace.relX (Sp k) j y) := (PSpace.isUnit_relX (Sp k) j y).mpr hyj
      have hXi_nu : ¬ IsUnit (PSpace.relX (Sp k) i y) := fun hu => hyU ((PSpace.isUnit_relX (Sp k) i y).mp hu)
      by_contra hnu
      have hr_mem : r y ∈ IsLocalRing.maximalIdeal ((P1p k).Os y) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hci_mem : c_raw y * PSpace.relX (Sp k) i y ∈
          IsLocalRing.maximalIdeal ((P1p k).Os y) :=
        Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hXi_nu)
      have hXj_eq : PSpace.relX (Sp k) j y =
          r y + c_raw y * PSpace.relX (Sp k) i y := by
        rw [hr_eq y]; ring
      have hXj_mem : PSpace.relX (Sp k) j y ∈
          IsLocalRing.maximalIdeal ((P1p k).Os y) := by
        rw [hXj_eq]; exact (IsLocalRing.maximalIdeal _).add_mem hr_mem hci_mem
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hXj_mem hXj_u)
  exact ⟨ℓ, hr_reg, hr_mem_max, hr_span, hr_unit_ne⟩

/-- Helper: in any finite family of elements of `(P1p k).Os x` not all zero, there exists
a nonzero element dividing every other element. -/
private lemma finset_exists_dvd_max [IsAlgClosed k] (x : P1p k) {d : ℕ} (c : Fin d → (P1p k).Os x)
    (hS_ne : (Finset.univ.filter (fun i : Fin d => c i ≠ 0)).Nonempty) :
    ∃ i₀ : Fin d, c i₀ ≠ 0 ∧ ∀ j : Fin d, c i₀ ∣ c j := by
  have hdiv_common : ∀ S : Finset (Fin d), (∀ i ∈ S, c i ≠ 0) →
      S.Nonempty → ∃ i₀ ∈ S, ∀ j ∈ S, c i₀ ∣ c j := by
    intro S
    induction S using Finset.induction with
    | empty => intro _ hne; obtain ⟨a, ha⟩ := hne; exact (Finset.notMem_empty a ha).elim
    | @insert a T ha ih =>
      intro hne _
      by_cases hTe : T.Nonempty
      · obtain ⟨i₀, hi₀T, hi₀_div⟩ := ih (fun j hj => hne j (Finset.mem_insert_of_mem hj)) hTe
        have hca : c a ≠ 0 := hne a (Finset.mem_insert_self a T)
        have hci : c i₀ ≠ 0 := hne i₀ (Finset.mem_insert_of_mem hi₀T)
        rcases valuation_stalk_P1 k x (c a) (c i₀) hca hci with h1 | h2
        · refine ⟨a, Finset.mem_insert_self a T, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjT
          · exact dvd_refl _
          · exact h1.trans (hi₀_div j hjT)
        · refine ⟨i₀, Finset.mem_insert_of_mem hi₀T, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjT
          · exact h2
          · exact hi₀_div j hjT
      · rw [Finset.not_nonempty_iff_eq_empty] at hTe
        subst hTe
        exact ⟨a, Finset.mem_singleton_self a, fun j hj => by
          rw [Finset.mem_singleton.mp hj]⟩
  obtain ⟨i₀, hi₀S, hi₀_div⟩ :=
    hdiv_common (Finset.univ.filter (fun i : Fin d => c i ≠ 0))
      (fun i hi => (Finset.mem_filter.mp hi).2) hS_ne
  refine ⟨i₀, (Finset.mem_filter.mp hi₀S).2, fun j => ?_⟩
  by_cases hcj : c j = 0
  · rw [hcj]; exact dvd_zero _
  · exact hi₀_div j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)

/-- Helper: if `M.RegAt y s` and `s y ≠ 0` for a vector bundle `M` on `ℙ¹_k`, then
`s z ≠ 0` on a neighborhood of `y`. -/
private lemma eventually_ne_zero_of_vb {M : ModSh (P1p k).𝒪} {d : ℕ} (hM : M.VBOfRank d)
    {s : M.Raw} {y : P1p k} (hs : M.RegAt y s) (hsy : s y ≠ 0) :
    ∀ᶠ z in 𝓝 y, s z ≠ 0 := by
  obtain ⟨U, hU_nhds, g, hg_reg, hg_bij⟩ := hM y
  have hyU : y ∈ U := Filter.Eventually.self_of_nhds hU_nhds
  let eU : ∀ z : P1p k, (Fin d →₀ (P1p k).Os z) →ₗ[(P1p k).Os z] M z := fun z =>
    if hz : z ∈ U then g z else 0
  let eU_symm : ∀ z : P1p k, M z →ₗ[(P1p k).Os z] (Fin d →₀ (P1p k).Os z) := fun z =>
    if hz : z ∈ U then (LinearEquiv.ofBijective (g z) (hg_bij z hz)).symm.toLinearMap else 0
  have hrepr_ne : eU_symm y (s y) ≠ 0 := fun h0 => by
    apply hsy
    have he2 : eU_symm y (s y) = (LinearEquiv.ofBijective (g y) (hg_bij y hyU)).symm (s y) := by
      simp [eU_symm, hyU]
    have h1 : g y (eU_symm y (s y)) = g y 0 := by
      have he1 : eU y = g y := by simp [eU, hyU]
      rw [← he1, h0, map_zero]
    rw [he2, map_zero] at h1
    have h2 : (LinearEquiv.ofBijective (g y) (hg_bij y hyU)).symm (s y) = 0 :=
      (hg_bij y hyU).1 (by rw [map_zero]; exact h1)
    calc s y = g y ((LinearEquiv.ofBijective (g y) (hg_bij y hyU)).symm (s y)) :=
          ((LinearEquiv.ofBijective (g y) (hg_bij y hyU)).apply_symm_apply (s y)).symm
      _ = g y 0 := congrArg (g y) h2
      _ = 0 := map_zero (g y)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, eU_symm y (s y) i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr_ne (Finsupp.ext hall)
  obtain ⟨V, hVU, hVopen, hyV⟩ := mem_nhds_iff.mp hU_nhds
  have he_regOn : ((P1p k).𝒪.free (Fin d)).HomRegOn M {z | z ∈ V} eU := fun z hz s hs =>
    (hg_reg (hVU hz) hs).congr (by
      filter_upwards [hVopen.mem_nhds hz] with w hw
      simp [eU, hVU hw])
  have he_symm_regOn : M.HomRegOn ((P1p k).𝒪.free (Fin d)) {z | z ∈ V} eU_symm :=
    fun z hz s hs => he_regOn.reflect hz (s := fun w => eU_symm w (s w))
      (Filter.eventually_of_mem (hVopen.mem_nhds hz) fun w hw => by
        dsimp only [eU]
        simp only [hVU hw, ↓reduceDIte]
        exact (hg_bij w (hVU hw)).1)
      (hs.congr (by
        filter_upwards [hVopen.mem_nhds hz] with w hw
        dsimp only [eU, eU_symm]
        simp only [hVU hw, ↓reduceDIte]
        exact ((LinearEquiv.ofBijective (g w) (hg_bij w (hVU hw))).apply_symm_apply (s w)).symm))
  have hval_reg : (P1p k).RegAt y (fun z => eU_symm z (s z) i₀) := by
    have h1 : ((P1p k).𝒪.free (Fin d)).RegAt y (fun z => eU_symm z (s z)) :=
      (he_symm_regOn hyV) hs
    exact (P1p k).regAt_𝒪.mp (((P1p k).𝒪.free_regAt_iff_of_finite.mp h1) i₀)
  obtain ⟨W0, hyW0, fW0, hfW0⟩ := hval_reg
  obtain ⟨i0, hyi0⟩ := PSpace.exists_mem_relChart (Sp k) y
  let Ui : (P1p k).Opens := PSpace.relChart (Sp k) i0
  have hUi : IsAffineOpen Ui := PSpace.isAffineOpen_relChart (Sp k) i0
  let W : (P1p k).Opens := Ui ⊓ W0
  have hWUi : W ≤ Ui := inf_le_left
  have hWW0 : W ≤ W0 := inf_le_right
  let fW : Γ(P1p k, W) := (P1p k).presheaf.map (homOfLE hWW0).op fW0
  have hfW_germ : ∀ (z : P1p k) (hz : z ∈ W),
      (P1p k).germOs W z hz fW = eU_symm z (s z) i₀ := fun z hz =>
    ((P1p k).germOs_res (homOfLE hWW0) z hz fW0).trans (hfW0 z hz.2).symm
  have hfy_ne : (P1p k).germOs W y ⟨hyi0, hyW0⟩ fW ≠ 0 := by
    rw [hfW_germ y ⟨hyi0, hyW0⟩]; exact hi₀
  filter_upwards [Ui.isOpen.mem_nhds hyi0, hVopen.mem_nhds hyV, W0.isOpen.mem_nhds hyW0] with z hzUi hzV hzW0
  intro hsz
  have hzW : z ∈ W := ⟨hzUi, hzW0⟩
  have hfz0 : (P1p k).germOs W z hzW fW = 0 := by
    rw [hfW_germ z hzW, hsz, map_zero, Finsupp.zero_apply]
  have hgerm0 : (P1p k).presheaf.germ W z hzW fW = (P1p k).presheaf.germ W z hzW 0 := by
    change (P1p k).germOs W z hzW fW = (P1p k).germOs W z hzW 0
    rw [hfz0, map_zero]
  obtain ⟨V, hzV', iW, i0', hresV⟩ := (P1p k).presheaf.germ_eq z hzW hzW fW 0 hgerm0
  have hVW : V ≤ W := leOfHom iW
  have hresV0 : (P1p k).presheaf.map (homOfLE hVW).op fW = 0 := by
    have hi : iW = homOfLE hVW := Subsingleton.elim _ _
    rw [hi, map_zero] at hresV
    exact hresV
  -- Shrink `W` to a basic open `Ub = (P1p k).basicOpen b ⊆ W` containing `z`, and prove `res Ub W fW = 0`.
  obtain ⟨b, hUbW, hzUb⟩ := hUi.exists_basicOpen_le (V := W) ⟨z, hzW⟩ hzUi
  let Ub : (P1p k).Opens := (P1p k).basicOpen b
  have hUb : IsAffineOpen Ub := hUi.basicOpen b
  let fUb : Γ(P1p k, Ub) := (P1p k).presheaf.map (homOfLE hUbW).op fW
  have hfUb_res0 : (P1p k).presheaf.map (homOfLE (inf_le_right : V ⊓ Ub ≤ Ub)).op fUb = 0 := by
    have h1 : (P1p k).presheaf.map (homOfLE (inf_le_left : V ⊓ Ub ≤ V)).op
        ((P1p k).presheaf.map (homOfLE hVW).op fW) = 0 := by
      rw [hresV0, map_zero]
    rw [← ConcreteCategory.comp_apply, ← (P1p k).presheaf.map_comp, ← op_comp] at h1
    dsimp only [fUb]
    rw [← ConcreteCategory.comp_apply, ← (P1p k).presheaf.map_comp, ← op_comp]
    exact h1
  -- Shrink `V ⊓ Ub` to a nonempty basic open `Ubc = (P1p k).basicOpen c ⊆ V ⊓ Ub`.
  have hzVUb : z ∈ V ⊓ Ub := ⟨hzV', hzUb⟩
  obtain ⟨c, hUbcV, hzUbc_mem⟩ := hUb.exists_basicOpen_le (V := V ⊓ Ub) ⟨z, hzVUb⟩ hzUb
  let Ubc : (P1p k).Opens := (P1p k).basicOpen c
  have hUbc_ne : Nonempty Ubc := ⟨⟨z, hzUbc_mem⟩⟩
  have : Nonempty Ub := ⟨⟨z, hzUb⟩⟩
  have : AlgebraicGeometry.IsIntegral Ub := isIntegral_of_isOpenImmersion Ub.ι
  have : IsAffine Ub := hUb
  have : IsDomain Γ(P1p k, Ub) := (affine_isIntegral_iff Γ(P1p k, Ub)).mp inferInstance
  have hc_ne : c ≠ 0 := fun hc0 => by
    have hemp : Ubc = ⊥ := by simp [Ubc, hc0]
    let w : P1p k := hUbc_ne.some.1
    have hw : w ∈ Ubc := hUbc_ne.some.2
    rw [hemp] at hw
    exact hw
  have hUbcUb : Ubc ≤ Ub := hUbcV.trans inf_le_right
  have hfUbc0 : (P1p k).presheaf.map (homOfLE hUbcUb).op fUb = 0 := by
    have h1 : (P1p k).presheaf.map (homOfLE hUbcV).op
        ((P1p k).presheaf.map (homOfLE (inf_le_right : V ⊓ Ub ≤ Ub)).op fUb) = 0 := by
      rw [hfUb_res0, map_zero]
    rw [← ConcreteCategory.comp_apply, ← (P1p k).presheaf.map_comp, ← op_comp] at h1
    exact h1
  let : IsLocalization (Submonoid.powers c) Γ(P1p k, Ubc) := hUb.isLocalization_basicOpen c
  let : Algebra Γ(P1p k, Ub) Γ(P1p k, Ubc) := ((P1p k).presheaf.map (homOfLE hUbcUb).op).hom.toAlgebra
  have hinj_Ubc : Function.Injective (algebraMap Γ(P1p k, Ub) Γ(P1p k, Ubc)) :=
    IsLocalization.injective (M := Submonoid.powers c) (S := Γ(P1p k, Ubc))
      (by
        rintro _ ⟨n, rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hc_ne))
  have hfUb0 : fUb = 0 := hinj_Ubc (by
    rw [map_zero]
    exact hfUbc0)
  -- Also shrink `W` to a basic open `Uby = (P1p k).basicOpen by_ ⊆ W` containing `y`.
  obtain ⟨b_y, hUbyW, hyUby⟩ := hUi.exists_basicOpen_le (V := W) ⟨y, ⟨hyi0, hyW0⟩⟩ hyi0
  let Uby : (P1p k).Opens := (P1p k).basicOpen b_y
  have hUby : IsAffineOpen Uby := hUi.basicOpen b_y
  let fUby : Γ(P1p k, Uby) := (P1p k).presheaf.map (homOfLE hUbyW).op fW
  -- On `Uby ⊓ Ub`, `fUby` restricts to `0`.
  let b' : Γ(P1p k, Uby) := (P1p k).presheaf.map (homOfLE (hUbyW.trans hWUi)).op b
  let Ubyb : (P1p k).Opens := (P1p k).basicOpen b'
  have hUbyb_eq : Ubyb = Uby ⊓ Ub :=
    (P1p k).basicOpen_res b (homOfLE (hUbyW.trans hWUi)).op
  have hUbyb_ne : Nonempty Ubyb := by
    obtain ⟨w, _, hwUby, hwUb⟩ := (IrreducibleSpace.isIrreducible_univ (X := P1p k)).isPreirreducible
      (Uby : Set (P1p k)) (Ub : Set (P1p k)) Uby.isOpen Ub.isOpen ⟨y, trivial, hyUby⟩ ⟨z, trivial, hzUb⟩
    refine ⟨⟨w, ?_⟩⟩
    rw [hUbyb_eq]
    exact ⟨hwUby, hwUb⟩
  have : Nonempty Uby := ⟨⟨y, hyUby⟩⟩
  have : AlgebraicGeometry.IsIntegral Uby := isIntegral_of_isOpenImmersion Uby.ι
  have : IsAffine Uby := hUby
  have : IsDomain Γ(P1p k, Uby) := (affine_isIntegral_iff Γ(P1p k, Uby)).mp inferInstance
  have hb'_ne : b' ≠ 0 := fun hb0 => by
    have hemp : Ubyb = ⊥ := by simp [Ubyb, hb0]
    let w : P1p k := hUbyb_ne.some.1
    have hw : w ∈ Ubyb := hUbyb_ne.some.2
    rw [hemp] at hw
    exact hw
  let jUby : Ubyb ⟶ Uby := homOfLE (by rw [hUbyb_eq]; exact inf_le_left)
  let jUb : Ubyb ⟶ Ub := homOfLE (by rw [hUbyb_eq]; exact inf_le_right)
  have hfUbyb0 : (P1p k).presheaf.map jUby.op fUby = 0 := by
    have h1 : (P1p k).presheaf.map jUb.op fUb = 0 := by rw [hfUb0, map_zero]
    have h2 : (P1p k).presheaf.map jUby.op fUby = (P1p k).presheaf.map jUb.op fUb := by
      dsimp only [fUby, fUb, fW]
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← (P1p k).presheaf.map_comp, ← (P1p k).presheaf.map_comp,
        ← (P1p k).presheaf.map_comp, ← (P1p k).presheaf.map_comp,
        ← op_comp, ← op_comp, ← op_comp, ← op_comp]
      exact congrArg (fun f => (P1p k).presheaf.map f.op fW0)
        (Subsingleton.elim (jUby ≫ homOfLE hUbyW ≫ homOfLE hWW0) (jUb ≫ homOfLE hUbW ≫ homOfLE hWW0))
    rw [h2, h1]
  let : IsLocalization (Submonoid.powers b') Γ(P1p k, Ubyb) := hUby.isLocalization_basicOpen b'
  let : Algebra Γ(P1p k, Uby) Γ(P1p k, Ubyb) := ((P1p k).presheaf.map jUby.op).hom.toAlgebra
  have hinj_Ubyb : Function.Injective (algebraMap Γ(P1p k, Uby) Γ(P1p k, Ubyb)) :=
    IsLocalization.injective (M := Submonoid.powers b') (S := Γ(P1p k, Ubyb))
      (by
        rintro _ ⟨n, rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hb'_ne))
  have hfUby0 : fUby = 0 := hinj_Ubyb (by rw [map_zero]; exact hfUbyb0)
  have hgy0 : (P1p k).germOs W y ⟨hyi0, hyW0⟩ fW = 0 := by
    rw [← (P1p k).germOs_res (homOfLE hUbyW) y hyUby fW]
    change (P1p k).germOs Uby y hyUby fUby = 0
    rw [hfUby0, map_zero]
  exact hfy_ne hgy0

/-- Helper: on `ℙ¹_k` over an algebraically closed field `k`, if `M` has `M.VBOfRank d`
and `Subsingleton M.Sections`, then every nonzero global section `s` of `M.twist (O1p k)`
is nowhere vanishing in every local trivialization (i.e., at every point `x`, some coordinate
of `s.app x ()` is a unit in `(P1p k).Os x`). -/
theorem exists_nowhere_vanishing_section_P1 [IsAlgClosed k]
    {M : ModSh (P1p k).𝒪} {d : ℕ} (hM : M.VBOfRank d)
    (hM_zero : Subsingleton M.Sections)
    {s : (M.twist (O1p k)).Sections} (hs0 : s ≠ 0) :
    ∀ x : P1p k, ∀ (U : Set (P1p k)) (_hU : U ∈ 𝓝 x)
      (g : ∀ y : P1p k, (Fin d →₀ (P1p k).Os y) →ₗ[(P1p k).Os y] M y)
      (_hg_reg : ((P1p k).𝒪.free (Fin d)).HomRegOn M U g)
      (hg : ∀ y ∈ U, Function.Bijective (g y)),
      ∃ i : Fin d,
        IsUnit ((if h : x ∈ U then (LinearEquiv.ofBijective (g x) (hg x h)).symm.toLinearMap else 0)
          (s.app x ()) i) := by
  let s_val : (M.twist (O1p k)).Raw := fun z => s.app z ()
  have hs_reg : ∀ z, (M.twist (O1p k)).RegAt z s_val := fun z =>
    ⟨⊤, trivial, s.isGlobal ⊤⟩
  intro x U hU_nhds gU hgU_reg hgU_bij
  by_contra hno_unit
  push Not at hno_unit
  have hy_ex : ∃ y : P1p k, s_val y ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hs0
    ext z u; cases u; exact hall z
  obtain ⟨y, hsy⟩ := hy_ex
  have hdim1 : topologicalKrullDim (P1p k) = 1 := by simpa using PSpace.dim k (Fin 2)
  have hgen_ht : Order.height (genericPoint (P1p k)) = 1 :=
    WithBot.coe_injective
      ((Scheme.dim_eq_height (fun w => genericPoint_specializes w)).symm.trans hdim1)
  have hx_ne_gen : x ≠ genericPoint (P1p k) := by
    intro hxg
    have hgen_max_bot : IsLocalRing.maximalIdeal ((P1p k).Os (genericPoint (P1p k))) = ⊥ := by
      obtain ⟨i, hgi⟩ := PSpace.exists_mem_relChart (Sp k) (genericPoint (P1p k))
      let Ui : (P1p k).Opens := PSpace.relChart (Sp k) i
      have hUi : IsAffineOpen Ui := PSpace.isAffineOpen_relChart (Sp k) i
      let Pg : Ideal Γ(P1p k, Ui) := (hUi.primeIdealOf ⟨genericPoint (P1p k), hgi⟩).asIdeal
      have hPg_bot : Pg = ⊥ := by
        let xUi : (Ui : Scheme) := ⟨genericPoint (P1p k), hgi⟩
        have : Nonempty Ui := ⟨xUi⟩
        have : AlgebraicGeometry.IsIntegral Ui := isIntegral_of_isOpenImmersion Ui.ι
        have : IsAffine Ui := hUi
        have : AlgebraicGeometry.IsIntegral (Spec Γ(P1p k, Ui)) :=
          isIntegral_of_isOpenImmersion hUi.isoSpec.inv
        have : IsDomain Γ(P1p k, Ui) := (affine_isIntegral_iff Γ(P1p k, Ui)).mp inferInstance
        have hcl_univ : closure ({genericPoint (P1p k)} : Set (P1p k)) = Set.univ := by
          ext w; simp only [Set.mem_univ, iff_true]
          exact specializes_iff_mem_closure.mp (genericPoint_specializes w)
        have hcl_gen_Ui : closure ({xUi} : Set (Ui : Scheme)) = Set.univ := by
          rw [Ui.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
          change Ui.ι ⁻¹' closure ({genericPoint (P1p k)} : Set (P1p k)) = Set.univ
          rw [hcl_univ]
          exact Set.preimage_univ
        have hcl_spec : closure ({hUi.isoSpec.hom xUi} : Set (Spec Γ(P1p k, Ui))) = Set.univ := by
          rw [← Set.image_singleton, Set.Subset.antisymm_iff]
          refine ⟨Set.subset_univ _, fun y _ => ?_⟩
          have hy : y ∈ hUi.isoSpec.hom '' closure ({xUi} : Set (Ui : Scheme)) := by
            rw [hcl_gen_Ui, Set.image_univ, Set.range_eq_univ.mpr hUi.isoSpec.hom.surjective]; trivial
          exact image_closure_subset_closure_image hUi.isoSpec.hom.continuous hy
        have hgen_eq : hUi.isoSpec.hom xUi = genericPoint (Spec Γ(P1p k, Ui)) := by
          refine ((genericPoint_spec (Spec Γ(P1p k, Ui))).eq ?_).symm
          rw [isGenericPoint_def, hcl_spec]
        rw [genericPoint_eq_bot_of_affine Γ(P1p k, Ui)] at hgen_eq
        have hPg_eq : Pg = ⊥ := congrArg PrimeSpectrum.asIdeal hgen_eq
        let : Algebra Γ(P1p k, Ui) ((P1p k).Os (genericPoint (P1p k))) :=
          ((P1p k).germOs Ui (genericPoint (P1p k)) hgi).toAlgebra
        have hloc : IsLocalization Pg.primeCompl ((P1p k).Os (genericPoint (P1p k))) :=
          hUi.isLocalization_stalk ⟨genericPoint (P1p k), hgi⟩
        ext f
        simp only [Ideal.mem_bot]
        refine ⟨fun hf => ?_, fun h0 => h0 ▸ Pg.zero_mem⟩
        by_contra hf0
        have hf_compl : f ∈ Pg.primeCompl := by change f ∉ Pg; rw [hPg_eq]; exact hf0
        have hgen_mem : genericPoint (P1p k) ∈ (P1p k).basicOpen f := by
          rw [Scheme.mem_basicOpen (P1p k) f (genericPoint (P1p k)) hgi]
          exact IsLocalization.map_units (M := Pg.primeCompl)
            (S := (P1p k).Os (genericPoint (P1p k))) ⟨f, hf_compl⟩
        have hPg_mem : hUi.primeIdealOf ⟨genericPoint (P1p k), hgi⟩ ∈ PrimeSpectrum.basicOpen f := by
          have hmem_pre : hUi.primeIdealOf ⟨genericPoint (P1p k), hgi⟩ ∈
              hUi.fromSpec ⁻¹ᵁ (P1p k).basicOpen f := by
            change hUi.fromSpec (hUi.primeIdealOf ⟨genericPoint (P1p k), hgi⟩) ∈ (P1p k).basicOpen f
            rw [hUi.fromSpec_primeIdealOf ⟨genericPoint (P1p k), hgi⟩]
            exact hgen_mem
          rwa [hUi.fromSpec_preimage_basicOpen f] at hmem_pre
        exact hPg_mem hf
      let : Algebra Γ(P1p k, Ui) ((P1p k).Os (genericPoint (P1p k))) :=
        ((P1p k).germOs Ui (genericPoint (P1p k)) hgi).toAlgebra
      have hloc : IsLocalization Pg.primeCompl ((P1p k).Os (genericPoint (P1p k))) :=
        hUi.isLocalization_stalk ⟨genericPoint (P1p k), hgi⟩
      ext z
      simp only [Ideal.mem_bot]
      refine ⟨fun hz => ?_, fun h0 => h0 ▸ (IsLocalRing.maximalIdeal _).zero_mem⟩
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj Pg.primeCompl z
      have hb_unit : IsUnit (algebraMap Γ(P1p k, Ui) ((P1p k).Os (genericPoint (P1p k))) b.1) :=
        IsLocalization.map_units (M := Pg.primeCompl) (S := (P1p k).Os (genericPoint (P1p k))) b
      have ha_mem_max : algebraMap Γ(P1p k, Ui) ((P1p k).Os (genericPoint (P1p k))) a ∈
          IsLocalRing.maximalIdeal ((P1p k).Os (genericPoint (P1p k))) := by
        rw [← hab]
        exact Ideal.mul_mem_right _ _ hz
      have ha_Pg : a ∈ Pg := by
        by_contra hna
        have ha_u : IsUnit (algebraMap Γ(P1p k, Ui) ((P1p k).Os (genericPoint (P1p k))) a) :=
          IsLocalization.map_units (M := Pg.primeCompl) (S := (P1p k).Os (genericPoint (P1p k))) ⟨a, hna⟩
        exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
          (Ideal.eq_top_of_isUnit_mem _ ha_mem_max ha_u)
      have ha0 : a = 0 := by
        have : a ∈ (⊥ : Ideal Γ(P1p k, Ui)) := hPg_bot ▸ ha_Pg
        exact Ideal.mem_bot.mp this
      rw [ha0, map_zero] at hab
      exact (IsUnit.mul_left_eq_zero hb_unit).mp hab
    have heq_gen : s_val (genericPoint (P1p k)) = 0 := by
      have hsub : ∀ (x' : P1p k), x' = genericPoint (P1p k) → ∀ a : (P1p k).Os x',
          a ∈ IsLocalRing.maximalIdeal ((P1p k).Os x') → a = 0 := by
        rintro x' rfl
        rw [hgen_max_bot]
        exact fun a ha => Ideal.mem_bot.mp ha
      rw [← hxg]
      have hxU : x ∈ U := Filter.Eventually.self_of_nhds hU_nhds
      have heqU : gU x ((if h : x ∈ U then (LinearEquiv.ofBijective (gU x) (hgU_bij x h)).symm.toLinearMap else 0) (s_val x)) =
          s_val x := by
        simp only [hxU, ↓reduceDIte]
        exact (LinearEquiv.ofBijective (gU x) (hgU_bij x hxU)).apply_symm_apply _
      rw [← heqU]
      have h0 : (if h : x ∈ U then (LinearEquiv.ofBijective (gU x) (hgU_bij x h)).symm.toLinearMap else 0) (s_val x) = 0 := by
        ext i
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        have hmem : ((if h : x ∈ U then (LinearEquiv.ofBijective (gU x) (hgU_bij x h)).symm.toLinearMap else 0)
            (s_val x)) i ∈ IsLocalRing.maximalIdeal ((P1p k).Os x) :=
          (IsLocalRing.mem_maximalIdeal _).mpr (hno_unit i)
        exact hsub x hxg _ hmem
      rw [h0, map_zero]
    have hreg_s : (M.twist (O1p k)).RegAt (genericPoint (P1p k)) s_val :=
      hs_reg (genericPoint (P1p k))
    have hev : ∀ᶠ z in 𝓝 (genericPoint (P1p k)), s_val z = 0 :=
      hreg_s.eventuallyEq ((M.twist (O1p k)).regAt_zero _) heq_gen
    obtain ⟨U0, hU0_sub, hU0_open, hU0_gen⟩ := mem_nhds_iff.mp hev
    have hcl_U0 : closure (U0 : Set (P1p k)) = Set.univ := by
      have h1 : closure ({genericPoint (P1p k)} : Set (P1p k)) ⊆ closure (U0 : Set (P1p k)) :=
        closure_mono (singleton_subset_iff.mpr hU0_gen)
      have h2 : closure ({genericPoint (P1p k)} : Set (P1p k)) = Set.univ := by
        ext w
        simp only [Set.mem_univ, iff_true]
        exact specializes_iff_mem_closure.mp (genericPoint_specializes w)
      rw [h2] at h1
      exact top_unique h1
    have hy_cl : y ∈ closure (U0 : Set (P1p k)) := by rw [hcl_U0]; trivial
    have hM1 : (M.twist (O1p k)).VBOfRank d := by
      have h := twist_vbOfRank k hM 1
      rwa [zpow_one] at h
    have hy_nhds : ∀ᶠ z in 𝓝 y, s_val z ≠ 0 :=
      eventually_ne_zero_of_vb k hM1 (hs_reg y) hsy
    obtain ⟨V0, hV0_sub, hV0_open, hyV0⟩ := mem_nhds_iff.mp hy_nhds
    obtain ⟨z, hzV0, hzU0⟩ := mem_closure_iff_nhds.mp hy_cl V0 (hV0_open.mem_nhds hyV0)
    exact hV0_sub hzV0 (hU0_sub hzU0)
  have hx_le_gen : x ≤ genericPoint (P1p k) := genericPoint_specializes x
  have hx_lt_gen : x < genericPoint (P1p k) :=
    lt_of_le_not_ge hx_le_gen
      (fun hge => hx_ne_gen (Specializes.antisymm (genericPoint_specializes x) hge).symm.eq)
  have hx_cl : IsClosed ({x} : Set (P1p k)) := by
    have hcl_sub : closure ({x} : Set (P1p k)) ⊆ {x} := by
      intro y hy
      by_contra hne
      have hyx : y ≠ x := fun h => hne (Set.mem_singleton_iff.mpr h)
      have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
      let Z0 : TopologicalSpace.IrreducibleCloseds (P1p k) :=
        { carrier := closure {y}, isIrreducible' := isIrreducible_singleton.closure, isClosed' := isClosed_closure }
      let Z1 : TopologicalSpace.IrreducibleCloseds (P1p k) :=
        { carrier := closure {x}, isIrreducible' := isIrreducible_singleton.closure, isClosed' := isClosed_closure }
      let Z2 : TopologicalSpace.IrreducibleCloseds (P1p k) :=
        { carrier := Set.univ, isIrreducible' := IrreducibleSpace.isIrreducible_univ _, isClosed' := isClosed_univ }
      have hZ01 : Z0 < Z1 := by
        have hsub01 : closure {y} ⊆ closure {x} :=
          (closure_mono (Set.singleton_subset_iff.mpr hy)).trans (by rw [closure_closure])
        refine lt_of_le_not_ge hsub01 fun hle => ?_
        have hx0 : x ∈ closure {y} :=
          (SetLike.le_def.mp hle) (subset_closure (Set.mem_singleton x))
        have hyx' : y ⤳ x := specializes_iff_mem_closure.mpr hx0
        exact hyx (hyx'.antisymm hxy).eq
      have hZ12 : Z1 < Z2 := by
        refine lt_of_le_not_ge (subset_univ _) fun hle => ?_
        have hg1 : genericPoint (P1p k) ∈ closure {x} :=
          hle (show genericPoint (P1p k) ∈ Set.univ from Set.mem_univ _)
        have hge : x ⤳ genericPoint (P1p k) := specializes_iff_mem_closure.mpr hg1
        exact hx_ne_gen (hge.antisymm (genericPoint_specializes x)).eq
      let c : LTSeries (TopologicalSpace.IrreducibleCloseds (P1p k)) :=
        { length := 2
          toFun := ![Z0, Z1, Z2]
          step := fun i => by fin_cases i <;> [exact hZ01; exact hZ12] }
      have hle2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (P1p k) := by
        rw [topologicalKrullDim]
        have h1 : (c.length : WithBot ℕ∞) ≤ krullDim (TopologicalSpace.IrreducibleCloseds (P1p k)) :=
          le_iSup (fun f : LTSeries (TopologicalSpace.IrreducibleCloseds (P1p k)) => (f.length : WithBot ℕ∞)) c
        simpa [c] using h1
      rw [hdim1] at hle2
      exact not_le_of_gt (by norm_num : (1 : WithBot ℕ∞) < 2) hle2
    have hcl_eq : closure ({x} : Set (P1p k)) = {x} :=
      Subset.antisymm hcl_sub subset_closure
    exact hcl_eq ▸ isClosed_closure
  obtain ⟨ℓ, hr_reg, _, hr_span, hr_unit_ne⟩ := exists_closed_hyperplane_P1 k x hx_cl
  let r : (P1p k).Raw := fun z => ℓ.app z ()
  obtain ⟨u, hu_frame⟩ := (O1p k).exists_frame x
  let u_inv : (P1p k).Raw := (u⁻¹).val
  let u_val_x : (P1p k).Os x := u.val x
  let u_inv_x : (P1p k).Os x := (u⁻¹).val x
  let g_raw : (P1p k).Raw := fun z => u_inv z * r z
  have h1_u : u_val_x * u_inv_x = 1 :=
    congrFun (congrArg Units.val (mul_inv_cancel u)) x
  have hg_span : Ideal.span ({g_raw x} : Set ((P1p k).Os x)) =
      IsLocalRing.maximalIdeal ((P1p k).Os x) := by
    have hux : IsUnit u_val_x := LineBundle.isUnit_apply u x
    have hru : r x = u_val_x * g_raw x := by
      change r x = u_val_x * (u_inv_x * r x)
      rw [← mul_assoc, h1_u, one_mul]
    apply le_antisymm
    · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      change g_raw x ∈ IsLocalRing.maximalIdeal ((P1p k).Os x)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hgu
      have hru' : IsUnit (r x) := hru ▸ hux.mul hgu
      exact (IsLocalRing.maximalIdeal.isMaximal ((P1p k).Os x)).ne_top
        (Ideal.eq_top_of_isUnit_mem _ (hr_span ▸ Ideal.mem_span_singleton.mpr hru'.dvd) hru')
    · intro z hz
      rw [← hr_span, Ideal.mem_span_singleton] at hz
      obtain ⟨a, rfl⟩ := hz
      rw [Ideal.mem_span_singleton]
      exact ⟨u_val_x * a, by change r x * a = g_raw x * (u_val_x * a); rw [hru]; ring⟩
  let m_near : M.Raw := fun z => u_inv z • s_val z
  have hm_near_reg : M.RegAt x m_near :=
    hu_frame.twist_iff.mp (hs_reg x)
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU_nhds
  let eU : ∀ z : P1p k, (Fin d →₀ (P1p k).Os z) →ₗ[(P1p k).Os z] M z := fun z =>
    if hz : z ∈ U then gU z else 0
  let eU_symm : ∀ z : P1p k, M z →ₗ[(P1p k).Os z] (Fin d →₀ (P1p k).Os z) := fun z =>
    if hz : z ∈ U then (LinearEquiv.ofBijective (gU z) (hgU_bij z hz)).symm.toLinearMap else 0
  have heU_reg : ((P1p k).𝒪.free (Fin d)).HomRegOn M {z | z ∈ V} eU := fun z hz s hs =>
    (hgU_reg (hVU hz) hs).congr (by
      filter_upwards [hVopen.mem_nhds hz] with w hw
      simp [eU, hVU hw])
  have hc_near_x : ∀ i : Fin d, eU_symm x (m_near x) i ∈ IsLocalRing.maximalIdeal ((P1p k).Os x) := by
    intro i
    have hm_eq : m_near x = u_inv_x • s_val x := rfl
    rw [hm_eq, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hmem_i : eU_symm x (s_val x) i ∈ IsLocalRing.maximalIdeal ((P1p k).Os x) :=
      (IsLocalRing.mem_maximalIdeal _).mpr (hno_unit i)
    exact Ideal.mul_mem_left _ _ hmem_i
  have hdiv_a : ∀ i : Fin d, ∃ a : (P1p k).Os x, g_raw x * a = eU_symm x (m_near x) i := fun i => by
    have h0_mem : eU_symm x (m_near x) i ∈ IsLocalRing.maximalIdeal ((P1p k).Os x) := hc_near_x i
    rw [← hg_span, Ideal.mem_span_singleton] at h0_mem
    obtain ⟨a, ha'⟩ := h0_mem
    exact ⟨a, ha'.symm⟩
  choose a ha using hdiv_a
  let a_raw : Fin d → (P1p k).Raw := fun i z =>
    ((Sheets.exists_regAt (a := (P1p k).𝒪.sheets) (a i)).choose z : (P1p k).Os z)
  have ha_raw_reg : ∀ i, (P1p k).𝒪.RegAt x (a_raw i) := fun i =>
    (Sheets.exists_regAt (a := (P1p k).𝒪.sheets) (a i)).choose_spec.1
  have ha_raw_x : ∀ i, a_raw i x = a i := fun i =>
    (Sheets.exists_regAt (a := (P1p k).𝒪.sheets) (a i)).choose_spec.2
  let tx : M.Raw := fun z => ∑ i : Fin d, a_raw i z • eU z (Finsupp.single i 1)
  have htx_reg : M.RegAt x tx := by
    have hterm : ∀ i : Fin d, M.RegAt x (fun z => a_raw i z • eU z (Finsupp.single i 1)) := fun i =>
      (ha_raw_reg i).smul (heU_reg hxV ((P1p k).𝒪.free_regAt_single_one x i))
    have hsum : M.RegAt x (fun z => ∑ i : Fin d, a_raw i z • eU z (Finsupp.single i 1)) := by
      have h : ∀ s : Finset (Fin d), M.RegAt x (fun z => ∑ i ∈ s, a_raw i z • eU z (Finsupp.single i 1)) := by
        intro s
        induction s using Finset.induction with
        | empty => exact (M.regAt_zero x).congr (Eventually.of_forall fun _ => rfl)
        | @insert j s' hj ih =>
          have heq : (fun z => ∑ i ∈ insert j s', a_raw i z • eU z (Finsupp.single i 1)) =
              fun z => a_raw j z • eU z (Finsupp.single j 1) +
                ∑ i ∈ s', a_raw i z • eU z (Finsupp.single i 1) :=
            funext fun z => Finset.sum_insert hj
          rw [heq]; exact (hterm j).add ih
      exact h Finset.univ
    exact hsum
  have hnear_x : ∀ᶠ z in 𝓝 x, r z • tx z = s_val z := by
    have hrt_reg : (M.twist (O1p k)).RegAt x (fun z => r z • tx z) :=
      (hr_reg x).smul_twist htx_reg
    refine hrt_reg.eventuallyEq (hs_reg x) ?_
    have hm_decomp : m_near x = ∑ i : Fin d, eU_symm x (m_near x) i • eU x (Finsupp.single i 1) := by
      have heqU : eU x (eU_symm x (m_near x)) = m_near x := by
        dsimp only [eU, eU_symm]
        have hxU : x ∈ U := Filter.Eventually.self_of_nhds hU_nhds
        have h1 : (if h : x ∈ U then gU x else 0) = gU x := by simp [hxU]
        have h2 : (if h : x ∈ U then (LinearEquiv.ofBijective (gU x) (hgU_bij x hxU)).symm.toLinearMap else 0) =
            (LinearEquiv.ofBijective (gU x) (hgU_bij x hxU)).symm.toLinearMap := by simp [hxU]
        rw [h1, h2]
        exact (LinearEquiv.ofBijective (gU x) (hgU_bij x hxU)).apply_symm_apply _
      conv_lhs => rw [← heqU]
      have hfsum : eU_symm x (m_near x) =
          ∑ i : Fin d, (eU_symm x (m_near x) i) • Finsupp.single i (1 : (P1p k).Os x) := by
        ext j; simp
      conv_lhs => rw [hfsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_smul (eU x) _ _
    have hg_m : g_raw x • tx x = m_near x := by
      conv_rhs => rw [hm_decomp]
      dsimp only [tx]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ha_raw_x i, ha i]
    have hru : r x = u_val_x * g_raw x := by
      change r x = u_val_x * (u_inv_x * r x)
      rw [← mul_assoc, h1_u, one_mul]
    change r x • tx x = s_val x
    rw [hru, mul_smul, hg_m]
    change u_val_x • (u_inv_x • s_val x) = s_val x
    rw [← mul_smul, h1_u, one_smul]
  let t_raw : M.Raw := fun z =>
    if hz : IsUnit (r z) then (((hz.unit⁻¹ : ((P1p k).Os z)ˣ) : (P1p k).Os z) • s_val z) else tx z
  have ht_eq_tx_nhdsWithin : ∀ᶠ w in 𝓝[≠] x, t_raw w = tx w := by
    have hmem_compl : ∀ᶠ w in 𝓝[≠] x, w ≠ x := eventually_nhdsWithin_of_forall fun _ hw => hw
    have hnear_w : ∀ᶠ w in 𝓝[≠] x, r w • tx w = s_val w := nhdsWithin_le_nhds hnear_x
    filter_upwards [hmem_compl, hnear_w] with w hw_ne hrel
    have hunit_w : IsUnit (r w) := hr_unit_ne w hw_ne
    have htw : t_raw w = (((hunit_w.unit⁻¹ : ((P1p k).Os w)ˣ) : (P1p k).Os w) • s_val w) := by
      simp [t_raw, hunit_w]
    rw [htw, ← hrel, smul_smul]
    have h1 : ((hunit_w.unit⁻¹ : ((P1p k).Os w)ˣ) : (P1p k).Os w) * r w = 1 :=
      Units.inv_mul hunit_w.unit
    change (((hunit_w.unit⁻¹ : ((P1p k).Os w)ˣ) : (P1p k).Os w) * r w) • tx w = tx w
    rw [h1, one_smul]
  have ht_eq_tx_nhds : ∀ᶠ w in 𝓝 x, tx w = t_raw w := by
    rw [eventually_nhdsWithin_iff] at ht_eq_tx_nhdsWithin
    filter_upwards [ht_eq_tx_nhdsWithin] with w hw
    by_cases hwx : w = x
    · subst hwx
      have hnu_x : ¬ IsUnit (r w) := fun hu =>
        (IsLocalRing.maximalIdeal.isMaximal ((P1p k).Os w)).ne_top
          (Ideal.eq_top_of_isUnit_mem (IsLocalRing.maximalIdeal ((P1p k).Os w))
            (hr_span ▸ Ideal.mem_span_singleton.mpr hu.dvd) hu)
      simp [t_raw, hnu_x]
    · exact (hw hwx).symm
  have ht_reg : ∀ z : P1p k, M.RegAt z t_raw := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      exact htx_reg.congr ht_eq_tx_nhds
    · have hunit_z : IsUnit (r z) := hr_unit_ne z hzx
      obtain ⟨s_inv, hs_inv_reg, hs_inv_mul⟩ := (hr_reg z).exists_inv hunit_z
      let s_inv_os : (P1p k).Raw := s_inv
      have hreg_smul0 : ((M.twist (O1p k)).twist (O1p k)⁻¹).RegAt z (fun w => s_inv w • s_val w) :=
        hs_inv_reg.smul_twist (hs_reg z)
      have hreg_smul1 : M.TwRegAt ((O1p k)⁻¹ * O1p k) z (fun w => s_inv w • s_val w) :=
        ModSh.twist_twist_regAt.mp hreg_smul0
      have hreg_smul : M.RegAt z (fun w => s_inv w • s_val w) := by
        rwa [inv_mul_cancel, ModSh.twRegAt_one] at hreg_smul1
      have hs_inv_z : s_inv_os z = ((hunit_z.unit⁻¹ : ((P1p k).Os z)ˣ) : (P1p k).Os z) := by
        let : IsDomain ((P1p k).Os z) := inferInstance
        have h1 : r z * s_inv_os z = 1 := hs_inv_mul.self_of_nhds
        have h2 : r z * s_inv_os z = r z * ((hunit_z.unit⁻¹ : ((P1p k).Os z)ˣ) : (P1p k).Os z) :=
          h1.trans (Units.mul_inv hunit_z.unit).symm
        exact mul_left_cancel₀ hunit_z.ne_zero h2
      have hunit_inv : ∀ᶠ w in 𝓝 z, IsUnit (s_inv w) :=
        hs_inv_reg.eventually_isUnit (by
          change IsUnit (s_inv_os z)
          rw [hs_inv_z]
          exact (hunit_z.unit⁻¹ : ((P1p k).Os z)ˣ).isUnit)
      have heq_z : ∀ᶠ w in 𝓝 z, s_inv w • s_val w = t_raw w := by
        filter_upwards [hunit_inv, hs_inv_mul] with w hw_inv h1
        have h1' : r w * s_inv_os w = 1 := h1
        have hmul_u : IsUnit (r w * s_inv_os w) := h1'.symm ▸ isUnit_one
        have hrw_unit : IsUnit (r w) := isUnit_of_mul_isUnit_left hmul_u
        have htw : t_raw w = (((hrw_unit.unit⁻¹ : ((P1p k).Os w)ˣ) : (P1p k).Os w) • s_val w) := by
          simp [t_raw, hrw_unit]
        rw [htw]
        have hinv_os' : r w * ((hrw_unit.unit⁻¹ : ((P1p k).Os w)ˣ) : (P1p k).Os w) = 1 :=
          Units.mul_inv hrw_unit.unit
        have hs_inv_eq : s_inv_os w = ((hrw_unit.unit⁻¹ : ((P1p k).Os w)ˣ) : (P1p k).Os w) := by
          have : IsDomain ((P1p k).Os w) := inferInstance
          exact mul_left_cancel₀ hrw_unit.ne_zero ((show r w * s_inv_os w = 1 from h1').trans hinv_os'.symm)
        change s_inv_os w • s_val w = _
        rw [hs_inv_eq]
      exact hreg_smul.congr heq_z
  let t : M.Sections := Sheets.mkGlobal M.sheets t_raw (Sheets.global_of_regAt ht_reg)
  have ht_zero : t = 0 := Subsingleton.elim t 0
  have hsy_zero : s_val y = 0 := by
    have h1 : r y • t.app y () = s_val y := by
      have hty : t.app y () = t_raw y := rfl
      rw [hty]
      by_cases hy_unit : IsUnit (r y)
      · have hty' : t_raw y = (((hy_unit.unit⁻¹ : ((P1p k).Os y)ˣ) : (P1p k).Os y) • s_val y) := by
          simp [t_raw, hy_unit]
        rw [hty', smul_smul]
        have hmul1 : r y * (hy_unit.unit⁻¹ : ((P1p k).Os y)ˣ) = 1 :=
          Units.mul_inv hy_unit.unit
        rw [hmul1, one_smul]
      · have hyx : y = x := by
          by_contra hne
          exact hy_unit (hr_unit_ne y hne)
        subst hyx
        have htx : t_raw y = tx y := by
          simp [t_raw, hy_unit]
        rw [htx]
        exact hnear_x.self_of_nhds
    rw [← h1, ht_zero]
    have h0 : (0 : M.Sections).app y () = 0 := rfl
    rw [h0, smul_zero]
  exact hsy hsy_zero

/-- Helper: given a global section `s` of a vector bundle `M` of rank `d` on `ℙ¹_k`
such that at every point `x` some coordinate of `s.app x ()` is a unit in `(P1p k).Os x`,
the map `u : 𝒪_{ℙ¹} ⟶ M` (`r ↦ r • s`) is injective and its quotient `u.range.quotient`
is a vector bundle of rank `d - 1`. -/
theorem quotient_VBOfRank_of_nowhere_vanishing
    {M : ModSh (P1p k).𝒪} {d : ℕ} (hM : M.VBOfRank d)
    (s : M.Sections)
    (hs_unit : ∀ (x : P1p k) (U : Set (P1p k)) (_hU : U ∈ 𝓝 x)
      (g : ∀ y : P1p k, (Fin d →₀ (P1p k).Os y) →ₗ[(P1p k).Os y] M y)
      (_hg_reg : ((P1p k).𝒪.free (Fin d)).HomRegOn M U g)
      (hg : ∀ y ∈ U, Function.Bijective (g y)),
      ∃ i : Fin d,
        IsUnit ((if h : x ∈ U then (LinearEquiv.ofBijective (g x) (hg x h)).symm.toLinearMap else 0)
          (s.app x ()) i)) :
    ∃ u : (1 : (P1p k).Line).toMod.Hom M,
      (∀ x (r : (P1p k).Os x), u x r = (r : (P1p k).Os x) • s.app x ()) ∧
      (∀ x, Function.Injective (u x)) ∧
      u.range.quotient.VBOfRank (d - 1) := by
  let s_val : M.Raw := fun z => s.app z ()
  have hs_reg : ∀ z : P1p k, M.RegAt z s_val := fun z =>
    ⟨⊤, trivial, s.isGlobal ⊤⟩
  let u_stalk : ∀ x : P1p k, (1 : (P1p k).Line).toMod x →ₗ[(P1p k).Os x] M x := fun x =>
    LinearMap.toSpanSingleton ((P1p k).Os x) (M x) (s_val x)
  have hu_good : (1 : (P1p k).Line).toMod.sheets.Map M.sheets (fun x => u_stalk x) := by
    have hgen1 : ModSh.Generates (1 : (P1p k).Line).toMod (1 : (P1p k).Line).toMod.sheets
        (fun _ v => v) := ModSh.Generates.self _
    rw [ModSh.Generates.map_iff hgen1 M (fun x => u_stalk x)]
    intro U t ht
    exact M.good_smul ht (s.isGlobal U)
  let u : (1 : (P1p k).Line).toMod.Hom M :=
    { stalk := u_stalk
      good := hu_good }
  have hu_apply : ∀ x (r : (P1p k).Os x), u x r = (r : (P1p k).Os x) • s_val x := fun _ _ => rfl
  have hu_inj : ∀ x, Function.Injective (u x) := by
    intro x r₁ r₂ h
    let : IsDomain ((P1p k).Os x) := inferInstance
    obtain ⟨U, hU_nhds, gM, hgM_reg, hgM_bij⟩ := hM x
    obtain ⟨j, hj⟩ := hs_unit x U hU_nhds gM hgM_reg hgM_bij
    let a₁ : (P1p k).Os x := r₁
    let a₂ : (P1p k).Os x := r₂
    by_contra hne
    have hsub0 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
    have h0 : (a₁ - a₂) • s_val x = 0 := by
      have h' : (a₁ : (P1p k).Os x) • s_val x = (a₂ : (P1p k).Os x) • s_val x := h
      rw [sub_smul, h', sub_self]
    have hxU : x ∈ U := Filter.Eventually.self_of_nhds hU_nhds
    let e_symm : M x →ₗ[(P1p k).Os x] (Fin d →₀ (P1p k).Os x) :=
      (LinearEquiv.ofBijective (gM x) (hgM_bij x hxU)).symm.toLinearMap
    have hrepr0 : e_symm ((a₁ - a₂) • s_val x) = 0 := by rw [h0, map_zero]
    rw [map_smul] at hrepr0
    have hj0 : (a₁ - a₂) * e_symm (s_val x) j = 0 := by
      have := congrArg (fun f : Fin d →₀ (P1p k).Os x => f j) hrepr0
      simpa [Finsupp.smul_apply, smul_eq_mul] using this
    have hj_eq : e_symm (s_val x) j =
        ((if h : x ∈ U then (LinearEquiv.ofBijective (gM x) (hgM_bij x h)).symm.toLinearMap else 0) (s.app x ())) j := by
      simp [e_symm, s_val, hxU]
    rw [hj_eq] at hj0
    exact hsub0 ((IsUnit.mul_left_eq_zero hj).mp hj0)
  refine ⟨u, hu_apply, hu_inj, ?_⟩
  intro x
  obtain ⟨U, hU_nhds, gM, hgM_reg, hgM_bij⟩ := hM x
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU_nhds
  let eU : ∀ z, (Fin d →₀ (P1p k).Os z) →ₗ[(P1p k).Os z] M z := fun z =>
    if hz : z ∈ U then gM z else 0
  let eU_symm : ∀ z, M z →ₗ[(P1p k).Os z] (Fin d →₀ (P1p k).Os z) := fun z =>
    if hz : z ∈ U then (LinearEquiv.ofBijective (gM z) (hgM_bij z hz)).symm.toLinearMap else 0
  have heU_reg : ((P1p k).𝒪.free (Fin d)).HomRegOn M {z | z ∈ V} eU := fun z hz s hs =>
    (hgM_reg (hVU hz) hs).congr (by
      filter_upwards [hVopen.mem_nhds hz] with w hw
      simp [eU, hVU hw])
  have he_symm_regOn : M.HomRegOn ((P1p k).𝒪.free (Fin d)) {z | z ∈ V} eU_symm :=
    fun z hz s hs => heU_reg.reflect hz (s := fun w => eU_symm w (s w))
      (Filter.eventually_of_mem (hVopen.mem_nhds hz) fun w hw => by
        dsimp only [eU]
        simp only [hVU hw, ↓reduceDIte]
        exact (hgM_bij w (hVU hw)).1)
      (hs.congr (by
        filter_upwards [hVopen.mem_nhds hz] with w hw
        dsimp only [eU, eU_symm]
        simp only [hVU hw, ↓reduceDIte]
        exact ((LinearEquiv.ofBijective (gM w) (hgM_bij w (hVU hw))).apply_symm_apply (s w)).symm))
  obtain ⟨i₀, hc0_unit⟩ := hs_unit x U hU_nhds gM hgM_reg hgM_bij
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun hd0 => by subst hd0; exact Fin.elim0 i₀)
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  subst hd'
  let c_reg : (P1p k).Raw := fun z => eU_symm z (s_val z) i₀
  have hcM_all : ∀ j : Fin (d' + 1), (P1p k).𝒪.RegAt x (fun z => eU_symm z (s_val z) j) := fun j =>
    ((P1p k).𝒪.free_regAt_iff_of_finite.mp (he_symm_regOn hxV (hs_reg x))) j
  have hc_reg : (P1p k).𝒪.RegAt x c_reg := hcM_all i₀
  have hc_reg_x : c_reg x = eU_symm x (s_val x) i₀ := rfl
  have hc_unit_nhds : ∀ᶠ w in 𝓝 x, IsUnit (c_reg w) :=
    hc_reg.eventually_isUnit (hc_reg_x.symm ▸ hc0_unit)
  let emb : Fin d' → Fin (d' + 1) := i₀.succAbove
  have hemb_ne : ∀ j : Fin d', emb j ≠ i₀ := fun j => Fin.succAbove_ne i₀ j
  have hemb_inj : Function.Injective emb := Fin.succAbove_right_injective
  let ι_fun : ∀ z : P1p k, (Fin d' →₀ (P1p k).Os z) →ₗ[(P1p k).Os z] (Fin (d' + 1) →₀ (P1p k).Os z) :=
    fun z =>
      { toFun := fun f => ∑ j : Fin d', f j • Finsupp.single (emb j) (1 : (P1p k).Os z)
        map_add' := fun f₁ f₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r f => by
          ext t
          simp only [RingHom.id_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
            Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_smul, Pi.smul_apply,
            Finset.mul_sum, mul_assoc] }
  let S_fun : ∀ z : P1p k, (Fin d' →₀ (P1p k).Os z) →ₗ[(P1p k).Os z] M z := fun z =>
    { toFun := fun f => eU z (ι_fun z f)
      map_add' := fun f₁ f₂ => by simp only [map_add]
      map_smul' := fun r f => by simp only [map_smul, RingHom.id_apply] }
  let gQ_fun : ∀ z : P1p k, (Fin d' →₀ (P1p k).Os z) →ₗ[(P1p k).Os z] u.range.quotient z :=
    fun z => if _hzU : z ∈ U then (u.range.mkQ z).comp (S_fun z) else 0
  obtain ⟨W, hW_sub, hW_open, hxW⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hU_nhds (hVopen.mem_nhds hxV)) hc_unit_nhds)
  have hW_subU : ∀ z ∈ W, z ∈ U := fun z hz => (hW_sub hz).1.1
  have hW_subV : ∀ z ∈ W, z ∈ {w | w ∈ V} := fun z hz => (hW_sub hz).1.2
  have hι_regOn : ((P1p k).𝒪.free (Fin d')).HomRegOn ((P1p k).𝒪.free (Fin (d' + 1))) Set.univ ι_fun := by
    intro z _ s hs
    rw [(P1p k).𝒪.free_regAt_iff_of_finite]
    intro j
    by_cases hj : ∃ l : Fin d', emb l = j
    · obtain ⟨l₀, hl₀⟩ := hj
      have hsl : (P1p k).𝒪.RegAt z (fun w => s w l₀) :=
        ((P1p k).𝒪.free_regAt_iff_of_finite.mp hs) l₀
      refine hsl.congr (Eventually.of_forall fun w => ?_)
      change s w l₀ = (ι_fun w (s w)) j
      dsimp only [ι_fun, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single l₀
        (fun l _ hne => by
          have hne_j : emb l ≠ j := fun h => hne (hemb_inj (h.trans hl₀.symm))
          simp only [Finsupp.single_apply, hne_j, ↓reduceIte, mul_zero])
        (fun hl => (hl (Finset.mem_univ l₀)).elim)]
      simp only [Finsupp.single_apply, hl₀, ↓reduceIte, mul_one]
    · refine ((P1p k).𝒪.regAt_zero z).congr (Eventually.of_forall fun w => ?_)
      change 0 = (ι_fun w (s w)) j
      dsimp only [ι_fun, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
      symm
      exact Finset.sum_eq_zero fun l _ => by
        have hne_j : emb l ≠ j := fun h => hj ⟨l, h⟩
        simp only [Finsupp.single_apply, hne_j, ↓reduceIte, mul_zero]
  have hgQ_reg : ((P1p k).𝒪.free (Fin d')).HomRegOn u.range.quotient W gQ_fun := by
    intro z hzW s hs
    have hzU : z ∈ U := hW_subU z hzW
    have hzV : z ∈ {w | w ∈ V} := hW_subV z hzW
    have hι_s : ((P1p k).𝒪.free (Fin (d' + 1))).RegAt z (fun w => ι_fun w (s w)) :=
      hι_regOn (Set.mem_univ z) hs
    have hS_s : M.RegAt z (fun w => S_fun w (s w)) :=
      heU_reg hzV hι_s
    have hmk_reg := u.range.mkQ.homRegAt z
    have hmk_s : u.range.quotient.RegAt z (fun w => u.range.mkQ w (S_fun w (s w))) :=
      hmk_reg.self_of_nhds hS_s
    refine hmk_s.congr ?_
    filter_upwards [hW_open.mem_nhds hzW] with w hw
    dsimp only [gQ_fun]
    simp only [hW_subU w hw, ↓reduceDIte, LinearMap.comp_apply]
  have hgQ_bij : ∀ z ∈ W, Function.Bijective (gQ_fun z) := by
    intro z hzW
    have hzU : z ∈ U := hW_subU z hzW
    have hcz : IsUnit (c_reg z) := (hW_sub hzW).2
    have heU_eq : ∀ v : M z, eU z (eU_symm z v) = v := fun v => by
      dsimp only [eU, eU_symm]
      have h1 : (if h : z ∈ U then gM z else 0) = gM z := by simp [hzU]
      have h2 : (if h : z ∈ U then (LinearEquiv.ofBijective (gM z) (hgM_bij z hzU)).symm.toLinearMap else 0) =
          (LinearEquiv.ofBijective (gM z) (hgM_bij z hzU)).symm.toLinearMap := by simp [hzU]
      rw [h1, h2]
      exact (LinearEquiv.ofBijective (gM z) (hgM_bij z hzU)).apply_symm_apply v
    have hsymm_eU : ∀ f, eU_symm z (eU z f) = f := fun f =>
      (hgM_bij z hzU).1 (by simpa [eU, hzU] using heU_eq (eU z f))
    have hS_eval : ∀ (f : Fin d' →₀ (P1p k).Os z) (j : Fin (d' + 1)),
        eU_symm z (S_fun z f) j = if h : ∃ l : Fin d', emb l = j then f h.choose else 0 := by
      intro f j
      change eU_symm z (eU z (ι_fun z f)) j = _
      rw [hsymm_eU]
      dsimp only [ι_fun, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hj : ∃ l : Fin d', emb l = j
      · have ⟨l₀, hl₀⟩ := hj
        simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single l₀
          (fun l _ hne => by
            have hne_j : emb l ≠ j := fun h => hne (hemb_inj (h.trans hl₀.symm))
            simp only [Finsupp.single_apply, hne_j, ↓reduceIte, mul_zero])
          (fun hl => (hl (Finset.mem_univ l₀)).elim)]
        have hch : hj.choose = l₀ := hemb_inj (hj.choose_spec.trans hl₀.symm)
        rw [hch]
        simp only [Finsupp.single_apply, hl₀, ↓reduceIte, mul_one]
      · simp only [hj, ↓reduceDIte]
        exact Finset.sum_eq_zero fun l _ => by
          have hne_j : emb l ≠ j := fun h => hj ⟨l, h⟩
          simp only [Finsupp.single_apply, hne_j, ↓reduceIte, mul_zero]
    constructor
    · intro f₁ f₂ hf
      have hsub : gQ_fun z (f₁ - f₂) = 0 := by rw [map_sub, hf, sub_self]
      have hmem : S_fun z (f₁ - f₂) ∈ LinearMap.range (u z) := by
        have h0 : u.range.mkQ z (S_fun z (f₁ - f₂)) = 0 := by
          dsimp only [gQ_fun] at hsub
          simp only [hzU, ↓reduceDIte, LinearMap.comp_apply] at hsub
          exact hsub
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
      obtain ⟨(t : (P1p k).Os z), ht⟩ := hmem
      have hu_eval : eU_symm z (u z t) i₀ = t * c_reg z := by
        change eU_symm z (t • s_val z) i₀ = t * eU_symm z (s_val z) i₀
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hti₀ : t * c_reg z = 0 := by
        have h1 := congrArg (fun v => eU_symm z v i₀) ht
        have hno_i₀ : ¬ ∃ l : Fin d', emb l = i₀ := by rintro ⟨l, hl⟩; exact hemb_ne l hl
        rw [hu_eval, hS_eval (f₁ - f₂) i₀] at h1
        simp only [hno_i₀, ↓reduceDIte] at h1
        exact h1
      have ht0 : t = 0 := (IsUnit.mul_left_eq_zero hcz).mp hti₀
      have hS0 : S_fun z (f₁ - f₂) = 0 := by rw [← ht, ht0, map_zero]
      ext l
      have h1 := congrArg (fun v => eU_symm z v (emb l)) hS0
      have hexl : ∃ l' : Fin d', emb l' = emb l := ⟨l, rfl⟩
      rw [hS_eval (f₁ - f₂) (emb l), map_zero, Finsupp.zero_apply] at h1
      simp only [hexl, ↓reduceDIte] at h1
      have hch : hexl.choose = l := hemb_inj hexl.choose_spec
      rw [hch] at h1
      exact sub_eq_zero.mp h1
    · intro q
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (u z)) q
      let t : (P1p k).Os z := (↑hcz.unit⁻¹ : (P1p k).Os z) * eU_symm z v i₀
      let f_vec : Fin d' → (P1p k).Os z := fun l =>
        eU_symm z v (emb l) - t * eU_symm z (s_val z) (emb l)
      refine ⟨Finsupp.equivFunOnFinite.symm f_vec, ?_⟩
      rw [← hv]
      dsimp only [gQ_fun]
      simp only [hzU, ↓reduceDIte, LinearMap.comp_apply]
      have hdir : v - u z t = S_fun z (Finsupp.equivFunOnFinite.symm f_vec) := by
        have hu_map : eU_symm z (u z t) = t • eU_symm z (s_val z) :=
          map_smul (eU_symm z) t (s_val z)
        have h1 : eU_symm z (v - u z t) = eU_symm z (S_fun z (Finsupp.equivFunOnFinite.symm f_vec)) := by
          ext j
          rw [map_sub, Finsupp.sub_apply, hu_map, Finsupp.smul_apply, smul_eq_mul, hS_eval]
          by_cases hj : j = i₀
          · subst hj
            have hno_i₀ : ¬ ∃ l : Fin d', emb l = j := by rintro ⟨l, hl⟩; exact hemb_ne l hl
            simp only [hno_i₀, ↓reduceDIte]
            change eU_symm z v j - t * c_reg z = 0
            dsimp only [t]
            rw [mul_assoc, mul_comm (eU_symm z v j), ← mul_assoc,
              show (↑hcz.unit⁻¹ : (P1p k).Os z) * c_reg z = 1 from Units.inv_mul hcz.unit, one_mul,
              sub_self]
          · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hj
            have hex : ∃ l' : Fin d', emb l' = j := ⟨l, hl⟩
            simp only [hex, ↓reduceDIte]
            let l₀ : Fin d' := hex.choose
            have hch : emb l₀ = j := hex.choose_spec
            change eU_symm z v j - t * eU_symm z (s_val z) j = f_vec l₀
            simp only [f_vec, hch]
        have h2 := congrArg (eU z) h1
        rwa [heU_eq, heU_eq] at h2
      have hmk0 : u.range.mkQ z (u z t) = 0 :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range (u z))).mpr (LinearMap.mem_range_self (u z) t)
      change u.range.mkQ z (S_fun z (Finsupp.equivFunOnFinite.symm f_vec)) = u.range.mkQ z v
      rw [← hdir, map_sub, hmk0, sub_zero]
  exact ⟨W, hW_open.mem_nhds hxW, gQ_fun, hgQ_reg, hgQ_bij⟩

end DML.BoundedFamilyMain.P1Vanish
