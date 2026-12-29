import BoundedFamilyMain
import BFM_P1Vanish
import BFM_CurveVanish
import BFM_CurveVanish2

/-!
# Bounded-degree curve families closure (`lem:boundedfamily`, §13)
Combines `BoundedFamily`, `BoundedFamilyMain`, `BFM_P1Vanish`, `BFM_CurveVanish`, and
`BFM_CurveVanish2` to prove `lem:boundedfamily` (`main.tex`, §13, lines 2555–2631) in
`DML.Sparse` / `Set.Finite` form ready for `RapidDML.lean`.
-/

noncomputable section

namespace DML.BoundedFamilyClosure

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter TopologicalSpace Order
open scoped Topology Classical
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.BoundedFamily DML.BoundedFamilyMain DML.BoundedFamilyMain.P1Vanish DML.BoundedFamilyMain.CurveVanish ModSh

private local instance (R : Type) [CommRing R] (x : Sp R) : x.asIdeal.IsPrime := x.isPrime
private local instance (R : Type) [CommRing R] (x : Sp R) : Algebra R ((Sp R).Os x) := ((Sp R).ptOs x).toRingHom.toAlgebra
private local instance (R : Type) [CommRing R] (x : Sp R) : IsLocalization.AtPrime ((Sp R).Os x) x.asIdeal := Sp.isLocalization_ptOs x
private abbrev P2p (k : Type) [Field k] := Sp k ⨯ PSpace (Fin 3)
private abbrev π2p (k : Type) [Field k] : P2p k ⟶ Sp k := prod.fst
private abbrev O2p (k : Type) [Field k] : (P2p k).Line := PSpace.relO1 (Sp k) (Fin 3)
private local instance (k : Type) [Field k] : AlgebraicGeometry.IsIntegral (P2p k) := (π2p k).isIntegral_of_smooth
private lemma plane2p_dim (k : Type) [Field k] : topologicalKrullDim (P2p k) = 2 := by simpa [P2p] using PSpace.dim k (Fin 3)
private lemma subsingleton_of_exact_zero {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C} (he : Function.Exact f g)
    (hA : Subsingleton A) (hC : Subsingleton C) : Subsingleton B := Cx.zero_of_exact_zero he hA hC
section P1Splitting

variable (k : Type) [Field k]

private lemma p1IsIntegral_c : AlgebraicGeometry.IsIntegral (P1p k) := (π1p k).isIntegral_of_smooth
attribute [local instance] p1IsIntegral_c
private lemma p1Noetherian_c : IsLocallyNoetherian (P1p k) := QC.Plane.locally_noetherian k (Fin 2)
attribute [local instance] p1Noetherian_c

private lemma span_X_isMaximal_poly : (Ideal.span ({Polynomial.X} : Set (Polynomial k))).IsMaximal := by
  rw [Ideal.isMaximal_iff]; refine ⟨fun h1 => by obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1; have h0 := congrArg (Polynomial.eval 0) hq; simp at h0, fun J p hsub hpQ hpJ => ?_⟩
  have hXJ : Polynomial.X ∈ J := hsub (Ideal.subset_span (Set.mem_singleton _))
  have hp0 : p.coeff 0 ≠ 0 := fun h0 => hpQ (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0))
  have hdecomp : p = Polynomial.C (p.coeff 0) + Polynomial.X * Polynomial.divX p := by
    have h := (Polynomial.X_mul_divX_add p).symm; rw [add_comm] at h; exact h
  have hC_mem : Polynomial.C (p.coeff 0) ∈ J := by
    have hXp : Polynomial.X * Polynomial.divX p ∈ J := mul_comm (Polynomial.divX p) Polynomial.X ▸ Ideal.mul_mem_left J (Polynomial.divX p) hXJ
    rw [eq_sub_of_add_eq hdecomp.symm]; exact J.sub_mem hpJ hXp
  rw [show (1 : Polynomial k) = Polynomial.C (p.coeff 0)⁻¹ * Polynomial.C (p.coeff 0) by rw [← map_mul, inv_mul_cancel₀ hp0, map_one]]
  exact Ideal.mul_mem_left J (Polynomial.C (p.coeff 0)⁻¹) hC_mem
/-- Ring isomorphism `k[X₁] ≃+* k[T]` for the degree-0 chart of `ℙ¹_k`. -/
private def chart0PolyEquiv (k : Type) [Field k] :
    MvPolynomial { j : Fin 2 // j ≠ (0 : Fin 2) } k ≃+* Polynomial k :=
  let j1 : { j : Fin 2 // j ≠ (0 : Fin 2) } := ⟨(1 : Fin 2), by decide⟩
  { toFun := MvPolynomial.aeval (fun _ => Polynomial.X)
    invFun := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X j1)
    left_inv := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p₁ j ih =>
        have hj : j = j1 := Subtype.ext (by omega); subst hj
        simp only [map_mul, MvPolynomial.aeval_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, ih]
    right_inv := fun q => by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        change MvPolynomial.aeval (fun _ => Polynomial.X) (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X j1) (p₁ + p₂)) = p₁ + p₂
        rw [map_add, map_add, ih₁, ih₂]
      | monomial n a =>
        change MvPolynomial.aeval (fun _ => Polynomial.X) (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X j1) (Polynomial.monomial n a)) = Polynomial.monomial n a
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
    map_mul' := fun _ _ => map_mul _ _ _, map_add' := fun _ _ => map_add _ _ _ }
private lemma chart0_isDomain (k : Type) [Field k] :
    ∀ a b : Γ(P1p k, PSpace.relChart (Sp k) (0 : Fin 2)), a * b = 0 → a = 0 ∨ b = 0 := by
  let e0 : Γ(P1p k, PSpace.relChart (Sp k) (0 : Fin 2)) ≃+* Polynomial k :=
    (PSpace.relChartSpecEquiv (CommRingCat.of k) (0 : Fin 2)).symm.trans (chart0PolyEquiv k)
  intro a b hab
  rcases mul_eq_zero.mp (by rw [← map_mul e0, hab, map_zero e0] : e0 a * e0 b = 0) with ha | hb
  · exact Or.inl (e0.injective (ha.trans (map_zero e0).symm))
  · exact Or.inr (e0.injective (hb.trans (map_zero e0).symm))
theorem exists_closed_point_compl_relChart1_P1 :
    ∃ x₀ : P1p k, IsClosed ({x₀} : Set (P1p k)) ∧
      x₀ ∈ PSpace.relChart (Sp k) (0 : Fin 2) ∧ x₀ ∉ PSpace.relChart (Sp k) (1 : Fin 2) ∧
      ({x₀} : Set (P1p k)) = (PSpace.relChart (Sp k) (1 : Fin 2) : Set (P1p k))ᶜ := by
  let U0 : (P1p k).Opens := PSpace.relChart (Sp k) (0 : Fin 2)
  let U1 : (P1p k).Opens := PSpace.relChart (Sp k) (1 : Fin 2)
  have hU0 : IsAffineOpen U0 := PSpace.isAffineOpen_relChart (Sp k) (0 : Fin 2)
  let j1 : { j : Fin 2 // j ≠ (0 : Fin 2) } := ⟨(1 : Fin 2), by decide⟩
  let e0_mv : MvPolynomial { j : Fin 2 // j ≠ (0 : Fin 2) } k ≃+* Γ(P1p k, U0) :=
    PSpace.relChartSpecEquiv (CommRingCat.of k) (0 : Fin 2)
  let ePoly := chart0PolyEquiv k
  let e0 : Γ(P1p k, U0) ≃+* Polynomial k := e0_mv.symm.trans ePoly
  have hdom : ∀ a b : Γ(P1p k, U0), a * b = 0 → a = 0 ∨ b = 0 := chart0_isDomain k
  let Q0 : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
  have hQ0_max : Q0.IsMaximal := span_X_isMaximal_poly k
  let P0 : Ideal Γ(P1p k, U0) := Q0.comap e0.toRingHom
  have hP0_max : P0.IsMaximal := Ideal.comap_isMaximal_of_surjective e0.toRingHom e0.surjective
  have hP0_prime : P0.IsPrime := hP0_max.isPrime
  have hrat_eq : ∀ (y : P1p k) (hy0 : y ∈ U0), (P1p k).germOs U0 y hy0 (e0.symm Polynomial.X) =
      (P1p k).germOs U0 y hy0 (PSpace.relRatio (Sp k) (0 : Fin 2) (1 : Fin 2)) := fun y hy0 => by
    congr 1; change e0_mv (ePoly.symm Polynomial.X) = _
    have h1 : ePoly.symm Polynomial.X = MvPolynomial.X j1 := (chart0PolyEquiv k).injective (by
      rw [RingEquiv.apply_symm_apply]; simp [chart0PolyEquiv, j1])
    rw [h1]; exact PSpace.relChartSpecEquiv_X (CommRingCat.of k) (0 : Fin 2) j1
  have hnotU1_iff : ∀ (y : P1p k) (hy0 : y ∈ U0), y ∉ U1 ↔ e0.symm Polynomial.X ∈ (hU0.primeIdealOf ⟨y, hy0⟩).asIdeal := by
    intro y hy0
    let Py : Ideal Γ(P1p k, U0) := (hU0.primeIdealOf ⟨y, hy0⟩).asIdeal
    let _ : Algebra Γ(P1p k, U0) ((P1p k).Os y) := ((P1p k).germOs U0 y hy0).toAlgebra
    have hloc : IsLocalization Py.primeCompl ((P1p k).Os y) := hU0.isLocalization_stalk ⟨y, hy0⟩
    constructor
    · intro hy1; by_contra hnot
      have hu_rat : IsUnit ((P1p k).germOs U0 y hy0 (e0.symm Polynomial.X)) :=
        IsLocalization.map_units (M := Py.primeCompl) (S := (P1p k).Os y) ⟨e0.symm Polynomial.X, hnot⟩
      rw [hrat_eq y hy0] at hu_rat
      have hu0 := (PSpace.isUnit_relX (Sp k) (0 : Fin 2) y).mpr hy0
      have hu1 : IsUnit (PSpace.relX (Sp k) (1 : Fin 2) y) := by
        rw [← PSpace.relX_mul_relRatio (Sp k) (0 : Fin 2) (1 : Fin 2) y hy0]; exact hu0.mul hu_rat
      exact hy1 ((PSpace.isUnit_relX (Sp k) (1 : Fin 2) y).mp hu1)
    · intro hmem hy1
      have hu1 := (PSpace.isUnit_relX (Sp k) (1 : Fin 2) y).mpr hy1
      have hu_rat : IsUnit ((P1p k).germOs U0 y hy0 (e0.symm Polynomial.X)) := by
        rw [hrat_eq y hy0]
        have h1 : IsUnit ((P1p k).germOs U0 y hy0 (PSpace.relRatio (Sp k) (0 : Fin 2) (1 : Fin 2)) *
            PSpace.relX (Sp k) (0 : Fin 2) y) := by
          rw [mul_comm, PSpace.relX_mul_relRatio (Sp k) (0 : Fin 2) (1 : Fin 2) y hy0]; exact hu1
        exact isUnit_of_mul_isUnit_left h1
      obtain ⟨v, hv⟩ := hu_rat
      obtain ⟨⟨a, ⟨s, hs⟩⟩, has⟩ := IsLocalization.surj Py.primeCompl (v⁻¹.val)
      have hv1 : (P1p k).germOs U0 y hy0 (e0.symm Polynomial.X) * v⁻¹.val = 1 := by rw [← hv]; exact v.mul_inv
      have hprod : algebraMap Γ(P1p k, U0) ((P1p k).Os y) (e0.symm Polynomial.X * a) =
          algebraMap Γ(P1p k, U0) ((P1p k).Os y) s := by
        rw [map_mul]; change (P1p k).germOs U0 y hy0 (e0.symm Polynomial.X) *
            algebraMap Γ(P1p k, U0) ((P1p k).Os y) a = algebraMap Γ(P1p k, U0) ((P1p k).Os y) s
        rw [← has, ← mul_assoc, hv1, one_mul]
      have hnz : ∀ t ∈ Py.primeCompl, ∀ x, t * x = 0 → x = 0 := fun t ht x hx =>
        (hdom t x hx).resolve_left fun ht0 => ht (ht0 ▸ Py.zero_mem)
      have hinj : Function.Injective (algebraMap Γ(P1p k, U0) ((P1p k).Os y)) :=
        IsLocalization.injective (S := (P1p k).Os y) (M := Py.primeCompl) fun t ht =>
          ⟨hnz t ht, fun x hx => hnz t ht x (by rw [mul_comm]; exact hx)⟩
      exact hs (hinj hprod ▸ (mul_comm a (e0.symm Polynomial.X) ▸ Ideal.mul_mem_left Py a hmem))
  let x₀ : P1p k := hU0.fromSpec (⟨P0, hP0_prime⟩ : Spec Γ(P1p k, U0))
  have hx₀U0 : x₀ ∈ U0 := by
    have h1 : x₀ ∈ hU0.fromSpec.opensRange := ⟨(⟨P0, hP0_prime⟩ : Spec Γ(P1p k, U0)), rfl⟩
    rwa [hU0.opensRange_fromSpec] at h1
  have hP0_eq_x₀ : (hU0.primeIdealOf ⟨x₀, hx₀U0⟩).asIdeal = P0 :=
    congrArg PrimeSpectrum.asIdeal (hU0.fromSpec.injective (hU0.fromSpec_primeIdealOf ⟨x₀, hx₀U0⟩))
  have hx₀_mem : e0.symm Polynomial.X ∈ (hU0.primeIdealOf ⟨x₀, hx₀U0⟩).asIdeal := by
    rw [hP0_eq_x₀]; change e0 (e0.symm Polynomial.X) ∈ Q0; rw [e0.apply_symm_apply]; exact Ideal.subset_span (Set.mem_singleton _)
  have hx₀U1 : x₀ ∉ U1 := (hnotU1_iff x₀ hx₀U0).mpr hx₀_mem
  have hset : ({x₀} : Set (P1p k)) = (U1 : Set (P1p k))ᶜ := by
    ext y; constructor
    · rintro rfl; exact hx₀U1
    · intro hy1
      have hcov : U0 ⊔ U1 = ⊤ := by rw [eq_top_iff, ← PSpace.iSup_relChart (Sp k)]; exact iSup_le fun i => by fin_cases i <;> [exact le_sup_left; exact le_sup_right]
      have hy0 : y ∈ U0 := (hcov.symm ▸ trivial : y ∈ (U0 ⊔ U1 : (P1p k).Opens)).resolve_right hy1
      let Py : Ideal Γ(P1p k, U0) := (hU0.primeIdealOf ⟨y, hy0⟩).asIdeal
      have hPy_prime : Py.IsPrime := (hU0.primeIdealOf ⟨y, hy0⟩).isPrime
      have hmem_Py : e0.symm Polynomial.X ∈ Py := (hnotU1_iff y hy0).mp hy1
      have hP0_le_Py : P0 ≤ Py := fun g hg => by
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hg
        have hg_eq : g = e0.symm Polynomial.X * e0.symm q := e0.injective (by rw [map_mul, e0.apply_symm_apply, e0.apply_symm_apply]; exact hq)
        rw [hg_eq]; exact Py.mul_mem_right _ hmem_Py
      have hP0_eq_Py : P0 = Py := by
        by_contra hne; obtain ⟨z, hzPy, hzP0⟩ := Set.not_subset.mp fun h => hne (le_antisymm hP0_le_Py h)
        have hntop : Ideal.span (insert z (P0 : Set Γ(P1p k, U0))) ≠ ⊤ := fun htop =>
          hPy_prime.ne_top (top_unique (htop ▸ Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨hzPy, hP0_le_Py⟩)))
        have heq := hP0_max.eq_of_le hntop (fun x hx => Ideal.subset_span (Set.mem_insert_of_mem z hx))
        exact hzP0 (heq.symm ▸ Ideal.subset_span (Set.mem_insert z _))
      exact (hU0.fromSpec_primeIdealOf ⟨y, hy0⟩).symm.trans (congrArg hU0.fromSpec (PrimeSpectrum.ext hP0_eq_Py.symm))
  exact ⟨x₀, hset ▸ U1.isOpen.isClosed_compl, hx₀U0, hx₀U1, hset⟩
/-- Any quasi-coherent sheaf `Q` on `ℙ¹_k` that is subsingleton on `relChart 1` has `H¹(ℙ¹_k, Q) = 0`. -/
theorem subsingleton_H1_of_vanish_on_relChart1 {Q : ModSh.{0, 0, 0} (P1p k).𝒪} (hQ : Q.QC)
    (h1 : ∀ x ∈ PSpace.relChart (Sp k) (1 : Fin 2), Subsingleton (Q x)) : Subsingleton (Q.H 1) := by
  let U0 : (P1p k).Opens := PSpace.relChart (Sp k) (0 : Fin 2)
  let U1 : (P1p k).Opens := PSpace.relChart (Sp k) (1 : Fin 2)
  have hU0 : IsAffineOpen U0 := PSpace.isAffineOpen_relChart (Sp k) (0 : Fin 2)
  have hQ_ac_van : ∀ (W : (P1p k).Opens), W ≤ U1 → ∀ i : ℤ, Subsingleton (((Q.ab.single 0).openCx W).H i) := fun W hW i => by
    refine (Q.ab.single 0).cochains_H_zero ((TopSite (P1p k)).yon W) i fun p hp j _ => ?_
    rw [Cx.exact_iff]; intro x _
    have hsub : Subsingleton (((Q.ab.single 0).stalk p).E j) := ⟨fun a b => Cx.single.ext (@Subsingleton.elim _ (h1 p (hW hp.down)) _ _)⟩
    exact ⟨0, @Subsingleton.elim _ hsub _ x⟩
  have hsup : Subsingleton (((Q.ab.single 0).openCx (U0 ⊔ U1)).H 1) :=
    CxSh.vanishes_sup (Q.ab.single 0) U0 U1 1 (hQ.acyclicOn hU0 1 (by decide))
      (hQ_ac_van U1 le_rfl 1) (by simpa using hQ_ac_van (U0 ⊓ U1) inf_le_right 0)
  have htop : (U0 ⊔ U1) = ⊤ := by rw [eq_top_iff, ← PSpace.iSup_relChart (Sp k)]; exact iSup_le fun i => by fin_cases i <;> [exact le_sup_left; exact le_sup_right]
  rw [htop] at hsup; exact ((Q.ab.single 0).topRes_qiso 1).1.subsingleton
private def p1MulStep {M : ModSh.{0, 0, 0} (P1p k).𝒪} (ℓ : (O1p k).toMod.Sections) (n : ℕ) (hn : 1 ≤ n) :
    (M.twist (O1p k ^ ((n - 1 : ℕ) : ℤ))).Hom (M.twist (O1p k ^ (n : ℤ))) :=
  let ℓ_fn : ∀ z : P1p k, (P1p k).Os z := fun z => ℓ.app z ()
  { stalk := fun x =>
      { toFun := fun v => ℓ_fn x • v, map_add' := fun _ _ => smul_add _ _ _
        map_smul' := fun r v => by dsimp only [RingHom.id_apply]; change ℓ_fn x • (r • v) = r • (ℓ_fn x • v); rw [smul_smul, smul_smul, mul_comm] }
    good := Sheets.map_iff_regAt.mpr fun y m hm => by
      have hmul : M.TwRegAt ((O1p k) * (O1p k ^ ((n - 1 : ℕ) : ℤ))) y (ℓ_fn • m) := ModSh.TwRegAt.smul hm ((O1p k).reg_sections ℓ y)
      have heq : (O1p k) * (O1p k ^ ((n - 1 : ℕ) : ℤ)) = O1p k ^ (n : ℤ) := by
        conv_lhs => arg 1; rw [← zpow_one (O1p k)]
        rw [← zpow_add]; congr 1; omega
      exact heq ▸ hmul }
set_option maxHeartbeats 400000 in
/-- Every vector bundle `M` of rank `d ≥ 1` on `ℙ¹_k` over an algebraically closed field `k`
admits a twist `M.twist (O1p k ^ (n : ℤ))` with a nonzero global section. -/
theorem exists_nonzero_section_twist_P1 [IsAlgClosed k]
    {M : ModSh.{0, 0, 0} (P1p k).𝒪} {d : ℕ} (hM : M.VBOfRank d) (hd : 1 ≤ d) :
    ∃ n : ℕ, ∃ s : (M.twist (O1p k ^ (n : ℤ))).Sections, s ≠ 0 := by
  obtain ⟨x₀, hx₀_cl, hx₀U0, hx₀U1, hx₀_set⟩ := exists_closed_point_compl_relChart1_P1 k
  obtain ⟨ℓ, _, hℓ_x₀, hℓ_span, hℓ_unit⟩ := exists_closed_hyperplane_P1 k x₀ hx₀_cl
  let ℓ_fn : ∀ z : P1p k, (P1p k).Os z := fun z => ℓ.app z ()
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_Hi_P1_vanish k (M := M) hM.fp)
  let n : ℕ := max N₀ 1 + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  let φ : (M.twist (O1p k ^ ((n - 1 : ℕ) : ℤ))).Hom (M.twist (O1p k ^ (n : ℤ))) := p1MulStep k ℓ n hn1
  let Q : ModSh.{0, 0, 0} (P1p k).𝒪 := φ.range.quotient
  have hQ_QC : Q.QC := ModSh.QC.coker φ (hM.fp.twist _).qc (hM.fp.twist _).qc
  have hQ_van1 : ∀ x ∈ PSpace.relChart (Sp k) (1 : Fin 2), Subsingleton (Q x) := fun x hx1 => by
    have hx_ne : x ≠ x₀ := fun h => hx₀U1 (h ▸ hx1)
    let ux : ((P1p k).Os x)ˣ := (hℓ_unit x hx_ne).unit
    have hux : (ux : (P1p k).Os x) = ℓ_fn x := (hℓ_unit x hx_ne).unit_spec
    refine ⟨fun a b => ?_⟩
    obtain ⟨v₁, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨v₂, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    refine ⟨ux⁻¹.val • (v₁ - v₂), ?_⟩
    change ℓ_fn x • (ux⁻¹.val • (v₁ - v₂)) = v₁ - v₂; rw [smul_smul, ← hux, Units.mul_inv, one_smul]
  have hMn1_ac : (M.twist (O1p k ^ ((n - 1 : ℕ) : ℤ))).Acyclic :=
    hN₀ (n - 1) (by change N₀ ≤ max N₀ 1 + 1 - 1; omega)
  have hφ'_inj : ∀ x : P1p k, Function.Injective (φ x) := fun x => by
    by_cases hx : x = x₀
    · subst hx
      let U0 : (P1p k).Opens := PSpace.relChart (Sp k) (0 : Fin 2)
      have hU0 : IsAffineOpen U0 := PSpace.isAffineOpen_relChart (Sp k) (0 : Fin 2)
      let P : Ideal Γ(P1p k, U0) := (hU0.primeIdealOf ⟨x, hx₀U0⟩).asIdeal
      let _ : Algebra Γ(P1p k, U0) ((P1p k).Os x) := ((P1p k).germOs U0 x hx₀U0).toAlgebra
      have hloc : IsLocalization P.primeCompl ((P1p k).Os x) := hU0.isLocalization_stalk ⟨x, hx₀U0⟩
      have hdom : ∀ a b : Γ(P1p k, U0), a * b = 0 → a = 0 ∨ b = 0 := chart0_isDomain k
      have hinj : Function.Injective (algebraMap Γ(P1p k, U0) ((P1p k).Os x)) :=
        IsLocalization.injective (S := (P1p k).Os x) (M := P.primeCompl) fun u hu =>
          ⟨fun z hz => (hdom u z hz).resolve_left fun h => hu (h ▸ P.zero_mem),
           fun z hz => (hdom z u hz).resolve_right fun h => hu (h ▸ P.zero_mem)⟩
      have hnz : ℓ_fn x ≠ 0 := fun h0 => by
        let j1 : { j : Fin 2 // j ≠ (0 : Fin 2) } := ⟨(1 : Fin 2), by decide⟩
        let e0_mv : MvPolynomial { j : Fin 2 // j ≠ (0 : Fin 2) } k ≃+* Γ(P1p k, U0) :=
          PSpace.relChartSpecEquiv (CommRingCat.of k) (0 : Fin 2)
        let g0 : Γ(P1p k, U0) := e0_mv ((chart0PolyEquiv k).symm Polynomial.X)
        have hg0_ne : g0 ≠ 0 := fun hz => Polynomial.X_ne_zero (by
          have h1 : (chart0PolyEquiv k) ((chart0PolyEquiv k).symm Polynomial.X) =
              (chart0PolyEquiv k) ((chart0PolyEquiv k).symm 0) :=
            congrArg (chart0PolyEquiv k) (e0_mv.injective (by rw [map_zero, map_zero]; exact hz))
          rwa [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at h1)
        have hg0_mem : g0 ∈ P := by
          have h1 : ¬ IsUnit ((P1p k).germOs U0 x hx₀U0 g0) := fun hu => by
            have hx1 : (chart0PolyEquiv k).symm Polynomial.X = MvPolynomial.X j1 :=
              (chart0PolyEquiv k).injective (by rw [RingEquiv.apply_symm_apply]; simp [chart0PolyEquiv, j1])
            have hrat : g0 = PSpace.relRatio (Sp k) (0 : Fin 2) (1 : Fin 2) := by
              change e0_mv ((chart0PolyEquiv k).symm Polynomial.X) = _
              rw [hx1]; exact PSpace.relChartSpecEquiv_X (CommRingCat.of k) (0 : Fin 2) j1
            rw [hrat] at hu
            exact hx₀U1 ((PSpace.isUnit_relX (Sp k) (1 : Fin 2) x).mp (by
              rw [← PSpace.relX_mul_relRatio (Sp k) (0 : Fin 2) (1 : Fin 2) x hx₀U0]
              exact ((PSpace.isUnit_relX (Sp k) (0 : Fin 2) x).mpr hx₀U0).mul hu))
          by_contra hnotP; exact h1 (IsLocalization.map_units (M := P.primeCompl) (S := (P1p k).Os x) ⟨g0, hnotP⟩)
        have hP_le : P ≤ Ideal.comap (algebraMap Γ(P1p k, U0) ((P1p k).Os x)) (IsLocalRing.maximalIdeal ((P1p k).Os x)) := by
          intro y hy; rw [Ideal.mem_comap]; refine (IsLocalRing.mem_maximalIdeal _).mpr fun hu => ?_
          obtain ⟨u, hu⟩ := hu; obtain ⟨⟨c, ⟨t, ht⟩⟩, hct⟩ := IsLocalization.surj P.primeCompl (u⁻¹.val)
          have hct' : u⁻¹.val * algebraMap Γ(P1p k, U0) ((P1p k).Os x) t = algebraMap Γ(P1p k, U0) ((P1p k).Os x) c := hct
          have h1 : algebraMap Γ(P1p k, U0) ((P1p k).Os x) t = algebraMap Γ(P1p k, U0) ((P1p k).Os x) (y * c) := by
            rw [map_mul, ← hu, ← hct', ← mul_assoc, Units.mul_inv, one_mul]
          exact ht (hinj h1 ▸ P.mul_mem_right c hy)
        have hg0_max : algebraMap Γ(P1p k, U0) ((P1p k).Os x) g0 ∈ Ideal.span {ℓ_fn x} := hℓ_span.symm ▸ hP_le hg0_mem
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hg0_max
        change algebraMap Γ(P1p k, U0) ((P1p k).Os x) g0 = ℓ_fn x * c at hc
        rw [h0, zero_mul] at hc; exact hg0_ne (hinj (hc.trans (map_zero _).symm))
      have hno0 : ∀ r : (P1p k).Os x, ℓ_fn x * r = 0 → r = 0 := fun r hr => by
        obtain ⟨⟨a, ⟨s, hs⟩⟩, has⟩ := IsLocalization.surj P.primeCompl r
        obtain ⟨⟨b, ⟨t, ht⟩⟩, hbt⟩ := IsLocalization.surj P.primeCompl (ℓ_fn x)
        have hs' : r * algebraMap Γ(P1p k, U0) ((P1p k).Os x) s = algebraMap Γ(P1p k, U0) ((P1p k).Os x) a := has
        have ht' : ℓ_fn x * algebraMap Γ(P1p k, U0) ((P1p k).Os x) t = algebraMap Γ(P1p k, U0) ((P1p k).Os x) b := hbt
        have hba : b * a = 0 := hinj (by
          rw [map_mul, map_zero, ← hs', ← ht']
          calc (ℓ_fn x * algebraMap Γ(P1p k, U0) ((P1p k).Os x) t) * (r * algebraMap Γ(P1p k, U0) ((P1p k).Os x) s)
              = (ℓ_fn x * r) * (algebraMap Γ(P1p k, U0) ((P1p k).Os x) t * algebraMap Γ(P1p k, U0) ((P1p k).Os x) s) := by ring
            _ = 0 := by rw [hr, zero_mul])
        rcases hdom b a hba with hb0 | ha0
        · obtain ⟨ut, hut⟩ := IsLocalization.map_units (S := (P1p k).Os x) (⟨t, ht⟩ : P.primeCompl)
          have h0 : ℓ_fn x * ut.val = 0 := by rw [show ut.val = algebraMap Γ(P1p k, U0) ((P1p k).Os x) t from hut, ht', hb0, map_zero]
          exact False.elim (hnz ((mul_eq_zero.mp h0).resolve_right ut.ne_zero))
        · obtain ⟨us, hus⟩ := IsLocalization.map_units (S := (P1p k).Os x) (⟨s, hs⟩ : P.primeCompl)
          have h0 : r * us.val = 0 := by rw [show us.val = algebraMap Γ(P1p k, U0) ((P1p k).Os x) s from hus, hs', ha0, map_zero]
          exact (mul_eq_zero.mp h0).resolve_right us.ne_zero
      intro v₁ v₂ hv
      obtain ⟨b⟩ := (hM x).exists_basis
      have hdiff : (show (P1p k).Os x from ℓ_fn x) • (v₁ - v₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact hv
      have hrepr : ∀ i : Fin d, b.repr (v₁ - v₂) i = 0 := fun i => by
        have h2 := congrArg (fun u => b.repr u i) hdiff
        simp only [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply] at h2
        exact hno0 (b.repr (v₁ - v₂) i) (by rw [smul_eq_mul] at h2; exact h2)
      exact sub_eq_zero.mp (b.repr.injective (by ext i; rw [hrepr i, map_zero, Finsupp.zero_apply]))
    · intro v₁ v₂ hv
      obtain ⟨u, hu⟩ := hℓ_unit x hx
      have h1 := congrArg (fun w => u⁻¹.val • w) hv
      change u⁻¹.val • ((show (P1p k).Os x from (fun y => ℓ.app y ()) x) • v₁) =
        u⁻¹.val • ((show (P1p k).Os x from (fun y => ℓ.app y ()) x) • v₂) at h1
      rw [smul_smul, smul_smul, ← hu, Units.inv_mul, one_smul, one_smul] at h1; exact h1
  have hse_Mn : ShortExact φ φ.range.mkQ :=
    ⟨hφ'_inj, fun x t => Submodule.Quotient.mk_eq_zero _, φ.range.shortExact.surj⟩
  have hmkQ_H0_surj : Function.Surjective (φ.range.mkQ.H 0) :=
    Cx.surj_of_exact_zero (hse_Mn.les.right (show (0 : ℤ) + 1 = 1 by rfl)) (hMn1_ac 1 (by decide))
  have hmkQ_sec_surj : Function.Surjective φ.range.mkQ.sections := fun t => by
    obtain ⟨m₀, hm₀⟩ := hmkQ_H0_surj (Q.hZero t)
    exact ⟨(M.twist (O1p k ^ (n : ℤ))).hZero.symm m₀,
      Q.hZero.injective ((ModSh.Hom.H_hZero ..).symm.trans (by simpa using hm₀))⟩
  have hQ_x₀_nt : ∃ q₀ : Q x₀, q₀ ≠ 0 := by
    obtain ⟨b⟩ := (hM x₀).exists_basis
    let i0 : Fin d := ⟨0, hd⟩
    refine ⟨φ.range.mkQ x₀ (b i0), fun h0 => ?_⟩
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    have hcoord := congrArg (fun u => b.repr u i0) (show ℓ_fn x₀ • (show M x₀ from w) = b i0 from hw)
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same] at hcoord
    have hunit : IsUnit (ℓ_fn x₀) := isUnit_iff_exists_inv.mpr ⟨b.repr (show M x₀ from w) i0, hcoord⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp (show ℓ_fn x₀ ∈ IsLocalRing.maximalIdeal ((P1p k).Os x₀) from hℓ_x₀) hunit
  obtain ⟨q₀, hq₀_ne⟩ := hQ_x₀_nt
  have hQ_supp1 : ∀ x, x ∉ ({x₀} : Finset (PN k 1)) → Subsingleton (Q x) := fun x hx => by
    have h1 : x ∈ ({x₀} : Set (P1p k))ᶜ := Set.mem_compl (by simpa using hx : x ≠ x₀)
    rw [hx₀_set, compl_compl] at h1; exact hQ_van1 x h1
  obtain ⟨t0, ht0⟩ := sections_to_stalk_surj k (N := 1) ({x₀} : Finset (PN k 1))
    (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hx₀_cl) hQ_supp1 (Finset.mem_singleton_self x₀) q₀
  obtain ⟨s, hs⟩ := hmkQ_sec_surj t0
  refine ⟨n, s, fun hs0 => hq₀_ne ?_⟩
  have h1 := congrArg (fun u : (M.twist (O1p k ^ (n : ℤ))).Sections => (φ.range.mkQ.sections u).app x₀ ()) hs0
  rw [hs, ht0] at h1; exact h1

private lemma p1_twist_twist_eq (M : ModSh.{0, 0, 0} (P1p k).𝒪) (a b : ℤ) :
    (M.twist (O1p k ^ a)).twist (O1p k ^ b) = M.twist (O1p k ^ (a + b)) := by
  rw [ModSh.twist_twist, mul_comm, zpow_add]

private lemma p1_twist_one_eq (M : ModSh.{0, 0, 0} (P1p k).𝒪) (a : ℤ) :
    (M.twist (O1p k ^ a)).twist (O1p k) = M.twist (O1p k ^ (a + 1)) := by
  have h1 : (O1p k : (P1p k).Line) = O1p k ^ (1 : ℤ) := (zpow_one _).symm
  conv_lhs => arg 2; rw [h1]
  rw [p1_twist_twist_eq]

private lemma transport_line_subbundle {A B N M : ModSh.{0, 0, 0} (P1p k).𝒪} {d : ℕ}
    (hAB : A = B) (hNM : N = M) (u : A.Hom N)
    (hu_inj : ∀ x, Function.Injective (u x)) (hu_vb : u.range.quotient.VBOfRank (d - 1)) :
    ∃ u' : B.Hom M, (∀ x, Function.Injective (u' x)) ∧ u'.range.quotient.VBOfRank (d - 1) := by
  have hIdHom : ∀ (X Y : ModSh.{0, 0, 0} (P1p k).𝒪), X = Y →
      ∃ (e : X.Hom Y) (e' : Y.Hom X), (∀ p (v : X p), e' p (e p v) = v) ∧ (∀ p (w : Y p), e p (e' p w) = w) := by
    rintro X _ rfl; exact ⟨Hom.id X, Hom.id X, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨eNM, eMN, heNM, heMN⟩ := hIdHom N M hNM
  obtain ⟨eBA, eAB, heBA, heAB⟩ := hIdHom B A hAB.symm
  let u' : B.Hom M := eNM.comp (u.comp eBA)
  let eQ_fwd : u.range.quotient.Hom u'.range.quotient :=
    u.range.mapQ u'.range eNM (fun p v hv => by
      obtain ⟨r, rfl⟩ := hv; exact ⟨eAB p r, by change eNM p (u p (eBA p (eAB p r))) = eNM p (u p r); rw [heAB]⟩)
  let eQ_back : u'.range.quotient.Hom u.range.quotient :=
    u'.range.mapQ u.range eMN (fun p v hv => by
      obtain ⟨r, rfl⟩ := hv; exact ⟨eBA p r, (heNM p (u p (eBA p r))).symm⟩)
  have hleft : ∀ x (q : u.range.quotient x), eQ_back x (eQ_fwd x q) = q := fun x q => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change u.range.mkQ x (eMN x (eNM x v)) = u.range.mkQ x v; rw [heNM]
  have hright : ∀ x (q : u'.range.quotient x), eQ_fwd x (eQ_back x q) = q := fun x q => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change u'.range.mkQ x (eNM x (eMN x v)) = u'.range.mkQ x v; rw [heMN]
  refine ⟨u', fun x r₁ r₂ h => ?_,
    VBOfRank.of_bijective hu_vb eQ_fwd fun x => ⟨fun q₁ q₂ h => by
      have h' := congrArg (eQ_back x) h; rwa [hleft, hleft] at h', fun q => ⟨eQ_back x q, hright x q⟩⟩⟩
  have h1 : u x (eBA x r₁) = u x (eBA x r₂) := by
    have h2 := congrArg (eMN x) h
    change eMN x (eNM x (u x (eBA x r₁))) = eMN x (eNM x (u x (eBA x r₂))) at h2
    rwa [heNM, heNM] at h2
  have hAB_inv : ∀ (X Y : ModSh.{0, 0, 0} (P1p k).𝒪) (_hXY : X = Y) (f : X.Hom Y) (g : Y.Hom X),
      (∀ p (v : Y p), f p (g p v) = v) → ∀ p (v₁ v₂ : Y p), g p v₁ = g p v₂ → v₁ = v₂ := fun X Y hXY f g hfg => by
    subst hXY; intro p v₁ v₂ hv; rw [← hfg p v₁, ← hfg p v₂, hv]
  exact hAB_inv A B hAB eAB eBA heBA x r₁ r₂ (hu_inj x h1)

private lemma p1_twisted_frame_unit {M'' : ModSh.{0, 0, 0} (P1p k).𝒪} {d : ℕ} (s1 : (M''.twist (O1p k)).Sections)
    (hs_unit : ∀ (x : P1p k) (U : Set (P1p k)) (_hU : U ∈ 𝓝 x)
      (g : ∀ y : P1p k, (Fin d →₀ (P1p k).Os y) →ₗ[(P1p k).Os y] M'' y)
      (_hg_reg : ((P1p k).𝒪.free (Fin d)).HomRegOn M'' U g)
      (hg : ∀ y ∈ U, Function.Bijective (g y)), ∃ i : Fin d,
        IsUnit ((if h : x ∈ U then (LinearEquiv.ofBijective (g x) (hg x h)).symm.toLinearMap else 0) (s1.app x ()) i))
    (x : P1p k) (U : Set (P1p k)) (_hU : U ∈ 𝓝 x)
    (g : ∀ y : P1p k, (Fin d →₀ (P1p k).Os y) →ₗ[(P1p k).Os y] (M''.twist (O1p k)) y)
    (_hg_reg : ((P1p k).𝒪.free (Fin d)).HomRegOn (M''.twist (O1p k)) U g)
    (hg : ∀ y ∈ U, Function.Bijective (g y)) : ∃ i : Fin d,
      IsUnit ((if h : x ∈ U then (LinearEquiv.ofBijective (g x) (hg x h)).symm.toLinearMap else 0) (s1.app x ()) i) := by
  obtain ⟨uO, huO⟩ := (O1p k).exists_frame x
  obtain ⟨V₀, hV₀U, hV₀_open, hxV₀⟩ := mem_nhds_iff.mp _hU
  have hev : ∀ᶠ z in 𝓝 x, z ∈ V₀ ∧ (O1p k).RegAt z uO.val := by
    filter_upwards [hV₀_open.mem_nhds hxV₀, huO.eventually] with z h1 h2; exact ⟨h1, h2⟩
  obtain ⟨W, hW_sub, hW_open, hxW⟩ := eventually_nhds_iff.mp hev
  have huO_inv_reg : (O1p k)⁻¹.RegOn W (uO⁻¹).val := fun z hz => (hW_sub z hz).2.inv
  let g' : ∀ y : P1p k, (Fin d →₀ (P1p k).Os y) →ₗ[(P1p k).Os y] M'' y := fun y =>
    { toFun := fun v => (uO⁻¹).val y • g y v, map_add' := fun _ _ => by rw [map_add, smul_add]
      map_smul' := fun r v => by
        dsimp only [RingHom.id_apply]; rw [map_smul]
        change (uO⁻¹).val y • (r • g y v) = r • ((uO⁻¹).val y • g y v); rw [smul_smul, smul_smul, mul_comm] }
  have hg'_reg : ((P1p k).𝒪.free (Fin d)).HomRegOn M'' W g' := fun y hy t ht => by
    have h0 : ((M''.twist (O1p k)).twist (O1p k)⁻¹).RegAt y (fun z => g' z (t z)) :=
      (huO_inv_reg hy).smul_twist (_hg_reg (hV₀U (hW_sub y hy).1) ht)
    rwa [ModSh.twist_twist_regAt, inv_mul_cancel, ModSh.twRegAt_one] at h0
  have hg'_bij : ∀ y ∈ W, Function.Bijective (g' y) := fun y hy => by
    have huy_unit : IsUnit ((uO⁻¹).val y) := isUnit_iff_exists_inv.mpr ⟨uO.val y, congrFun (congrArg Units.val (inv_mul_cancel uO)) y⟩
    let uy : ((P1p k).Os y)ˣ := huy_unit.unit
    let eScale : M''.twist (O1p k) y ≃ₗ[(P1p k).Os y] M'' y :=
      { toFun := fun v => uy.val • v, invFun := fun v => (uy⁻¹).val • v
        left_inv := fun v => by dsimp only; rw [smul_smul, Units.inv_mul, one_smul]
        right_inv := fun v => by dsimp only; rw [smul_smul, Units.mul_inv, one_smul]
        map_add' := smul_add _, map_smul' := fun r v => by dsimp only [RingHom.id_apply]; rw [smul_comm] }
    have hcomp : g' y = eScale.toLinearMap.comp (g y) := LinearMap.ext fun v => by
      change (uO⁻¹).val y • g y v = uy.val • g y v; rw [huy_unit.unit_spec]
    rw [hcomp]; exact eScale.bijective.comp (hg y (hV₀U (hW_sub y hy).1))
  obtain ⟨i, hi⟩ := hs_unit x W (hW_open.mem_nhds hxW) g' hg'_reg hg'_bij
  refine ⟨i, ?_⟩
  have hxU' : x ∈ U := hV₀U (hW_sub x hxW).1
  simp only [hxW, hxU', ↓reduceDIte] at hi ⊢
  let uox : (P1p k).Os x := (uO⁻¹).val x
  have huy_x : IsUnit uox := isUnit_iff_exists_inv.mpr ⟨uO.val x, congrFun (congrArg Units.val (inv_mul_cancel uO)) x⟩
  let ux : ((P1p k).Os x)ˣ := huy_x.unit⁻¹
  let w₀ : (Fin d →₀ (P1p k).Os x) := (LinearEquiv.ofBijective (g x) (hg x hxU')).symm (s1.app x ())
  have hinv_eq : (LinearEquiv.ofBijective (g' x) (hg'_bij x hxW)).symm (s1.app x ()) = ux.val • w₀ := by
    apply (LinearEquiv.ofBijective (g' x) (hg'_bij x hxW)).injective
    rw [LinearEquiv.apply_symm_apply]; symm; change uox • g x (ux.val • w₀) = s1.app x ()
    have hmul1 : uox * ux.val = 1 := by rw [show uox = huy_x.unit.val from huy_x.unit_spec.symm]; exact Units.mul_inv _
    rw [map_smul, smul_smul, hmul1, one_smul]; exact (LinearEquiv.ofBijective (g x) (hg x hxU')).apply_symm_apply _
  have hEq_i : ((LinearEquiv.ofBijective (g' x) (hg'_bij x hxW)).symm (s1.app x ())) i = w₀ i * ux.val := by rw [hinv_eq, mul_comm]; rfl
  exact isUnit_of_mul_isUnit_left (hEq_i ▸ hi)

set_option maxHeartbeats 400000 in
/-- **Grothendieck line-subbundle extraction on `ℙ¹_k`**: if `M.VBOfRank d` (`1 ≤ d`) has
`Subsingleton (M.twist (O1p k ^ t)).Sections` for all `t ≤ a₀`, then `M` admits an injective
line subbundle `u : (O1p k ^ b).toMod.Hom M` with vector-bundle quotient `u.range.quotient.VBOfRank (d - 1)`. -/
theorem exists_line_subbundle_of_bddBelow_P1 [IsAlgClosed k]
    {M : ModSh.{0, 0, 0} (P1p k).𝒪} {d : ℕ} (hM : M.VBOfRank d) (hd : 1 ≤ d)
    (a₀ : ℤ) (hvan : ∀ t : ℤ, t ≤ a₀ → Subsingleton (M.twist (O1p k ^ t)).Sections) :
    ∃ (b : ℤ) (u : (O1p k ^ b).toMod.Hom M),
      (∀ x : P1p k, Function.Injective (u x)) ∧ u.range.quotient.VBOfRank (d - 1) := by classical
  let M' : ModSh.{0, 0, 0} (P1p k).𝒪 := M.twist (O1p k ^ (a₀ - 1))
  have hM' : M'.VBOfRank d := twist_vbOfRank k hM (a₀ - 1)
  have hex : ∃ n : ℕ, ∃ s : (M'.twist (O1p k ^ (n : ℤ))).Sections, s ≠ 0 := exists_nonzero_section_twist_P1 k hM' hd
  let n : ℕ := Nat.find hex
  obtain ⟨s, hs_ne⟩ := Nat.find_spec hex
  have hprev' : Subsingleton (M'.twist (O1p k ^ ((n : ℤ) - 1))).Sections := by
    by_cases hn0 : n = 0
    · have hEq0 : M'.twist (O1p k ^ ((n : ℤ) - 1)) = M.twist (O1p k ^ (a₀ - 1 + -1)) := by
        rw [hn0, show (↑(0 : ℕ) : ℤ) - 1 = -1 by rfl]; exact p1_twist_twist_eq k M (a₀ - 1) (-1)
      rw [hEq0]; exact hvan (a₀ - 1 + -1) (by omega)
    · have hsub : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
      rw [hsub]; refine ⟨fun t₁ t₂ => ?_⟩; by_contra hne
      exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one) ⟨t₁ - t₂, sub_ne_zero.mpr hne⟩
  let M'' : ModSh.{0, 0, 0} (P1p k).𝒪 := M'.twist (O1p k ^ ((n : ℤ) - 1))
  have hM'' : M''.VBOfRank d := twist_vbOfRank k hM' ((n : ℤ) - 1)
  have hM''_Eq : M''.twist (O1p k) = M'.twist (O1p k ^ (n : ℤ)) := by dsimp only [M'']; rw [p1_twist_one_eq]; congr 2; omega
  let s1 : (M''.twist (O1p k)).Sections := hM''_Eq.symm ▸ s
  have hs1_ne : s1 ≠ 0 := fun h0 => hs_ne (by
    have h1 : ∀ (A B : ModSh.{0, 0, 0} (P1p k).𝒪) (h : B = A) (u : B.Sections), (h ▸ u : A.Sections) = 0 → u = 0 := by
      rintro A _ rfl u hu; exact hu
    exact h1 _ _ hM''_Eq.symm s h0)
  have hs_unit := exists_nowhere_vanishing_section_P1 k hM'' hprev' hs1_ne
  let c : ℤ := (a₀ - 1) + ((n : ℤ) - 1)
  let K : (P1p k).Line := O1p k ^ (c + 1)
  have hEqK : M.twist K = M''.twist (O1p k) := by dsimp only [K, c, M'']; rw [← p1_twist_one_eq, p1_twist_twist_eq]
  have hM''1 : (M''.twist (O1p k)).VBOfRank d := by simpa [zpow_one] using twist_vbOfRank k hM'' 1
  obtain ⟨u₀, _, hu₀_inj, hu₀_quot⟩ := quotient_VBOfRank_of_nowhere_vanishing k hM''1 s1 (p1_twisted_frame_unit k s1 hs_unit)
  have htw_quot : (u₀.twist K⁻¹).range.quotient.VBOfRank (d - 1) := by
    have hpair : ((M''.twist (O1p k)).twist K⁻¹).sheets.KernelPairOpen
        (fun p => ((u₀.range.mkQ.twist K⁻¹) p : _ → (u₀.range.quotient.twist K⁻¹) p)) :=
      (u₀.range.mkQ.twist K⁻¹).good.kernelPairOpen
    have hsurj : ∀ p, Function.Surjective ((u₀.range.mkQ.twist K⁻¹) p) := fun p q => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact ⟨v, rfl⟩
    have hsheets : (u₀.range.quotient.twist K⁻¹).sheets = (u₀.twist K⁻¹).range.quotient.sheets :=
      (Sheets.quotient_eq_of_map hpair hsurj (u₀.range.mkQ.twist K⁻¹).good).symm
    exact VBOfRank.of_bijective (fun x => (hu₀_quot x).twist K⁻¹)
      { stalk := fun _ => LinearMap.id, good := fun _ _ hm => hsheets.symm ▸ hm } (fun _ => Function.bijective_id)
  have hMK_tw_id : (M''.twist (O1p k)).twist K⁻¹ = M := by
    rw [← hEqK, ModSh.twist_twist, inv_mul_cancel, ModSh.twist_one]
  have hKinv : K⁻¹ = O1p k ^ (-(c + 1)) := by dsimp only [K]; rw [← zpow_neg]
  have h1tw_inv : (1 : (P1p k).Line).toMod.twist K⁻¹ = (O1p k ^ (-(c + 1))).toMod := by
    calc (1 : (P1p k).Line).toMod.twist K⁻¹
        = ((1 : (P1p k).Line).toMod.twist K⁻¹).twist 1 := (ModSh.twist_one _).symm
      _ = (1 : (P1p k).Line).toMod.twist (1 * K⁻¹) := ModSh.twist_twist _ K⁻¹ 1
      _ = (1 : (P1p k).Line).toMod.twist K⁻¹ := by rw [one_mul]
      _ = (K⁻¹ * 1).toMod := rfl
      _ = K⁻¹.toMod := by rw [mul_one]
      _ = (O1p k ^ (-(c + 1))).toMod := congrArg LineBundle.toMod hKinv
  exact ⟨-(c + 1), transport_line_subbundle k h1tw_inv hMK_tw_id (u₀.twist K⁻¹) hu₀_inj htw_quot⟩
/-- Propagation of eventual `H¹`-vanishing on `ℙ¹_k` along any short exact sequence of `ModSh`. -/
theorem eventually_H1_of_shortExact_P1 {M' M M'' : ModSh.{0, 0, 0} (P1p k).𝒪}
    {f : M'.Hom M} {g : M.Hom M''} (hse : ShortExact f g)
    (hM' : ∃ N' : ℤ, ∀ a : ℤ, N' ≤ a → Subsingleton ((M'.twist (O1p k ^ a)).H 1))
    (hM'' : ∃ N'' : ℤ, ∀ a : ℤ, N'' ≤ a → Subsingleton ((M''.twist (O1p k ^ a)).H 1)) :
    ∃ N₀ : ℤ, ∀ a : ℤ, N₀ ≤ a → Subsingleton ((M.twist (O1p k ^ a)).H 1) := by
  obtain ⟨N', hN'⟩ := hM'; obtain ⟨N'', hN''⟩ := hM''
  exact ⟨max N' N'', fun a ha => subsingleton_of_exact_zero (f := (f.twist (O1p k ^ a)).H 1)
    (g := (g.twist (O1p k ^ a)).H 1) ((shortExact_twist k hse (O1p k ^ a)).les.mid 1)
    (hN' a (le_trans (le_max_left _ _) ha)) (hN'' a (le_trans (le_max_right _ _) ha))⟩
end P1Splitting
/-! ### Part 2: Uniform `H¹`-vanishing killing by monogenic 0-dim subschemes on `ℙ^N_k` -/
section PNMonogenicVanish
variable (k : Type) [Field k]
/-- **Uniform `H¹`-vanishing killing and effective jet surjectivity for monogenic 0-dimensional
subschemes of `ℙ^N_k` (`N ≥ 2`)**: combines `BFM_CurveVanish2.H0_zero_dim_subscheme_surj_monogenic`,
`H1_PN_all_vanish`, and `acyclic_twist_of_finite_support`. -/
theorem H1_ker_vanish_of_monogenic_zero_dim [IsAlgClosed k] {N : ℕ} (hN : 2 ≤ N)
    {Q : ModSh.{0, 0, 0} (PN k N).𝒪} (_hQ : Q.FP)
    (pts : Finset (PN k N)) (_hSclosed : ∀ y ∈ pts, IsClosed ({y} : Set (PN k N)))
    (_hsupp : ∀ x ∉ pts, Subsingleton (Q x))
    (σ : (1 : (PN k N).Line).toMod.Hom Q) (hσ_surj : ∀ x, Function.Surjective (σ x)) (m : ℕ)
    (hσ_eval : Function.Surjective (evalQSec k Q m (σ.sections ((πPN k N).spSections (1 : k))))) :
    Subsingleton ((σ.ker.mod.twist (O1N k N ^ (m : ℤ))).H 1) := by
  let c1 : (PN k N).𝒪.Sections := (πPN k N).spSections (1 : k)
  let σ₀ : Q.Sections := σ.sections c1
  let L : (PN k N).Line := O1N k N ^ (m : ℤ)
  let se_t := shortExact_twist k (shortExact_of_sub k σ.ker) L
  let oneRaw : ∀ z : PN k N, (PN k N).Os z := fun z => c1.app z ()
  have hreg : (O1N k N ^ (m : ℤ)).toMod.HomRegOn ((1 : (PN k N).Line).toMod.twist L) Set.univ
      (fun x => (LinearMap.id : (PN k N).Os x →ₗ[(PN k N).Os x] (PN k N).Os x).smulRight (oneRaw x)) := by
    rw [homRegOn_of_line_iff]; intro z _
    refine ModSh.twist_twist_regAt.mpr ?_
    rw [inv_mul_cancel, ModSh.twRegAt_one]; exact (1 : (PN k N).Line).reg_sections c1 z
  let e1 : (O1N k N ^ (m : ℤ)).toMod.Hom ((1 : (PN k N).Line).toMod.twist L) :=
    { stalk := fun _ => LinearMap.id
      good := Sheets.map_iff_regAt.mpr fun y s hs =>
        (hreg (Set.mem_univ y) hs).congr (Eventually.of_forall fun x => by
          dsimp only [LinearMap.id_apply, LinearMap.smulRight_apply, oneRaw]
          rw [show c1.app x () = 1 from map_one _, smul_eq_mul, mul_one]) }
  have hH1_O1 : Subsingleton (((1 : (PN k N).Line).toMod.twist L).H 1) := by
    have hbij := e1.bijective_H (fun _ => Function.bijective_id) 1
    have h0 : Subsingleton (((O1N k N ^ (m : ℤ)).toMod).H 1) := H1_PN_all_vanish k hN (m : ℤ)
    refine ⟨fun a b => ?_⟩
    obtain ⟨a₀, ha₀⟩ := hbij.2 a; obtain ⟨b₀, hb₀⟩ := hbij.2 b
    exact ha₀.symm.trans ((congrArg (e1.H 1) (@Subsingleton.elim _ h0 a₀ b₀)).trans hb₀)
  let πQ : σ.ker.quotient.Hom Q := σ.ker.liftQ σ le_rfl
  have hπQ_bij : ∀ x : PN k N, Function.Bijective (πQ x) := fun x =>
    ⟨fun q₁ q₂ hq => by
      obtain ⟨a₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨a₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      change σ x (a₁ - a₂) = 0; rw [map_sub, sub_eq_zero]; exact hq,
     fun q => let ⟨a, ha⟩ := hσ_surj x q; ⟨σ.ker.mkQ x a, ha⟩⟩
  have hπQ_H0_bij := (πQ.twist L).bijective_H hπQ_bij 0
  have hπQ_comp : (πQ.twist L).comp (σ.ker.mkQ.twist L) = σ.twist L := by
    apply ModSh.Hom.ext; funext x; apply LinearMap.ext; intro v; rfl
  have hσ_tw_H0 : ∀ s₀ : ((1 : (PN k N).Line).toMod.twist L).Sections,
      (σ.twist L).H 0 (((1 : (PN k N).Line).toMod.twist L).hZero s₀) =
        (Q.twist L).hZero ((σ.twist L).sections s₀) := fun s₀ => ModSh.Hom.H_hZero (σ.twist L) s₀
  have hδ_zero : ∀ c : (σ.ker.quotient.twist L).H 0, se_t.conn (show (0 : ℤ) + 1 = 1 by rfl) c = 0 := fun c => by
    let t : (Q.twist L).Sections := (Q.twist L).hZero.symm ((πQ.twist L).H 0 c)
    obtain ⟨u, hu⟩ := hσ_eval t
    let s₀ : ((1 : (PN k N).Line).toMod.twist L).Sections := e1.sections u
    have hsec_eq : (σ.twist L).sections s₀ = t := by
      apply Sheets.Hom.ext; funext z; funext _
      have h1 : ((σ.twist L).sections s₀).app z () = (evalQSec k Q m σ₀ u).app z () := by
        rw [evalQSec_apply]
        change σ z (show (PN k N).Os z from u.app z ()) = (show (PN k N).Os z from u.app z ()) • σ z (c1.app z ())
        rw [show c1.app z () = 1 from map_one _, ← map_smul, smul_eq_mul, mul_one]
      rw [h1, hu]
    have hb_eq : (σ.ker.mkQ.twist L).H 0 (((1 : (PN k N).Line).toMod.twist L).hZero s₀) = c := by
      apply hπQ_H0_bij.1
      have hcomp := congrArg (fun f : ((1 : (PN k N).Line).toMod.twist L).Hom (Q.twist L) =>
        (f.H 0) (((1 : (PN k N).Line).toMod.twist L).hZero s₀)) hπQ_comp
      rw [ModSh.Hom.comp_H, AddMonoidHom.comp_apply, hσ_tw_H0, hsec_eq] at hcomp
      rw [hcomp]; exact (Q.twist L).hZero.apply_symm_apply ((πQ.twist L).H 0 c)
    exact (se_t.les.right (show (0 : ℤ) + 1 = 1 by rfl) c).mpr ⟨_, hb_eq⟩
  have hinj_k : Function.Injective ((σ.ker.subtype.twist L).H 1) := fun x y hxy => by
    obtain ⟨c, hc⟩ := (se_t.les.left (show (0 : ℤ) + 1 = 1 by rfl) (x - y)).mp (by rw [map_sub, hxy, sub_self])
    rw [hδ_zero c] at hc; exact sub_eq_zero.mp hc.symm
  exact ⟨fun x y => hinj_k (@Subsingleton.elim _ hH1_O1 _ _)⟩
/-- Clean short-exact coboundary surjectivity on `ℙ^N_k` whenever `H¹(M(L)) = 0`. -/
theorem coboundary_surj_of_H1_vanish {N : ℕ} {M' M M'' : ModSh.{0, 0, 0} (PN k N).𝒪}
    {u : M'.Hom M} {v : M.Hom M''} (hse : ShortExact u v) (L : (PN k N).Line)
    (hH1M : Subsingleton ((M.twist L).H 1)) :
    Function.Surjective ((shortExact_twist k hse L).conn (show (0 : ℤ) + 1 = 1 by rfl)) := fun y =>
  ((shortExact_twist k hse L).les.left (show (0 : ℤ) + 1 = 1 by rfl) y).mp (@Subsingleton.elim _ hH1M _ _)
/-- Finite-point hyperplane separation on `ℙ^N_k`. -/
theorem uniform_separation_finset_PN [IsAlgClosed k] {N : ℕ}
    (S : Finset (PN k N)) (hSclosed : ∀ y ∈ S, IsClosed ({y} : Set (PN k N))) {x : PN k N} (hx : x ∉ S) :
    ∃ s : ((O1N k N).powMod (S.card : ℤ)).Sections,
      (∀ y ∈ S, (show (PN k N).Os y from s.app y ()) ∈ IsLocalRing.maximalIdeal ((PN k N).Os y)) ∧
      IsUnit (show (PN k N).Os x from s.app x ()) := exists_section_O1N_pow_vanishing_on_finset_ne k S hSclosed hx
end PNMonogenicVanish

/-! ### Part 3: Plane projection, Bézout bounds, Hilbert-polynomial finiteness, and fixed-curve sparseness -/

section PlaneBezoutAndHilbert

/-- **Separating plane projection and Bézout bound on a smooth projective surface (`BoundedFamilyMain`)**. -/
theorem plane_bezout_separating_surface {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp k) [IsProjective π] (hdim : topologicalKrullDim X = 2)
    {H : X.Line} (hH : H.IsVeryAmple π)
    (S : Finset (X.pt k)) (hS : ∀ u ∈ S, π.pt u = Sp.pt (RingHom.id k)) :
    (∃ p : X ⟶ P2p k, p ≫ π2p k = π ∧ (p.lineMap (O2p k)).Isomorphic H ∧ IsFinite p ∧
      ∀ a ∈ S, ∀ b ∈ S, (p ≫ prod.snd).pt a = (p ≫ prod.snd).pt b → a = b) ∧
    intersection (π2p k) (plane2p_dim k) (O2p k) (O2p k) = 1 ∧
    (∀ {w₁ w₂ : P2p k}, Order.height w₁ = 1 → Order.height w₂ = 1 → w₁ ≠ w₂ →
      ∃ d₁ d₂ : ℕ, 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ ((O2p k) ^ d₁).Isomorphic (primeLine w₁) ∧ ((O2p k) ^ d₂).Isomorphic (primeLine w₂) ∧
        intersection (π2p k) (plane2p_dim k) (primeLine w₁) (primeLine w₂) ≤ (d₁ : ℤ) * (d₂ : ℤ)) :=
  ⟨exists_plane_projection π hdim hH S hS, plane_O1_self_intersection_plane k,
   fun hw₁ hw₂ hne => plane_bezout_bound_plane k hw₁ hw₂ hne⟩
/-- Plane-curve Hilbert polynomial identity (`main.tex`, line 2564). -/
theorem planeCurve_hilbertPoly_eq (d m : ℕ) (hd : 1 ≤ d) (hm : d ≤ m + 2) :
    (((m + 2).choose 2 : ℕ) : ℤ) - (((m + 2 - d).choose 2 : ℕ) : ℤ) =
      (d : ℤ) * (m : ℤ) + 1 - (((d - 1).choose 2 : ℕ) : ℤ) := by
  have h2 : ∀ n : ℕ, (2 * n.choose 2 : ℕ) = n * (n - 1) := fun n => by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hz : ∀ n : ℕ, (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := fun n => by cases n with
    | zero => simp
    | succ n' =>
      have h' : (2 * ((n' + 1).choose 2) : ℤ) = ((n' + 1) * n' : ℕ) := by exact_mod_cast h2 (n' + 1)
      push_cast at h' ⊢; linarith
  have h1 := hz (m + 2); have h2' := hz (m + 2 - d); have h3 := hz (d - 1)
  rw [show ((m + 2 - d : ℕ) : ℤ) = (m : ℤ) + 2 - (d : ℤ) by omega] at h2'
  rw [show ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 by omega] at h3
  push_cast at h1 ⊢; linarith
/-- **Finiteness of Hilbert polynomials for integral curves of bounded degree `≤ M`** (`main.tex`, lines 2563–2565). -/
theorem hilbertPolySet_finite (M : ℕ) :
    Set.Finite { P : ℕ → ℤ | ∃ d g : ℕ, 1 ≤ d ∧ d ≤ M ∧ g ≤ (d - 1).choose 2 ∧
      P = fun m : ℕ => (d : ℤ) * (m : ℤ) + 1 - (g : ℤ) } := by classical
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 M).biUnion fun d =>
    (Finset.range ((d - 1).choose 2 + 1)).map ⟨fun g => (d, g), fun _ _ h => (Prod.mk.inj h).2⟩
  exact ((S.finite_toSet).image (fun p : ℕ × ℕ => fun m : ℕ => (p.1 : ℤ) * (m : ℤ) + 1 - (p.2 : ℤ))).subset fun P ⟨d, g, hd1, hdM, hg, hP⟩ => by
    refine ⟨(d, g), ?_, hP.symm⟩
    simp only [S, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    exact ⟨d, ⟨hd1, hdM⟩, g, Nat.lt_succ_of_le hg, rfl⟩
/-- On a fixed finite union of curves (`S : Set X` finite), any injective sequence hits `S` on a
finite (hence `DML.Sparse`) set of indices (`main.tex`, line 2596). -/
theorem finite_curves_on_fixed_union_sparse {X : Type*} {c : ℕ → X} (hc : Function.Injective c)
    {S : Set X} (hS : S.Finite) : Set.Finite { n : ℕ | c n ∈ S } ∧ DML.Sparse (fun n => c n ∈ S) :=
  ⟨hS.preimage hc.injOn, sparse_finite (hS.preimage hc.injOn)⟩
end PlaneBezoutAndHilbert

/-! ### Part 4: Minimal closed parameter subsets and `b = Δ, r > 1` Bézout contradiction -/

section MinimalClosedAndBezout

/-- **Minimal non-sparse closed parameter subset (`main.tex`, lines 2575–2578)**. -/
theorem exists_minimal_closed_non_sparse {T : Type} [TopologicalSpace T] [NoetherianSpace T]
    (A : ℕ → Prop) (c : ℕ → T) (Z₀ : Closeds T) (hZ₀ : ¬ DML.Sparse (fun n => A n ∧ c n ∈ Z₀)) :
    ∃ Z : Closeds T, Z ≤ Z₀ ∧ ¬ DML.Sparse (fun n => A n ∧ c n ∈ Z) ∧
      ∀ W : Closeds T, W < Z → DML.Sparse (fun n => A n ∧ c n ∈ W) := by classical
  obtain ⟨Z, ⟨hZ_le, hZ_ns⟩, hZ_min⟩ := wellFounded_lt.has_min
    { Z : Closeds T | Z ≤ Z₀ ∧ ¬ DML.Sparse (fun n => A n ∧ c n ∈ Z) } ⟨Z₀, le_rfl, hZ₀⟩
  exact ⟨Z, hZ_le, hZ_ns, fun W hWZ => by_contra fun hW => hZ_min W ⟨hWZ.le.trans hZ_le, hW⟩ hWZ⟩
/-- **Irreducible minimal non-sparse closed subset (`main.tex`, lines 2575–2578)**. -/
theorem exists_irreducible_minimal_closed_non_sparse {T : Type} [TopologicalSpace T] [NoetherianSpace T]
    (A : ℕ → Prop) (c : ℕ → T) (Z₀ : Closeds T) (hZ₀ : ¬ DML.Sparse (fun n => A n ∧ c n ∈ Z₀)) :
    ∃ Z : Closeds T, Z ≤ Z₀ ∧ IsIrreducible (Z : Set T) ∧ ¬ DML.Sparse (fun n => A n ∧ c n ∈ Z) ∧
      ∀ W : Closeds T, W < Z → DML.Sparse (fun n => A n ∧ c n ∈ W) := by classical
  obtain ⟨Z, hZ_le, hZ_ns, hZ_min⟩ := exists_minimal_closed_non_sparse A c Z₀ hZ₀
  have hZ_ne : (Z : Set T).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; apply hZ_ns; apply sparse_finite
    convert Set.finite_empty; ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hcZ⟩; exact Set.notMem_empty (c n) (hempty ▸ (hcZ : c n ∈ (Z : Set T)))
  refine ⟨Z, hZ_le, ⟨hZ_ne, fun U₁ U₂ hU₁ hU₂ hne₁ hne₂ => ?_⟩, hZ_ns, hZ_min⟩
  by_contra hempty
  let C₁ : Closeds T := ⟨(Z : Set T) \ U₁, Z.isClosed.sdiff hU₁⟩
  let C₂ : Closeds T := ⟨(Z : Set T) \ U₂, Z.isClosed.sdiff hU₂⟩
  have hunion : (fun n => A n ∧ c n ∈ Z) = fun n => (A n ∧ c n ∈ (C₁ : Set T)) ∨ (A n ∧ c n ∈ (C₂ : Set T)) := by
    funext n; apply propext; constructor
    · rintro ⟨hA, hcZ⟩; by_cases h1 : c n ∈ U₁
      · exact Or.inr ⟨hA, hcZ, fun h2 => hempty ⟨c n, hcZ, h1, h2⟩⟩
      · exact Or.inl ⟨hA, hcZ, h1⟩
    · rintro (⟨hA, hcZ, _⟩ | ⟨hA, hcZ, _⟩) <;> exact ⟨hA, hcZ⟩
  have hnot_both : ¬ DML.Sparse (fun n => A n ∧ c n ∈ (C₁ : Set T)) ∨ ¬ DML.Sparse (fun n => A n ∧ c n ∈ (C₂ : Set T)) := by
    by_contra h; push Not at h; exact hZ_ns (hunion ▸ h.1.union h.2)
  rcases hnot_both with h1 | h2
  · exact h1 (hZ_min C₁ (lt_of_le_of_ne (fun _ hx => hx.1) fun heq => by obtain ⟨x, hxZ, hxU₁⟩ := hne₁; rw [← heq] at hxZ; exact hxZ.2 hxU₁))
  · exact h2 (hZ_min C₂ (lt_of_le_of_ne (fun _ hx => hx.1) fun heq => by obtain ⟨x, hxZ, hxU₂⟩ := hne₂; rw [← heq] at hxZ; exact hxZ.2 hxU₂))
/-- **Plane-projection Bézout contradiction for `b = Δ, r > 1` (`main.tex`, lines 2621–2628)**. -/
theorem bezout_excludes_b_eq_Delta_high_dim {k : Type} [Field k] [IsAlgClosed k]
    {w₁ w₂ : P2p k} (_hw₁ : Order.height w₁ = 1) (_hw₂ : Order.height w₂ = 1) (_hne : w₁ ≠ w₂) {M : ℕ} {I : ℤ}
    (hbezout : ∀ d₁ d₂ : ℕ, 1 ≤ d₁ ∧ 1 ≤ d₂ → ((O2p k) ^ d₁).Isomorphic (primeLine w₁) →
      ((O2p k) ^ d₂).Isomorphic (primeLine w₂) → I ≤ (d₁ : ℤ) * (d₂ : ℤ))
    (hdeg₁ : ∃ d₁ : ℕ, 1 ≤ d₁ ∧ d₁ ≤ M ∧ ((O2p k) ^ d₁).Isomorphic (primeLine w₁))
    (hdeg₂ : ∃ d₂ : ℕ, 1 ≤ d₂ ∧ d₂ ≤ M ∧ ((O2p k) ^ d₂).Isomorphic (primeLine w₂))
    (hlarge : ((M * M : ℕ) : ℤ) < I) : False := by
  obtain ⟨d₁, hd₁_pos, hd₁_le, hiso₁⟩ := hdeg₁; obtain ⟨d₂, hd₂_pos, hd₂_le, hiso₂⟩ := hdeg₂
  have hM2 : (d₁ : ℤ) * (d₂ : ℤ) ≤ ((M * M : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul hd₁_le hd₂_le
  linarith [hbezout d₁ d₂ ⟨hd₁_pos, hd₂_pos⟩ hiso₁ hiso₂]
/-- **Direct surface plane-projection Bézout contradiction**. -/
theorem surface_plane_bezout_contradiction {k : Type} [Field k] [IsAlgClosed k]
    {w₁ w₂ : P2p k} (hw₁ : Order.height w₁ = 1) (hw₂ : Order.height w₂ = 1) (hne : w₁ ≠ w₂) {M : ℕ}
    (hd₁ : ∃ d₁ : ℕ, 1 ≤ d₁ ∧ d₁ ≤ M ∧ ((O2p k) ^ d₁).Isomorphic (primeLine w₁))
    (hd₂ : ∃ d₂ : ℕ, 1 ≤ d₂ ∧ d₂ ≤ M ∧ ((O2p k) ^ d₂).Isomorphic (primeLine w₂))
    (hbig : ((M * M : ℕ) : ℤ) < intersection (π2p k) (plane2p_dim k) (primeLine w₁) (primeLine w₂)) : False := by
  obtain ⟨d₁, _, hd₁_le, hL₁⟩ := hd₁; obtain ⟨d₂, _, hd₂_le, hL₂⟩ := hd₂
  refine bezout_excludes_b_eq_Delta_high_dim hw₁ hw₂ hne (fun a b _ ha hb => ?_)
    ⟨d₁, by omega, hd₁_le, hL₁⟩ ⟨d₂, by omega, hd₂_le, hL₂⟩ hbig
  have hEq : intersection (π2p k) (plane2p_dim k) (primeLine w₁) (primeLine w₂) =
      intersection (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) ((O2p k) ^ d₂) := by
    calc intersection (π2p k) (plane2p_dim k) (primeLine w₁) (primeLine w₂)
        = intersection (π2p k) (plane2p_dim k) ((O2p k) ^ a) (primeLine w₂) := (intersection_iso_left (π2p k) (plane2p_dim k) ha (primeLine w₂)).symm
      _ = intersection (π2p k) (plane2p_dim k) ((O2p k) ^ a) ((O2p k) ^ b) := by
          rw [intersection_comm (π2p k) (plane2p_dim k) ((O2p k) ^ a) (primeLine w₂),
              intersection_comm (π2p k) (plane2p_dim k) ((O2p k) ^ a) ((O2p k) ^ b)]
          exact (intersection_iso_left (π2p k) (plane2p_dim k) hb ((O2p k) ^ a)).symm
      _ = intersection (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) ((O2p k) ^ b) := (intersection_iso_left (π2p k) (plane2p_dim k) (hL₁.trans ha.symm) ((O2p k) ^ b)).symm
      _ = intersection (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) ((O2p k) ^ d₂) := by
          rw [intersection_comm (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) ((O2p k) ^ b),
              intersection_comm (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) ((O2p k) ^ d₂)]
          exact (intersection_iso_left (π2p k) (plane2p_dim k) (hL₂.trans hb.symm) ((O2p k) ^ d₁)).symm
  have hprod : intersection (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) ((O2p k) ^ d₂) = (d₁ : ℤ) * (d₂ : ℤ) := by
    rw [← zpow_natCast (O2p k) d₁, intersection_comm (π2p k) (plane2p_dim k), intersection_zpow,
        intersection_comm (π2p k) (plane2p_dim k), ← zpow_natCast (O2p k) d₂, intersection_zpow,
        plane_O1_self_intersection_plane (k := k)]; ring
  rw [hEq, hprod] at hbig
  have hM2 : (d₁ : ℤ) * (d₂ : ℤ) ≤ ((M * M : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul hd₁_le hd₂_le
  linarith
end MinimalClosedAndBezout

/-! ### Part 5: Complete `lem:boundedfamily` sparse theorem & `RapidDML` closure -/

section BoundedFamilySparse

/-- **Parameter-space package for bounded-degree curves (`main.tex`, §13, lines 2563–2630)**. -/
structure BoundedFamilyParameterSpace where
  deg : ℕ → ℕ
  T : ℕ → Type
  [topT : ∀ M, TopologicalSpace (T M)]
  [noethT : ∀ M, NoetherianSpace (T M)]
  param : ∀ M : ℕ, ℕ → T M
  minimal_excluded : ∀ (M : ℕ) (Z : Closeds (T M)), IsIrreducible (Z : Set (T M)) →
    ¬ DML.Sparse (fun n => deg n ≤ M ∧ param M n ∈ Z) →
    (∀ W : Closeds (T M), W < Z → DML.Sparse (fun n => deg n ≤ M ∧ param M n ∈ W)) → False
attribute [instance] BoundedFamilyParameterSpace.topT BoundedFamilyParameterSpace.noethT
/-- **Complete `lem:boundedfamily` (`main.tex`, §13, lines 2555–2631)**:
for any bounded-degree curve family admitting a `BoundedFamilyParameterSpace`, the indices of
degree at most `M` have upper Banach density zero (`DML.Sparse`) for every fixed `M : ℕ`. -/
theorem lem_boundedfamily_of_parameterSpace (B : BoundedFamilyParameterSpace) (M : ℕ) :
    DML.Sparse (fun n => B.deg n ≤ M) := by
  by_contra hns
  obtain ⟨Z, _, hZ_irr, hZ_ns, hZ_min⟩ := exists_irreducible_minimal_closed_non_sparse
    (fun n => B.deg n ≤ M) (B.param M) (⊤ : Closeds (B.T M)) (fun h => hns (h.mono fun _ hn => ⟨hn, trivial⟩))
  exact B.minimal_excluded M Z hZ_irr hZ_ns hZ_min
/-- **General minimal-closed `lem:boundedfamily` theorem (`main.tex`, §13, lines 2555–2631)**. -/
theorem lem_boundedfamily_sparse {T : Type} [TopologicalSpace T] [NoetherianSpace T]
    {A : ℕ → Prop} {p : ℕ → T}
    (hmin : ∀ Z : Closeds T, IsIrreducible (Z : Set T) → ¬ DML.Sparse (fun n => A n ∧ p n ∈ Z) →
      (∀ W : Closeds T, W < Z → DML.Sparse (fun n => A n ∧ p n ∈ W)) → False) : DML.Sparse A := by
  by_contra hns
  obtain ⟨Z, _, hZ_irr, hZ_ns, hZ_min⟩ := exists_irreducible_minimal_closed_non_sparse
    A p (⊤ : Closeds T) (fun h => hns (h.mono fun _ hn => ⟨hn, trivial⟩))
  exact hmin Z hZ_irr hZ_ns hZ_min
/-- **Natural-density-zero bound from `DML.Sparse`**. -/
theorem boundedfamily_natural_density_zero {A : ℕ → Prop} (hA : DML.Sparse A) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n : ℕ in atTop, (DML.count A 0 n : ℝ) ≤ ρ * (n : ℝ) := by
  intro ρ hρ; by_cases hρ1 : 1 ≤ ρ
  · filter_upwards with n
    have hle : DML.count A 0 n ≤ n := by
      unfold DML.count; simp only [zero_add]
      simpa [Nat.card_Ico] using Finset.card_le_card (Finset.filter_subset A (Finset.Ico 0 n))
    have hle_r : (DML.count A 0 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    exact le_trans hle_r (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  · obtain ⟨k, hk⟩ := exists_nat_gt (1 / ρ); obtain ⟨N, hN⟩ := hA k
    filter_upwards [eventually_ge_atTop N] with n hn
    have hreal : (k : ℝ) * (DML.count A 0 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN n hn 0
    have hρk : 1 ≤ ρ * (k : ℝ) := by
      have h2 := mul_lt_mul_of_pos_right hk hρ; rw [div_mul_cancel₀ 1 hρ.ne'] at h2; linarith
    exact le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (DML.count A 0 n)]) (mul_le_mul_of_nonneg_left hreal hρ.le)
/-- **Curve degree unboundedness from `lem:boundedfamily` (`main.tex`, §13)**. -/
theorem boundedfamily_degree_unbounded {D : ℕ → ℕ} (hsparse : ∀ M : ℕ, DML.Sparse (fun i => D i ≤ M)) :
    ∀ M : ℕ, ∃ i : ℕ, M < D i := by
  intro M; by_contra h; push Not at h; obtain ⟨N, hN⟩ := hsparse M 2
  have hn := hN (max N 2) (le_max_left N 2) 0
  have hcount : DML.count (fun i => D i ≤ M) 0 (max N 2) = max N 2 := by
    unfold DML.count; simp only [zero_add]
    have hle : ∀ (P : ℕ → Prop) [DecidablePred P], (∀ i ∈ Finset.Ico 0 (max N 2), P i) →
        (Finset.filter P (Finset.Ico 0 (max N 2))).card = max N 2 := fun P _ hP => by
      rw [Finset.filter_true_of_mem hP, Nat.card_Ico, Nat.sub_zero]
    exact @hle (fun i => D i ≤ M) (fun _ => Classical.propDecidable _) fun i _ => h i
  rw [hcount] at hn; have hge2 : 2 ≤ max N 2 := le_max_right N 2; omega
theorem boundedfamily_not_bddAbove {D : ℕ → ℕ} (hunb : ∀ M : ℕ, ∃ i : ℕ, M < D i) :
    ¬ BddAbove (Set.range D) := fun ⟨B, hB⟩ => let ⟨i, hi⟩ := hunb B; not_lt_of_ge (hB ⟨i, rfl⟩ : D i ≤ B) hi
/-- **Exclusion of bounded `D_i / m_i` ratios (`main.tex`, §13.2, lines 2648–2651 & 2741–2746)**. -/
theorem boundedfamily_excludes_bounded_ratio {D m : ℕ → ℕ} {Δ C B r : ℝ}
    (hΔ0 : 0 ≤ Δ) (hr1 : 1 < r) (hΔr : Δ ≤ r) (hC : 0 < C) (hB : 0 ≤ B)
    (hm_bound : ∀ i, (m i : ℝ) ≤ C * Δ ^ i) (hsparse : ∀ M : ℕ, DML.Sparse (fun i => D i ≤ M))
    (hratio : ∀ i : ℕ, (D i : ℝ) ≤ B * r⁻¹ ^ i * (m i : ℝ)) : False := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  let M : ℕ := Nat.ceil (B * C)
  have hD_le : ∀ i : ℕ, D i ≤ M := fun i => by
    have h1 : (D i : ℝ) ≤ B * C * (Δ / r) ^ i := by
      calc (D i : ℝ) ≤ B * r⁻¹ ^ i * (m i : ℝ) := hratio i
        _ ≤ B * r⁻¹ ^ i * (C * Δ ^ i) := mul_le_mul_of_nonneg_left (hm_bound i) (mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hr_pos.le) i))
        _ = B * C * (Δ / r) ^ i := by rw [div_pow, inv_pow]; ring
    have h3 : B * C * (Δ / r) ^ i ≤ B * C := by
      nlinarith [pow_le_one₀ (div_nonneg hΔ0 hr_pos.le) ((div_le_one hr_pos).mpr hΔr) (n := i), mul_nonneg hB hC.le]
    exact_mod_cast le_trans h1 (le_trans h3 (Nat.le_ceil (B * C)))
  obtain ⟨i, hi⟩ := boundedfamily_degree_unbounded hsparse M; exact not_lt_of_ge (hD_le i) hi
/-- **Sublinear root degree exclusion (`main.tex`, §13.2, line 2742)**. -/
theorem boundedfamily_excludes_sublinear_root_ratio {D m : ℕ → ℕ} {Δ C B : ℝ}
    (hΔ : 1 < Δ) (hC : 0 < C) (hB : 0 ≤ B) (hm_bound : ∀ i, (m i : ℝ) ≤ C * Δ ^ i)
    (hsparse : ∀ M : ℕ, DML.Sparse (fun i => D i ≤ M))
    (hratio : ∀ i : ℕ, (D i : ℝ) ≤ B * Δ⁻¹ ^ i * (m i : ℝ)) : False :=
  boundedfamily_excludes_bounded_ratio (le_trans zero_le_one hΔ.le) hΔ le_rfl hC hB hm_bound hsparse hratio
end BoundedFamilySparse
end DML.BoundedFamilyClosure
