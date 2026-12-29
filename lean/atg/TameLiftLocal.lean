import TameLiftDML
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.Module

/-!
# Complete-Local-Ring Lifting Core for `lem:tame`

Pure commutative-algebra helpers used by `TameLiftBall.lean`:
1. `BallBaseChange`: reducible base-change alias for clean `CommRing`/`Algebra` synthesis.
2. `isAdicComplete_map_of_finite`: any finite algebra `S` over a Noetherian local ring `R` is
   `((maximalIdeal R).map (algebraMap R S))`-adically complete (via Going-Up + `IsHausdorff.of_le_jacobson`
   and sequential lifting along a finite generating set — no `IsLocalRing S` or `Module.Free` needed).
3. `tame_lift_over_complete_local`: lifts a section `lam₀ : S₀ →ₐ[B] L` of a finite étale algebra
   to `lamTilde : S₀ →ₐ[B] RL` over any `I`-adically complete Noetherian local ring `(RL, maximalIdeal RL)`
   with residue field `L`.
-/

noncomputable section

namespace DML.TameLift

open IsLocalRing
open scoped TensorProduct

/-- Reducible base-change alias so `CommRing` and `Algebra` synthesize cleanly. -/
abbrev BallBaseChange (B RL S : Type*) [CommRing B] [CommRing RL] [CommRing S]
    [Algebra B RL] [Algebra B S] := RL ⊗[B] S

/-- Polymorphic characterization `(I.map (algebraMap R S)) ^ n = I ^ n • ⊤` for any `R`-algebra `S`. -/
lemma ideal_map_pow_eq_smul_top {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) :
    ∀ (n : ℕ) (z : S), z ∈ (I.map (algebraMap R S)) ^ n ↔ z ∈ I ^ n • (⊤ : Submodule R S) := by
  let J : Ideal S := I.map (algebraMap R S)
  have hJ_le_smul : ∀ c : S, c ∈ J → c ∈ I • (⊤ : Submodule R S) := fun c hc => by
    let M : Ideal S :=
      { carrier := { y | y ∈ I • (⊤ : Submodule R S) }
        add_mem' := fun {u v} hu hv => Submodule.add_mem (I • (⊤ : Submodule R S)) hu hv
        zero_mem' := Submodule.zero_mem (I • (⊤ : Submodule R S))
        smul_mem' := fun s {u} hu => by
          rw [smul_eq_mul]
          change s * u ∈ I • (⊤ : Submodule R S)
          refine Submodule.smul_induction_on (p := fun t => s * t ∈ I • (⊤ : Submodule R S)) hu
            (fun r hr x _ => by
              rw [show s * (r • x) = r • (s * x) by
                rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]]
              exact Submodule.smul_mem_smul hr Submodule.mem_top)
            (fun _ _ h1 h2 => by rw [mul_add]; exact Submodule.add_mem _ h1 h2) }
    exact (Ideal.map_le_iff_le_comap (I := I) (K := M).mpr fun r hr => by
      change algebraMap R S r ∈ I • (⊤ : Submodule R S)
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul hr Submodule.mem_top) hc
  intro n
  induction n with
  | zero =>
    intro z
    rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Submodule.top_smul]
    exact ⟨fun _ => Submodule.mem_top, fun _ => Submodule.mem_top⟩
  | succ n ih =>
    intro z
    rw [pow_succ, pow_succ]
    constructor
    · intro hz
      refine Submodule.mul_induction_on (C := fun y => y ∈ I ^ (n + 1) • (⊤ : Submodule R S)) hz
        (fun a ha c hc => ?_) (fun _ _ hx hy => Submodule.add_mem _ hx hy)
      have ha' : a ∈ I ^ n • (⊤ : Submodule R S) := (ih a).mp ha
      have hc' : c ∈ I • (⊤ : Submodule R S) := hJ_le_smul c hc
      refine Submodule.smul_induction_on ha' (fun r hr x _ => ?_)
        (fun _ _ h1 h2 => by rw [add_mul]; exact Submodule.add_mem _ h1 h2)
      refine Submodule.smul_induction_on hc' (fun s hs y _ => ?_)
        (fun _ _ h1 h2 => by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
      rw [show (r • x) * (s • y) = (r * s) • (x * y) by
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]; ring]
      exact Submodule.smul_mem_smul (by rw [pow_succ]; exact Ideal.mul_mem_mul hr hs) Submodule.mem_top
    · intro hz
      refine Submodule.smul_induction_on hz (fun r hr x _ => ?_)
        (fun _ _ h1 h2 => Ideal.add_mem _ h1 h2)
      rw [Algebra.smul_def]
      have hr_mul : r ∈ I ^ n * I := by rw [← pow_succ]; exact hr
      exact Submodule.mul_induction_on (C := fun t => algebraMap R S t * x ∈ J ^ n * J) hr_mul
        (fun a ha b hb => by
          rw [map_mul, mul_assoc, show algebraMap R S a * (algebraMap R S b * x) =
            (algebraMap R S a * x) * algebraMap R S b by ring]
          exact Ideal.mul_mem_mul
            ((ih (algebraMap R S a * x)).mpr (by
              rw [← Algebra.smul_def]; exact Submodule.smul_mem_smul ha Submodule.mem_top))
            (Ideal.mem_map_of_mem _ hb))
        (fun u v hu hv => by rw [map_add, add_mul]; exact Ideal.add_mem _ hu hv)

/-- Any finite algebra `S` over a Noetherian local ring `R` is
`((maximalIdeal R).map (algebraMap R S))`-adically complete. -/
theorem isAdicComplete_map_of_finite {R S : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [CommRing S] [Algebra R S]
    [Module.Finite R S] :
    IsAdicComplete ((maximalIdeal R).map (algebraMap R S)) S := by
  classical
  let I : Ideal R := maximalIdeal R
  let J : Ideal S := I.map (algebraMap R S)
  have hJ_pow : ∀ (n : ℕ) (z : S), z ∈ J ^ n ↔ z ∈ I ^ n • (⊤ : Submodule R S) :=
    fun n z => ideal_map_pow_eq_smul_top I n z
  have hJ_le_jac : J ≤ Ideal.jacobson (⊥ : Ideal S) := by
    rw [Ideal.jacobson, le_sInf_iff]
    intro m hm
    have hm' : m.IsMaximal := hm.2
    have hint : (algebraMap R S).IsIntegral := (Algebra.IsIntegral.of_finite R S).isIntegral
    have hc : (m.comap (algebraMap R S)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R S) hint m
    have hq : m.comap (algebraMap R S) = I := IsLocalRing.eq_maximalIdeal hc
    exact Ideal.map_le_iff_le_comap.mpr (hq ▸ le_rfl)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have hHaus : IsHausdorff J S := IsHausdorff.of_le_jacobson (I := J) S hJ_le_jac
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := S)
  let d : ℕ := T.card
  let g : Fin d → S := fun i => (T.equivFin.symm i).1
  have hg : Submodule.span R (Set.range g) = ⊤ := by
    rw [← hT]; congr 1; ext x
    simp only [Set.mem_range, g]
    constructor
    · rintro ⟨i, rfl⟩; exact (T.equivFin.symm i).2
    · intro hx; exact ⟨T.equivFin ⟨x, hx⟩, by simp⟩
  let π : (Fin d → R) →ₗ[R] S :=
    { toFun := fun x => ∑ i : Fin d, x i • g i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.smul_sum, smul_smul] }
  have hπ_surj : Function.Surjective π := fun s => by
    have hs : s ∈ Submodule.span R (Set.range g) := hg ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hs
    obtain ⟨x, rfl⟩ := hs
    exact ⟨x, rfl⟩
  have hπ_pow : ∀ n : ℕ, (I ^ n • (⊤ : Submodule R (Fin d → R))).map π = I ^ n • (⊤ : Submodule R S) := by
    intro n
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hπ_surj]
  have hfree_fd : IsAdicComplete (I.map (algebraMap R (Fin d → R))) (Fin d → R) :=
    isAdicComplete_map_of_free (R := R) (S := Fin d → R) (I := I)
  have hfd_mem : ∀ (n : ℕ) (x : Fin d → R),
      x ∈ I ^ n • (⊤ : Submodule R (Fin d → R)) ↔ x ∈ (I.map (algebraMap R (Fin d → R))) ^ n :=
    fun n x => (ideal_map_pow_eq_smul_top I n x).symm
  have hprec_fd : IsPrecomplete I (Fin d → R) := by
    refine ⟨fun {a} ha => ?_⟩
    have ha' : ∀ {m n : ℕ}, m ≤ n →
        a m ≡ a n [SMOD ((I.map (algebraMap R (Fin d → R))) ^ m • (⊤ : Ideal (Fin d → R)))] :=
      fun {m n} hmn => SModEq.sub_mem.mpr (by
        rw [smul_eq_mul, Ideal.mul_top]; exact (hfd_mem m _).mp (SModEq.sub_mem.mp (ha hmn)))
    obtain ⟨B, hB⟩ := hfree_fd.toIsPrecomplete.prec ha'
    exact ⟨B, fun n => SModEq.sub_mem.mpr ((hfd_mem n _).mpr (by
      rw [← Ideal.mul_top ((I.map (algebraMap R (Fin d → R))) ^ n), ← smul_eq_mul]
      exact SModEq.sub_mem.mp (hB n)))⟩
  have hPrec : IsPrecomplete J S := by
    refine ⟨fun {a} ha => ?_⟩
    have hstep : ∀ n : ℕ, ∃ y : Fin d → R, y ∈ I ^ n • (⊤ : Submodule R (Fin d → R)) ∧
        π y = a (n + 1) - a n := fun n => by
      have h1 : a (n + 1) - a n ∈ I ^ n • (⊤ : Submodule R S) := by
        rw [← hJ_pow n (a (n + 1) - a n)]
        have hsym := SModEq.sub_mem.mp (ha (Nat.le_succ n)).symm
        rw [smul_eq_mul, Ideal.mul_top] at hsym
        exact hsym
      rw [← hπ_pow n] at h1
      obtain ⟨y, hy, hya⟩ := h1
      exact ⟨y, hy, hya⟩
    let x : ℕ → (Fin d → R) := Nat.rec (Classical.choose (hπ_surj (a 0)))
      (fun n prev => prev + Classical.choose (hstep n))
    have hx_π : ∀ n : ℕ, π (x n) = a n := fun n => by
      induction n with
      | zero => exact Classical.choose_spec (hπ_surj (a 0))
      | succ n ih =>
        change π (x n + Classical.choose (hstep n)) = a (n + 1)
        rw [map_add, ih, (Classical.choose_spec (hstep n)).2, add_sub_cancel]
    have hx_diff : ∀ n : ℕ, x (n + 1) - x n ∈ I ^ n • (⊤ : Submodule R (Fin d → R)) := fun n => by
      change (x n + Classical.choose (hstep n)) - x n ∈ _
      rw [add_sub_cancel_left]
      exact (Classical.choose_spec (hstep n)).1
    have hx_cauchy : ∀ {m n : ℕ}, m ≤ n → x m ≡ x n [SMOD (I ^ m • (⊤ : Submodule R (Fin d → R)))] := by
      intro m n hmn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      induction k with
      | zero => simp
      | succ k ih =>
        refine (ih (Nat.le_add_right m k)).trans ?_
        symm; rw [SModEq.sub_mem]
        exact Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_add_right m k)) le_rfl (hx_diff (m + k))
    obtain ⟨B, hB⟩ := hprec_fd.prec hx_cauchy
    refine ⟨π B, fun n => ?_⟩
    rw [SModEq.sub_mem, ← hx_π n, ← map_sub]
    have hBn : x n - B ∈ I ^ n • (⊤ : Submodule R (Fin d → R)) := SModEq.sub_mem.mp (hB n)
    have hmem : π (x n - B) ∈ J ^ n • (⊤ : Ideal S) := by
      rw [smul_eq_mul, Ideal.mul_top, hJ_pow n]
      rw [← hπ_pow n]
      exact Submodule.mem_map_of_mem hBn
    exact hmem
  exact { toIsPrecomplete := hPrec, toIsHausdorff := hHaus }

/-- Universe-polymorphic characterization of `J.map ((Ideal.Quotient.mk I).comp (algebraMap R S))`. -/
private lemma mem_map_mk_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal S) (J : Ideal R) (q : S ⧸ I) :
    q ∈ J.map ((Ideal.Quotient.mk I).comp (algebraMap R S)) ↔
      ∃ a ∈ J • (⊤ : Submodule R S), Ideal.Quotient.mk I a = q := by
  constructor
  · intro hq
    let K : Ideal (S ⧸ I) :=
      { carrier := { y | ∃ a ∈ J • (⊤ : Submodule R S), Ideal.Quotient.mk I a = y }
        add_mem' := fun ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩ =>
          ⟨a₁ + a₂, Submodule.add_mem _ ha₁ ha₂, by rw [map_add, h₁, h₂]⟩
        zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
        smul_mem' := fun c {u} ⟨a, ha, h⟩ => by
          obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective c
          refine ⟨x * a, ?_, by rw [map_mul, hx, h, smul_eq_mul]⟩
          refine Submodule.smul_induction_on ha
            (fun r hr s _ => by
              rw [show x * (r • s) = r • (x * s) by
                rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]]
              exact Submodule.smul_mem_smul hr Submodule.mem_top)
            (fun _ _ h1 h2 => by rw [mul_add]; exact Submodule.add_mem _ h1 h2) }
    have hle : J.map ((Ideal.Quotient.mk I).comp (algebraMap R S)) ≤ K :=
      Ideal.map_le_iff_le_comap.mpr fun r hr =>
        ⟨algebraMap R S r, by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem_smul hr Submodule.mem_top, rfl⟩
    exact hle hq
  · rintro ⟨a, ha, rfl⟩
    refine Submodule.smul_induction_on ha
      (fun r hr s _ => by
        rw [Algebra.smul_def, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr))
      (fun _ _ h1 h2 => by rw [map_add]; exact Ideal.add_mem _ h1 h2)

/-- Helper 1 for `idempotent_quotient_residue_field`: maximality of `(maximalIdeal RL).map`. -/
private lemma idempotent_quotient_isMaximal
    {RL L Q₁ : Type*} [CommRing RL] [Field L] [CommRing Q₁]
    [IsLocalRing RL] [Algebra RL L] [Algebra RL Q₁]
    (eRes : ResidueField RL ≃+* L)
    (heRes : ∀ r : RL, eRes (IsLocalRing.residue RL r) = algebraMap RL L r)
    (eQ₁_L : (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))) ≃+* L)
    (heQ₁_L_r : ∀ r : RL,
      eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁)) (algebraMap RL Q₁ r)) =
        algebraMap RL L r) :
    ((maximalIdeal RL).map (algebraMap RL Q₁)).IsMaximal := by
  have hlift_r : ∀ c : L, ∃ r : RL, algebraMap RL L r = c := fun c =>
    ⟨(Ideal.Quotient.mk_surjective (eRes.symm c)).choose, by
      rw [← heRes]
      have hspec := (Ideal.Quotient.mk_surjective (eRes.symm c)).choose_spec
      have : IsLocalRing.residue RL (Ideal.Quotient.mk_surjective (eRes.symm c)).choose = eRes.symm c := hspec
      rw [this, eRes.apply_symm_apply]⟩
  have h1_notin : (1 : Q₁) ∉ (maximalIdeal RL).map (algebraMap RL Q₁) := by
    intro h1top
    have h0 : eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁)) 1) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr h1top]; exact map_zero _
    rw [map_one (Ideal.Quotient.mk _), map_one eQ₁_L] at h0
    exact one_ne_zero h0
  rw [Ideal.isMaximal_iff]
  refine ⟨h1_notin, fun J' x hle hx hxJ => by
    have hne : eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁)) x) ≠ 0 :=
      fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp (eQ₁_L.injective (h.trans (map_zero _).symm)))
    obtain ⟨rL, hrL⟩ := hlift_r (eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁)) x))⁻¹
    have hcomm : eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁)) (algebraMap RL Q₁ rL)) =
        (eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁)) x))⁻¹ := by
      rw [heQ₁_L_r rL, hrL]
    have h1mem : x * algebraMap RL Q₁ rL - 1 ∈ (maximalIdeal RL).map (algebraMap RL Q₁) :=
      Ideal.Quotient.eq_zero_iff_mem.mp (eQ₁_L.injective (by
        simp only [map_sub, map_mul, map_one, map_zero, hcomm, mul_inv_cancel₀ hne, sub_self]))
    have hsub := J'.sub_mem (J'.mul_mem_right (algebraMap RL Q₁ rL) hxJ) (hle h1mem)
    have heq : x * algebraMap RL Q₁ rL - (x * algebraMap RL Q₁ rL - 1) = 1 := by ring
    rwa [heq] at hsub⟩

/-- Helper 2 for `idempotent_quotient_residue_field`: rank-one special fiber over `ResidueField RL`. -/
private lemma idempotent_quotient_rank_one
    {RL L Q₁ : Type*} [CommRing RL] [Field L] [CommRing Q₁]
    [IsLocalRing RL] [Algebra RL L] [Algebra RL Q₁]
    (eRes : ResidueField RL ≃+* L)
    (heRes : ∀ r : RL, eRes (IsLocalRing.residue RL r) = algebraMap RL L r)
    (hQ₁_field : Field (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))))
    (eQ₁_L : (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))) ≃+* L)
    (heQ₁_L_r : ∀ r : RL,
      eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁)) (algebraMap RL Q₁ r)) =
        algebraMap RL L r)
    (hAlg : Algebra (ResidueField RL) (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))))
    (hAlg_res : ∀ a : RL,
      @algebraMap (ResidueField RL) (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))) _ _ hAlg
        (IsLocalRing.residue RL a) =
      Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁)) (algebraMap RL Q₁ a)) :
    @Module.finrank (ResidueField RL) (Q₁ ⧸ (maximalIdeal RL).map (algebraMap RL Q₁))
      _ _ hAlg.toModule = 1 := by
  let K := Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))
  let : Algebra (ResidueField RL) K := hAlg
  have : Nontrivial K := by let : Field K := hQ₁_field; infer_instance
  have hlift_r : ∀ c : L, ∃ r : RL, algebraMap RL L r = c := fun c =>
    ⟨(Ideal.Quotient.mk_surjective (eRes.symm c)).choose, by
      rw [← heRes]
      have hspec := (Ideal.Quotient.mk_surjective (eRes.symm c)).choose_spec
      have : IsLocalRing.residue RL (Ideal.Quotient.mk_surjective (eRes.symm c)).choose = eRes.symm c := hspec
      rw [this, eRes.apply_symm_apply]⟩
  let φ : ResidueField RL →ₗ[ResidueField RL] K :=
    LinearMap.toSpanSingleton (ResidueField RL) K (1 : K)
  have hsurj : Function.Surjective φ := fun y => by
    refine ⟨eRes.symm (eQ₁_L y), ?_⟩
    change eRes.symm (eQ₁_L y) • (1 : K) = y
    rw [Algebra.smul_def, mul_one]
    apply eQ₁_L.injective
    obtain ⟨r, hrL⟩ := hlift_r (eQ₁_L y)
    have h2 : IsLocalRing.residue RL r = eRes.symm (eQ₁_L y) :=
      eRes.injective ((heRes r).trans (hrL.trans (eRes.apply_symm_apply _).symm))
    rw [← h2]
    change eQ₁_L (@algebraMap (ResidueField RL) K _ _ hAlg (IsLocalRing.residue RL r)) = eQ₁_L y
    rw [hAlg_res r, heQ₁_L_r r, hrL]
  have hinj : Function.Injective φ := fun c₁ c₂ h => by
    have h0 : (c₁ - c₂) • (1 : K) = 0 := by
      rw [sub_smul, show c₁ • (1 : K) = c₂ • (1 : K) from h, sub_self]
    rcases smul_eq_zero.mp h0 with hc | h1
    · exact sub_eq_zero.mp hc
    · exact (one_ne_zero h1).elim
  let eK : ResidueField RL ≃ₗ[ResidueField RL] K := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  change Module.finrank (ResidueField RL) K = 1
  rw [← eK.finrank_eq, Module.finrank_self]

/-- Given a finite étale quotient `Q₁` of `SL ⧸ (1 - e)` whose residue ring is isomorphic to `L`
via `eQ₁_L` compatible with `RL → Q₁ → L`, deduce `Field (Q₁ ⧸ JQ₁)` and `Q₁ ≃ₐ[RL] RL`. -/
private def idempotent_quotient_residue_field
    {RL L Q₁ : Type*} [CommRing RL] [Field L] [CommRing Q₁]
    [IsNoetherianRing RL] [IsLocalRing RL]
    [Algebra RL L] [Algebra RL Q₁]
    [Module.Finite RL Q₁] [Algebra.Etale RL Q₁]
    (eRes : ResidueField RL ≃+* L)
    (heRes : ∀ r : RL, eRes (IsLocalRing.residue RL r) = algebraMap RL L r)
    (eQ₁_L : (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))) ≃+* L)
    (heQ₁_L_r : ∀ r : RL,
      eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁)) (algebraMap RL Q₁ r)) =
        algebraMap RL L r) :
    PProd (Field (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁)))) (Nonempty (Q₁ ≃ₐ[RL] RL)) := by
  have hmax := idempotent_quotient_isMaximal eRes heRes eQ₁_L heQ₁_L_r
  have : ((maximalIdeal RL).map (algebraMap RL Q₁)).IsMaximal := hmax
  have hF : Field (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))) := Ideal.Quotient.field _
  have hrank := idempotent_quotient_rank_one eRes heRes hF eQ₁_L heQ₁_L_r
    (Ideal.Quotient.algebraQuotientOfLEComap (p := maximalIdeal RL) Ideal.le_comap_map)
    (fun a => by
      change Ideal.Quotient.lift (maximalIdeal RL) (algebraMap RL (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))))
        (fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
        (Ideal.Quotient.mk (maximalIdeal RL) a) = _
      rw [Ideal.Quotient.lift_mk]; rfl)
  exact ⟨hF, algEquiv_of_finiteEtale_rank_one_local hrank⟩

/-- Split a finite étale algebra `SL` over a complete Noetherian local ring `RL` with residue
field `L` along a section `lam₀ : S₀ →ₐ[B] L`: lifts the field idempotent `e₀` to `e ∈ SL`,
produces the finite étale rank-1 quotient `Q₁ = SL ⧸ (1 - e)`, and trivializes `Q₁ ≃ₐ[RL] RL`. -/
private lemma complete_local_idempotent_quotient
    {B RL L S₀ SL : Type*} [CommRing B] [CommRing RL] [Field L] [CommRing S₀] [CommRing SL]
    [IsNoetherianRing RL] [IsLocalRing RL]
    [Algebra B RL] [Algebra RL L] [Algebra B L] [IsScalarTower B RL L]
    [Algebra B S₀] [Algebra L S₀] [IsScalarTower B L S₀]
    [Module.Finite L S₀] [Algebra.Etale L S₀]
    [Algebra B SL] [Algebra RL SL]
    [Module.Finite RL SL] [Algebra.Etale RL SL]
    [IsAdicComplete (maximalIdeal RL) RL]
    (eRes : ResidueField RL ≃+* L)
    (heRes : ∀ r : RL, eRes (IsLocalRing.residue RL r) = algebraMap RL L r)
    (hL_SL : L →+* (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)))
    (hhL_SL : ∀ r : RL, hL_SL (algebraMap RL L r) =
      Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (algebraMap RL SL r))
    (eSL_T : let : Algebra L (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) := hL_SL.toAlgebra
             (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) ≃ₐ[L] S₀)
    (heSL_T : ∀ (r : RL) (s : SL),
      eSL_T (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (r • s)) =
        algebraMap RL L r • eSL_T (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) s))
    (lam₀_L : S₀ →ₐ[L] L) :
    ∃ (e : SL) (ev : SL →ₐ[RL] L)
      (_eQ₁ : (SL ⧸ Ideal.span {1 - e}) ≃ₐ[RL] RL)
      (eQ₁_L : ((SL ⧸ Ideal.span {1 - e}) ⧸
        (maximalIdeal RL).map (algebraMap RL (SL ⧸ Ideal.span {1 - e}))) ≃+* L),
      (∀ z : SL, ev z = lam₀_L (eSL_T (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) z))) ∧
      (∀ z : SL, eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL (SL ⧸ Ideal.span {1 - e})))
          (Ideal.Quotient.mk (Ideal.span {1 - e}) z)) = ev z) ∧
      (∀ r : RL, eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL (SL ⧸ Ideal.span {1 - e})))
          (algebraMap RL (SL ⧸ Ideal.span {1 - e}) r)) = algebraMap RL L r) := by
  classical
  let J_SL : Ideal SL := (maximalIdeal RL).map (algebraMap RL SL)
  let : Algebra L (SL ⧸ J_SL) := hL_SL.toAlgebra
  have : IsScalarTower RL L (SL ⧸ J_SL) := IsScalarTower.of_algebraMap_eq fun r => (hhL_SL r).symm
  have : IsAdicComplete J_SL SL := isAdicComplete_map_of_finite
  have hlift_r : ∀ c : L, ∃ r : RL, algebraMap RL L r = c := fun c =>
    ⟨(Ideal.Quotient.mk_surjective (eRes.symm c)).choose, by
      rw [← heRes]
      have hspec := (Ideal.Quotient.mk_surjective (eRes.symm c)).choose_spec
      have : IsLocalRing.residue RL (Ideal.Quotient.mk_surjective (eRes.symm c)).choose = eRes.symm c := hspec
      rw [this, eRes.apply_symm_apply]⟩
  obtain ⟨e₀, he₀_sq, q₀, hq₀⟩ := exists_idempotent_section_field lam₀_L
  let e₀_J : SL ⧸ J_SL := eSL_T.symm e₀
  have he₀_J_sq : e₀_J * e₀_J = e₀_J := by rw [← map_mul]; exact congrArg eSL_T.symm he₀_sq
  obtain ⟨e, he_sq, he_mk⟩ := exists_idempotent_lift (R := SL) (I := J_SL) he₀_J_sq
  let Q₁ := SL ⧸ Ideal.span {1 - e}
  obtain ⟨hQ₁_fin, hQ₁_et⟩ := etale_quotient_idempotent (R := RL) (S := SL) he_sq
  let ev_to_L : SL →ₐ[RL] L :=
    ((q₀.toAlgHom.comp ((Ideal.Quotient.mkₐ L (Ideal.span {1 - e₀})).comp eSL_T.toAlgHom)).restrictScalars RL).comp
      (Ideal.Quotient.mkₐ RL J_SL)
  have hev_eSL : ∀ z : SL,
      ev_to_L z = q₀ (Ideal.Quotient.mk (Ideal.span {1 - e₀}) (eSL_T (Ideal.Quotient.mk J_SL z))) := fun _ => rfl
  have heq_e : eSL_T (Ideal.Quotient.mk J_SL e) = e₀ := by
    calc eSL_T (Ideal.Quotient.mk J_SL e) = eSL_T e₀_J := congrArg eSL_T he_mk
      _ = e₀ := eSL_T.apply_symm_apply e₀
  have hev_1e : ev_to_L (1 - e) = 0 := by
    rw [map_sub, map_one, hev_eSL, heq_e]
    have he0_eq : q₀ (Ideal.Quotient.mk (Ideal.span {1 - e₀}) e₀) = 1 := by
      have h0 : q₀ (Ideal.Quotient.mk (Ideal.span {1 - e₀}) (1 - e₀)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (1 - e₀))), map_zero]
      rw [map_sub (Ideal.Quotient.mk _), map_one (Ideal.Quotient.mk _), map_sub, map_one] at h0
      exact (sub_eq_zero.mp h0).symm
    rw [he0_eq, sub_self]
  have hev_J : ∀ r ∈ maximalIdeal RL, ev_to_L (algebraMap RL SL r) = 0 := fun r hr => by
    rw [hev_eSL, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr),
      map_zero, map_zero, map_zero]
  have hker_ge : Ideal.span {1 - e} ⊔ J_SL ≤ RingHom.ker ev_to_L.toRingHom := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; exact hev_1e
    · exact Ideal.map_le_iff_le_comap.mpr hev_J
  have hker_ev_eq : RingHom.ker ev_to_L.toRingHom = Ideal.span {1 - e} ⊔ J_SL := by
    apply le_antisymm _ hker_ge
    intro z hz
    rw [RingHom.mem_ker] at hz
    change ev_to_L z = 0 at hz
    rw [hev_eSL] at hz
    have hy_mem : eSL_T (Ideal.Quotient.mk J_SL z) ∈ Ideal.span {1 - e₀} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (q₀.injective (hz.trans (map_zero _).symm))
    rw [Ideal.mem_span_singleton] at hy_mem
    obtain ⟨t₀, ht₀⟩ := hy_mem
    obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep (Ideal.Quotient.mk (Ideal.span {1 - e₀}) t₀)
    change Ideal.Quotient.mk (Ideal.span {1 - e₀}) u₀ = Ideal.Quotient.mk (Ideal.span {1 - e₀}) t₀ at hu₀
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (I := J_SL) (eSL_T.symm u₀)
    have hq_eq : Ideal.Quotient.mk (Ideal.span {1 - e₀}) (eSL_T (Ideal.Quotient.mk J_SL z)) =
        Ideal.Quotient.mk (Ideal.span {1 - e₀}) (eSL_T (Ideal.Quotient.mk J_SL ((1 - e) * u))) := by
      rw [ht₀, map_mul, map_mul, map_mul, hu, AlgEquiv.apply_symm_apply,
        map_sub, map_sub, map_sub, map_one, map_one, heq_e, map_one, ← hu₀,
        map_mul, map_sub, map_one]
    let d : S₀ := eSL_T (Ideal.Quotient.mk J_SL z) - eSL_T (Ideal.Quotient.mk J_SL ((1 - e) * u))
    have hd_sub : d - (1 - e₀) * d = 0 := by
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq_eq)
      have h1e0_sq : (1 - e₀) * (1 - e₀) = 1 - e₀ := by
        calc (1 - e₀) * (1 - e₀) = 1 - e₀ - e₀ + e₀ * e₀ := by ring
          _ = 1 - e₀ := by rw [he₀_sq]; ring
      dsimp only [d]; rw [hw]
      calc (1 - e₀) * w - (1 - e₀) * ((1 - e₀) * w)
          = ((1 - e₀) - (1 - e₀) * (1 - e₀)) * w := by ring
        _ = 0 := by rw [h1e0_sq, sub_self, zero_mul]
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (I := J_SL) (eSL_T.symm d)
    have hd_eq : eSL_T (Ideal.Quotient.mk J_SL z) = (1 - e₀) * u₀ + d := by
      have hu' : eSL_T (Ideal.Quotient.mk J_SL ((1 - e) * u)) = (1 - e₀) * u₀ := by
        rw [map_mul, map_mul, hu, AlgEquiv.apply_symm_apply, map_sub, map_sub, map_one, map_one, heq_e]
      dsimp only [d]; rw [hu', add_sub_cancel]
    have hmem : z - (1 - e) * (u + v) ∈ J_SL := by
      rw [← Ideal.Quotient.eq]
      apply eSL_T.injective
      simp only [map_sub, map_mul, map_add, map_one, hu, hv, AlgEquiv.apply_symm_apply, heq_e, hd_eq]
      rw [mul_add, add_left_cancel_iff]
      nth_rw 1 [sub_eq_zero.mp hd_sub]
    have hdecomp : z = (1 - e) * (u + v) + (z - (1 - e) * (u + v)) := by ring
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
      (Ideal.mem_sup_right hmem)
  have he1_eq : ((maximalIdeal RL).map (algebraMap RL Q₁)) =
      J_SL.map (Ideal.Quotient.mk (Ideal.span {1 - e})) := by
    apply le_antisymm
    · refine Ideal.map_le_iff_le_comap.mpr fun r hr => ?_
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hr)
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      let K0 : Ideal SL :=
        { carrier := { y | Ideal.Quotient.mk (Ideal.span {1 - e}) y ∈ (maximalIdeal RL).map (algebraMap RL Q₁) }
          add_mem' := fun {u v} hu hv => by
            simp only [Set.mem_ofPred_eq] at hu hv ⊢
            rw [map_add]; exact Ideal.add_mem _ hu hv
          zero_mem' := by
            simp only [Set.mem_ofPred_eq]
            rw [map_zero]; exact Ideal.zero_mem _
          smul_mem' := fun c {u} hu => by
            simp only [Set.mem_ofPred_eq, smul_eq_mul] at hu ⊢
            rw [map_mul]; exact Ideal.mul_mem_left _ _ hu }
      exact (Ideal.map_le_iff_le_comap.mpr fun r hr =>
        Ideal.mem_map_of_mem _ hr) hx
  let e1 : (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))) ≃+* (SL ⧸ (Ideal.span {1 - e} ⊔ J_SL)) :=
    (Ideal.quotEquivOfEq he1_eq).trans (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {1 - e}) J_SL)
  let e2 : (SL ⧸ (Ideal.span {1 - e} ⊔ J_SL)) ≃+* L :=
    (Ideal.quotEquivOfEq hker_ev_eq.symm).trans
      (RingHom.quotientKerEquivOfSurjective (f := ev_to_L.toRingHom) (fun c => by
        obtain ⟨z₀, hz₀⟩ := q₀.surjective c
        obtain ⟨z₁, hz₁⟩ := Ideal.Quotient.mk_surjective z₀
        obtain ⟨z₂, hz₂⟩ := eSL_T.surjective z₁
        obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective z₂
        exact ⟨z, by change ev_to_L z = c; rw [hev_eSL, hz, hz₂, hz₁, hz₀]⟩))
  let eQ₁_L : (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))) ≃+* L := e1.trans e2
  have he1_eval : ∀ z : SL,
      e1 (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁))
        (Ideal.Quotient.mk (Ideal.span {1 - e}) z)) =
        Ideal.Quotient.mk (Ideal.span {1 - e} ⊔ J_SL) z := by
    let g1 : (Q₁ ⧸ ((maximalIdeal RL).map (algebraMap RL Q₁))) →+* (SL ⧸ (Ideal.span {1 - e} ⊔ J_SL)) :=
      Ideal.Quotient.lift ((maximalIdeal RL).map (algebraMap RL Q₁))
        (Ideal.Quotient.lift (Ideal.span {1 - e}) (Ideal.Quotient.mk (Ideal.span {1 - e} ⊔ J_SL))
          (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hx)))
        (fun q hq => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          change Ideal.Quotient.mk (Ideal.span {1 - e}) x ∈
            (maximalIdeal RL).map ((Ideal.Quotient.mk (Ideal.span {1 - e})).comp (algebraMap RL SL)) at hq
          rw [mem_map_mk_iff (Ideal.span {1 - e}) (maximalIdeal RL)] at hq
          obtain ⟨a, ha, hax⟩ := hq
          have hmk0 : Ideal.Quotient.mk (Ideal.span {1 - e} ⊔ J_SL) a = 0 := by
            refine Submodule.smul_induction_on ha
              (fun r hr s _ => by
                rw [Algebra.smul_def, map_mul]
                have hr0 : Ideal.Quotient.mk (Ideal.span {1 - e} ⊔ J_SL) (algebraMap RL SL r) = 0 :=
                  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr))
                rw [hr0, zero_mul])
              (fun _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
          have hdiff : a - x ∈ Ideal.span {1 - e} ⊔ J_SL := Ideal.mem_sup_left (Ideal.Quotient.eq.mp hax)
          exact (Ideal.Quotient.eq.mpr hdiff).symm.trans hmk0)
    have heq : e1.toRingHom = g1 := by
      apply Ideal.Quotient.ringHom_ext
      apply Ideal.Quotient.ringHom_ext
      ext x
      change (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {1 - e}) J_SL)
        (Ideal.quotEquivOfEq he1_eq (Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {1 - e}) x))) =
        Ideal.Quotient.mk (Ideal.span {1 - e} ⊔ J_SL) x
      rw [Ideal.quotEquivOfEq_mk]
      change Ideal.Quotient.lift (Ideal.span {1 - e}) (Ideal.Quotient.mk (Ideal.span {1 - e} ⊔ J_SL))
        (fun y hy => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hy))
        (Ideal.Quotient.mk (Ideal.span {1 - e}) x) = _
      rfl
    intro z
    exact RingHom.congr_fun heq _
  have heQ₁_L_eval : ∀ z : SL,
      eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁))
        (Ideal.Quotient.mk (Ideal.span {1 - e}) z)) = ev_to_L z := fun z => by
    change e2 (e1 (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁))
        (Ideal.Quotient.mk (Ideal.span {1 - e}) z))) = ev_to_L z
    rw [he1_eval z]
    have h2 : e2 (Ideal.Quotient.mk (Ideal.span {1 - e} ⊔ J_SL) z) = ev_to_L z := by
      simp only [e2, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
      rfl
    exact h2
  have heQ₁_L_r : ∀ r : RL,
      eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁)) (algebraMap RL Q₁ r)) =
        algebraMap RL L r := fun r => by
    rw [show algebraMap RL Q₁ r = Ideal.Quotient.mk (Ideal.span {1 - e}) (algebraMap RL SL r) from rfl,
      heQ₁_L_eval, hev_eSL]
    have hsm : Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (algebraMap RL SL r) =
        r • (1 : SL ⧸ ((maximalIdeal RL).map (algebraMap RL SL))) := by
      rw [Algebra.algebraMap_eq_smul_one,
        show (1 : SL ⧸ ((maximalIdeal RL).map (algebraMap RL SL))) =
          Ideal.Quotient.mkₐ RL ((maximalIdeal RL).map (algebraMap RL SL)) 1 from
            (congrFun (Ideal.Quotient.mkₐ_eq_mk _ _) 1).symm,
        ← map_smul (Ideal.Quotient.mkₐ RL ((maximalIdeal RL).map (algebraMap RL SL))) r 1,
        congrFun (Ideal.Quotient.mkₐ_eq_mk _ _) (r • 1), Algebra.smul_def, mul_one]
    have h1 : eSL_T (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (algebraMap RL SL r)) =
        algebraMap RL L r • eSL_T (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) 1) :=
      (congrArg eSL_T hsm).trans (heSL_T r 1)
    change q₀ (Ideal.Quotient.mk (Ideal.span {1 - e₀})
      (eSL_T (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (algebraMap RL SL r)))) = _
    have hmk_smul : Ideal.Quotient.mk (Ideal.span {1 - e₀}) (algebraMap L S₀ (algebraMap RL L r)) =
        algebraMap RL L r • Ideal.Quotient.mk (Ideal.span {1 - e₀}) 1 := by
      have hm := map_smul (Ideal.Quotient.mkₐ L (Ideal.span {1 - e₀})) (algebraMap RL L r) 1
      rw [Algebra.smul_def (R := L), mul_one, Algebra.smul_def (R := L),
        congrFun (Ideal.Quotient.mkₐ_eq_mk _ _) _, congrFun (Ideal.Quotient.mkₐ_eq_mk _ _) _,
        ← Algebra.smul_def (R := L)] at hm
      exact hm
    rw [h1, Algebra.smul_def, map_one, map_one, mul_one, hmk_smul,
      map_smul, map_one, map_one, smul_eq_mul, mul_one]
  obtain ⟨_hQ₁_field, ⟨eQ₁⟩⟩ :=
    idempotent_quotient_residue_field (Q₁ := Q₁) eRes heRes eQ₁_L heQ₁_L_r
  refine ⟨e, ev_to_L, eQ₁, eQ₁_L, ?_, heQ₁_L_eval, heQ₁_L_r⟩
  intro z
  exact (hev_eSL z).trans (hq₀ (eSL_T (Ideal.Quotient.mk J_SL z))).symm

/-- Generic complete-local-ring lifting core (abstracted over `(RL, L, S, S₀, SL)` so
typeclass synthesis stays completely generic and fast). -/
theorem tame_lift_over_complete_local
    {B RL L S SL : Type*} [CommRing B] [CommRing RL] [Field L] [CommRing S] [CommRing SL]
    [IsNoetherianRing RL] [IsLocalRing RL]
    [Algebra B RL] [Algebra RL L] [Algebra B L] [IsScalarTower B RL L]
    [Algebra B S]
    [Module.Finite L (BallBaseChange B L S)] [Algebra.Etale L (BallBaseChange B L S)]
    [Algebra B SL] [Algebra RL SL]
    [Module.Finite RL SL] [Algebra.Etale RL SL]
    [IsAdicComplete (maximalIdeal RL) RL]
    (eRes : ResidueField RL ≃+* L)
    (heRes : ∀ r : RL, eRes (IsLocalRing.residue RL r) = algebraMap RL L r)
    (hL_SL : L →+* (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)))
    (hhL_SL : ∀ r : RL, hL_SL (algebraMap RL L r) =
      Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (algebraMap RL SL r))
    (eSL_T : let : Algebra L (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) := hL_SL.toAlgebra
             (SL ⧸ (maximalIdeal RL).map (algebraMap RL SL)) ≃ₐ[L] BallBaseChange B L S)
    (heSL_T : ∀ (r : RL) (s : SL),
      eSL_T (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (r • s)) =
        algebraMap RL L r • eSL_T (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) s))
    (ιS : S →ₐ[B] SL)
    (hcomm_BSL : ∀ b : B, algebraMap B SL b = algebraMap RL SL (algebraMap B RL b))
    (hιS : ∀ x : S, eSL_T (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (ιS x)) =
      (1 : L) ⊗ₜ[B] x)
    (lam₀_L : BallBaseChange B L S →ₐ[L] L) :
    ∃ lamTilde : S →ₐ[B] RL,
      ∀ x : S, algebraMap RL L (lamTilde x) = lam₀_L ((1 : L) ⊗ₜ[B] x) := by
  classical
  obtain ⟨e, ev_to_L, eQ₁, eQ₁_L, hev_eSL, heQ₁_L_eval, heQ₁_L_r⟩ :=
    complete_local_idempotent_quotient (B := B) (S₀ := BallBaseChange B L S)
      eRes heRes hL_SL hhL_SL eSL_T heSL_T lam₀_L
  let Q₁ := SL ⧸ Ideal.span {1 - e}
  let : Algebra B Q₁ :=
    ((Ideal.Quotient.mk (Ideal.span {1 - e})).comp (algebraMap B SL)).toAlgebra
  let toQ₁ : S →ₐ[B] Q₁ :=
    { toRingHom := (Ideal.Quotient.mk (Ideal.span {1 - e})).comp ιS.toRingHom
      commutes' := fun b => by
        change Ideal.Quotient.mk (Ideal.span {1 - e}) (ιS (algebraMap B S b)) =
          Ideal.Quotient.mk (Ideal.span {1 - e}) (algebraMap B SL b)
        rw [ιS.commutes b] }
  let eQ₁_B : Q₁ →ₐ[B] RL :=
    { toRingHom := eQ₁.toRingHom
      commutes' := fun b => by
        change eQ₁ (Ideal.Quotient.mk (Ideal.span {1 - e}) (algebraMap B SL b)) =
          algebraMap B RL b
        rw [hcomm_BSL b]
        change eQ₁ (algebraMap RL Q₁ (algebraMap B RL b)) = algebraMap B RL b
        exact eQ₁.commutes (algebraMap B RL b) }
  let lamTilde : S →ₐ[B] RL := eQ₁_B.comp toQ₁
  refine ⟨lamTilde, fun x => ?_⟩
  have hcomm : ∀ q : Q₁,
      algebraMap RL L (eQ₁ q) =
        eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁)) q) := fun q => by
    have hfix : eQ₁ (algebraMap RL Q₁ (eQ₁ q)) = eQ₁ q := by
      rw [eQ₁.commutes]; rfl
    have hq_eq : q = algebraMap RL Q₁ (eQ₁ q) := eQ₁.injective hfix.symm
    conv_rhs => rw [hq_eq]
    exact (heQ₁_L_r (eQ₁ q)).symm
  calc algebraMap RL L (lamTilde x)
      = eQ₁_L (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL Q₁))
          (Ideal.Quotient.mk (Ideal.span {1 - e}) (ιS x))) := hcomm _
    _ = ev_to_L (ιS x) := heQ₁_L_eval (ιS x)
    _ = lam₀_L (eSL_T (Ideal.Quotient.mk ((maximalIdeal RL).map (algebraMap RL SL)) (ιS x))) :=
        hev_eSL (ιS x)
    _ = lam₀_L ((1 : L) ⊗ₜ[B] x) := by rw [hιS x]

end DML.TameLift
