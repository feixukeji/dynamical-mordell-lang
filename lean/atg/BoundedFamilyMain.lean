import BoundedFamily
import OAI.NumberTheory.Transcendence.Geo.QC.PSpaceProof
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import BirationalImageDegree
import CurveProjection
import IntersectionProjectionFormula
import NumericCurvePull
import PencilProjection
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Numerical.MorseEstimate
import OAI.NumberTheory.Transcendence.Geo.Scheme.RankComp
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Bounded-degree curve families have zero upper Banach density (`lem:boundedfamily`, §13)

Proves `lem:boundedfamily` from `main.tex` §13 on a smooth projective integral surface `X`
over an algebraically closed field `k` of characteristic zero (and over finitely generated
fields `K` of characteristic zero by base change), with a polarized endomorphism
`f : X ⟶ X` (`f^* H ≅ H^δ`, `δ > 1`).
-/

noncomputable section

namespace DML.BoundedFamilyMain

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open TopologicalSpace Order
open scoped Classical nonZeroDivisors
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.BoundedFamily
open DML.ProjectivePlane

/-! ### Section 1: Elementary `DML.Sparse` shifts, uncountable extension, and curve degrees -/

theorem sparse_add_right {A : ℕ → Prop} (hA : DML.Sparse A) (s : ℕ) :
    DML.Sparse (fun i => A (i + s)) := by
  intro k
  obtain ⟨N, hN⟩ := hA k
  refine ⟨N, fun n hn a => ?_⟩
  have hinj : DML.count (fun i => A (i + s)) a n ≤ DML.count A (a + s) n := by
    unfold DML.count
    refine Finset.card_le_card_of_injOn (fun i => i + s) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      exact ⟨⟨by omega, by omega⟩, hi.2⟩
    · intro i₁ _ i₂ _ heq
      exact Nat.add_right_cancel heq
  exact (Nat.mul_le_mul_left k hinj).trans (hN n hn (a + s))

theorem sparse_add_left {A : ℕ → Prop} (hA : DML.Sparse A) (s : ℕ) :
    DML.Sparse (fun i => A (s + i)) := by
  intro k
  obtain ⟨N, hN⟩ := hA k
  refine ⟨N, fun n hn a => ?_⟩
  have hinj : DML.count (fun i => A (s + i)) a n ≤ DML.count A (s + a) n := by
    unfold DML.count
    refine Finset.card_le_card_of_injOn (fun i => s + i) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      exact ⟨⟨by omega, by omega⟩, hi.2⟩
    · intro i₁ _ i₂ _ heq
      exact Nat.add_left_cancel heq
  exact (Nat.mul_le_mul_left k hinj).trans (hN n hn (s + a))

theorem sparse_inter {A B : ℕ → Prop} (hA : DML.Sparse A) :
    DML.Sparse (fun i => A i ∧ B i) :=
  sparse_mono (fun _ h => h.1) hA

/-- Every algebraically closed characteristic-zero field `k` embeds into an uncountable
algebraically closed field `Ω : Type` of characteristic zero. -/
theorem exists_uncountable_algClosed_ext (k : Type) [Field k] [CharZero k] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharZero Ω) (_ : Algebra k Ω),
      Uncountable Ω := by
  let R := MvPolynomial ℝ k
  have hR_unc : Uncountable R := by
    by_contra h
    have hcnt : Countable R := not_uncountable_iff.mp h
    have hinj : Function.Injective (fun a : ℝ => (MvPolynomial.X a : R)) := fun a b h => by
      have h1 := congrArg (MvPolynomial.coeff (Finsupp.single a 1)) h
      have h2 : MvPolynomial.coeff (Finsupp.single a 1) (MvPolynomial.X a : R) = 1 := by simp
      have h3 : MvPolynomial.coeff (Finsupp.single a 1) (MvPolynomial.X b : R) =
          if b = a then 1 else 0 := by
        split_ifs with hba
        · subst hba; simp
        · simp only [MvPolynomial.coeff_X]
          have hne_s : (Finsupp.single b (1 : ℕ) : ℝ →₀ ℕ) ≠ Finsupp.single a 1 := fun heq =>
            hba (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) heq)
          simp [hne_s]
      rw [h2, h3] at h1
      by_contra hne
      simp [Ne.symm hne] at h1
    have hreal : Countable ℝ := hinj.countable
    exact (inferInstance : Uncountable ℝ).not_countable hreal
  have : Uncountable R := hR_unc
  let F := FractionRing R
  have hF_unc : Uncountable F := by
    by_contra h
    have hcnt : Countable F := not_uncountable_iff.mp h
    have hfrac : Countable R := (IsFractionRing.injective R F).countable
    exact hR_unc.not_countable hfrac
  have : Uncountable F := hF_unc
  let Ω := AlgebraicClosure F
  have hΩ_unc : Uncountable Ω := by
    by_contra h
    have hcnt : Countable Ω := not_uncountable_iff.mp h
    have hF' : Countable F := (RingHom.injective (algebraMap F Ω)).countable
    exact hF_unc.not_countable hF'
  have : Uncountable Ω := hΩ_unc
  let algR : k →+* R := MvPolynomial.C
  let algF : k →+* F := (algebraMap R F).comp algR
  let algΩ : k →+* Ω := (algebraMap F Ω).comp algF
  let : Algebra k Ω := algΩ.toAlgebra
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, hΩ_unc⟩

section DegreeBirat

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Every algebraically closed field is infinite. -/
theorem infinite_of_isAlgClosed (k : Type) [Field k] [IsAlgClosed k] : Infinite k := by
  by_contra hfin
  have : Finite k := not_infinite_iff_finite.mp hfin
  let : Fintype k := Fintype.ofFinite k
  let P : Polynomial k := (∏ x : k, (Polynomial.X - Polynomial.C x)) + 1
  have hdeg : (∏ x : k, (Polynomial.X - Polynomial.C x)).natDegree = Fintype.card k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x]; simp
  have hP_deg : 0 < P.natDegree := by
    have h1 : P.natDegree = (∏ x : k, (Polynomial.X - Polynomial.C x)).natDegree :=
      Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_one, hdeg]; exact Fintype.card_pos)
    rw [h1, hdeg]; exact Fintype.card_pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
    rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega)]
    exact ne_of_gt (WithBot.coe_pos.mpr hP_deg))
  have h0 : (∏ x : k, (r - x)) = 0 := Finset.prod_eq_zero (Finset.mem_univ r) (sub_self r)
  have h1 : Polynomial.eval r P = 1 := by simp [P, Polynomial.eval_prod, h0]
  exact one_ne_zero (h1.symm.trans hr)

/-- A vector space over an infinite field is not covered by finitely many proper subspaces. -/
theorem exists_notMem_iUnion_submodules {k V ι : Type*} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [Fintype ι] (S : ι → Submodule k V)
    (hS : ∀ i, S i ≠ ⊤) : ∃ v : V, ∀ i, v ∉ S i := by
  suffices ∀ (s : Finset ι), ∃ v : V, ∀ i ∈ s, v ∉ S i by
    obtain ⟨v, hv⟩ := this Finset.univ
    exact ⟨v, fun i => hv i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih
    by_cases hva : v ∉ S a
    · refine ⟨v, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hva
      · exact hv i his
    · push Not at hva
      obtain ⟨u, hu⟩ : ∃ u : V, u ∉ S a := by
        by_contra h
        push Not at h
        exact hS a (eq_top_iff.mpr fun x _ => h x)
      have huniq : ∀ i ∈ insert a s, ∀ c₁ c₂ : k,
          v + c₁ • u ∈ S i → v + c₂ • u ∈ S i → c₁ = c₂ := by
        intro i hi c₁ c₂ h1 h2
        by_contra hne
        have hc : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
        have hdiff : (c₁ - c₂) • u ∈ S i := by
          have := (S i).sub_mem h1 h2
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have huS : u ∈ S i := by
          have := (S i).smul_mem (c₁ - c₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        have hvS : v ∈ S i := by
          have := (S i).sub_mem h1 ((S i).smul_mem c₁ huS)
          rwa [add_sub_cancel_right] at this
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hu huS
        · exact hv i his hvS
      let badSet : Set k := ⋃ i ∈ insert a s, {c : k | v + c • u ∈ S i}
      have hbad_fin : badSet.Finite := (insert a s).finite_toSet.biUnion fun i hi => by
        let T : Set k := {c : k | v + c • u ∈ S i}
        have : Subsingleton T := ⟨fun ⟨c₁, h1⟩ ⟨c₂, h2⟩ => Subtype.ext (huniq i hi c₁ c₂ h1 h2)⟩
        exact T.toFinite
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset hbad_fin.toFinset
      refine ⟨v + c • u, fun i hi hmem => ?_⟩
      exact hc (hbad_fin.mem_toFinset.mpr (Set.mem_biUnion hi hmem))

/-- Every globally generated line bundle on a compact integral scheme over an algebraically closed
field admits two global sections generating it everywhere (hence a morphism to `ℙ¹`). -/
theorem exists_generating_pair {Z : Scheme.{0}} (π_Z : Z ⟶ Sp k) [IsProjective π_Z]
    [AlgebraicGeometry.IsIntegral Z] (dimZ : topologicalKrullDim Z = 1)
    (A : Z.Line) (hA : A.GloballyGenerated) :
    ∃ s : Fin 2 → Z.Raw, A.Generates s := by
  have := IsProjective.isProper π_Z
  have : Infinite k := infinite_of_isAlgClosed k
  obtain ⟨s₀, hs₀_reg, z₀, hz₀_unit⟩ := hA.eff
  have hs₀_ne : s₀ ≠ 0 := fun e => hz₀_unit.ne_zero (congrFun e z₀)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace π_Z
  have := LocallyOfFiniteType.isLocallyNoetherian π_Z
  let D : Set Z := (Z.unitOpen s₀ : Set Z)ᶜ
  have hD_closed : IsClosed D := (Z.unitOpen s₀).isOpen.isClosed_compl
  have hgen_notD : genericPoint Z ∉ D := by
    have hgu : IsUnit (s₀ (genericPoint Z)) := gen_unit_of_ne hs₀_reg hs₀_ne
    exact not_not.mpr (hs₀_reg.mem_unitOpen.mpr hgu)
  have hlt_gen : ∀ y ∈ D, y < genericPoint Z := fun y hy => by
    refine lt_of_le_of_ne (genericPoint_specializes y) ?_
    intro heq
    exact hgen_notD ((show Inseparable (genericPoint Z) y from heq).eq ▸ hy)
  have hD_fin : D.Finite := by
    obtain ⟨W, jW, _, hcut⟩ := exists_cut_of_ne hs₀_reg hs₀_ne
    have hW_fin : Finite W := (hcut.discrete π_Z dimZ.le).2
    have hrange : D = (jW.ker.support : Set Z) := by
      ext x
      rw [Set.mem_compl_iff, SetLike.mem_coe, SetLike.mem_coe, hs₀_reg.mem_unitOpen, hcut.toCuts.isUnit_iff, not_not]
    rw [hrange, Scheme.Hom.support_ker jW, jW.isClosedEmbedding.isClosed_range.closure_eq]
    exact Set.finite_range jW
  have : Finite D := hD_fin
  let : Fintype D := Fintype.ofFinite D
  choose t_raw ht_reg ht_unit using hA
  let resAlg (x : Z) : Algebra k (IsLocalRing.ResidueField (Z.Os x)) :=
    RingHom.toAlgebra ((IsLocalRing.residue (Z.Os x)).comp
      { toFun := fun c => π_Z.spCoord c x
        map_one' := by simp
        map_mul' := fun a b => by simp
        map_zero' := by simp
        map_add' := fun a b => by simp })
  let toOs (m : A.toMod.Sections) : Z.Raw := fun x => m.app x ()
  let evAt (z : D) : S π_Z A.toMod →ₗ[k] IsLocalRing.ResidueField (Z.Os z.1) :=
    letI : Algebra k (IsLocalRing.ResidueField (Z.Os z.1)) := resAlg z.1
    { toFun := fun s => IsLocalRing.residue (Z.Os z.1) (toOs s z.1)
      map_add' := fun s₁ s₂ => by
        change IsLocalRing.residue (Z.Os z.1) (toOs s₁ z.1 + toOs s₂ z.1) = _
        exact map_add (IsLocalRing.residue (Z.Os z.1)) _ _
      map_smul' := fun c s => by
        let m : A.toMod.Sections := s
        have h0 : (π_Z.spSections c • m).app z.1 () =
            ((π_Z.spSections c).app z.1 ()) • m.app z.1 () := rfl
        have h1 : toOs (π_Z.spSections c • m) z.1 =
            π_Z.spCoord c z.1 * toOs m z.1 := by
          rw [show toOs (π_Z.spSections c • m) z.1 = (π_Z.spSections c • m).app z.1 () from rfl,
            h0, π_Z.spSections_apply c z.1 ()]
          rfl
        change IsLocalRing.residue (Z.Os z.1) (toOs (π_Z.spSections c • m) z.1) =
          (resAlg z.1).smul c (IsLocalRing.residue (Z.Os z.1) (toOs m z.1))
        rw [h1, map_mul]
        rfl }
  let K_sub : D → Submodule k (S π_Z A.toMod) := fun z => LinearMap.ker (evAt z)
  have hK_ne : ∀ z : D, K_sub z ≠ ⊤ := fun z htop => by
    let t_mod : S π_Z A.toMod := A.sectionOfReg (t_raw z.1) (ht_reg z.1)
    have hmem : evAt z t_mod = 0 := by
      have : t_mod ∈ (⊤ : Submodule k (S π_Z A.toMod)) := Submodule.mem_top
      rw [← htop] at this
      exact LinearMap.mem_ker.mp this
    have hres0 : IsLocalRing.residue (Z.Os z.1) (toOs t_mod z.1) = 0 := hmem
    have hu : IsUnit (toOs t_mod z.1) := ht_unit z.1
    have hres_u : IsUnit (IsLocalRing.residue (Z.Os z.1) (toOs t_mod z.1)) :=
      hu.map (IsLocalRing.residue (Z.Os z.1))
    rw [hres0] at hres_u
    exact not_isUnit_zero hres_u
  obtain ⟨s₁_sec, hs₁_mod⟩ := exists_notMem_iUnion_submodules K_sub hK_ne
  have hs₁_unit : ∀ z : D, IsUnit (toOs s₁_sec z.1) := fun z => by
    have hne : evAt z s₁_sec ≠ 0 := fun h0 => hs₁_mod z (LinearMap.mem_ker.mpr h0)
    by_contra hnot
    have hmem : toOs s₁_sec z.1 ∈ IsLocalRing.maximalIdeal (Z.Os z.1) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnot
    exact hne ((IsLocalRing.residue_eq_zero_iff _).mpr hmem)
  refine ⟨![s₀, toOs s₁_sec], ⟨?_, ?_⟩⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact hs₀_reg
    | ⟨1, _⟩ => exact A.reg_sections s₁_sec
  · intro x
    by_cases hx : x ∈ D
    · exact ⟨1, hs₁_unit ⟨x, hx⟩⟩
    · have hxU : x ∈ Z.unitOpen s₀ := by
        simpa [D, Set.mem_compl_iff] using hx
      exact ⟨0, hs₀_reg.mem_unitOpen.mp hxU⟩

private theorem exists_height_ge {X : Scheme.{0}} {d : ℕ} (h : d ≤ topologicalKrullDim X) :
    ∃ x : X, d ≤ Order.height x := by
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height] at h
  obtain _ | d := d
  · obtain ⟨x, -⟩ := lt_iSup_iff.mp (lt_of_lt_of_le (WithBot.bot_lt_coe _) h)
    exact ⟨x, by simp⟩
  · obtain ⟨x, hx⟩ := lt_iSup_iff.mp (lt_of_lt_of_le
      (show (d : WithBot ℕ∞) < (d.succ : ℕ) by exact_mod_cast d.lt_succ_self) h)
    exact ⟨x, by rw [Nat.cast_succ, ENat.add_one_le_iff (by simp)]; exact WithBot.coe_lt_coe.mp hx⟩

private theorem surjective_of_dim_finite {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    [IrreducibleSpace Y] {d : ℕ} (hx : d ≤ topologicalKrullDim X) (hy : topologicalKrullDim Y ≤ d) :
    AlgebraicGeometry.Surjective f := by
  have hsm : StrictMono (⇑f) := f.strictMono_of_locallyQuasiFinite
  obtain ⟨x, hx⟩ := exists_height_ge hx
  let y := genericPoint (↥Y)
  have le : f x ≤ y := genericPoint_specializes _
  have ge : y ≤ f x := by
    by_contra hn
    have hlt : f x < y := lt_of_le_not_ge le hn
    have hmono : Order.height x ≤ Order.height (f x) :=
      height_le_height_apply_of_strictMono (⇑f) hsm x
    have hchain_y : Order.height (f x) + 1 ≤ Order.height y :=
      height_add_one_le hlt
    have hy' : Order.height y ≤ (d : ℕ∞) :=
      WithBot.coe_le_coe.mp ((height_le_krullDim y).trans (by rw [← Scheme.topologicalKrullDim_eq Y]; exact hy))
    have hbad : (d : ℕ∞) + 1 ≤ (d : ℕ∞) :=
      (add_le_add (hx.trans hmono) le_rfl).trans (hchain_y.trans hy')
    exact absurd hbad (by simp [ENat.add_one_le_iff])
  exact ⟨fun z => ((show f x ⤳ y from ge).trans (genericPoint_specializes z)).mem_closed
    f.isClosedMap.isClosed_range (Set.mem_range_self _)⟩

/-- For a finite birational morphism `f : Y ⟶ Z` of integral projective curves over an
algebraically closed field, `degree (f.lineMap L) = degree L`. -/
theorem degree_birat
    {Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
    (π_Z : Z ⟶ Sp k) [IsProjective π_Z] (dimZ : topologicalKrullDim Z = 1)
    (f : Y ⟶ Z) [IsFinite f] (hf : Birat f) [IsProjective (f ≫ π_Z)] (L : Z.Line) :
    degree (f.lineMap L) = degree L := by
  have := IsProjective.isProper π_Z
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace π_Z
  have : IsDominant f := hf.isDominant
  have hdimY : topologicalKrullDim Y = 1 := by
    have hle : topologicalKrullDim Y ≤ 1 := by
      have : LocallyQuasiFinite f := inferInstance
      have hmono : krullDim Y ≤ krullDim Z :=
        Order.krullDim_le_of_strictMono f f.strictMono_of_locallyQuasiFinite
      change krullDim Y ≤ krullDim Z at *
      rw [← Scheme.topologicalKrullDim_eq Y, ← Scheme.topologicalKrullDim_eq Z] at hmono
      exact hmono.trans dimZ.le
    have hsurj : AlgebraicGeometry.Surjective f :=
      surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
    have hne0 : topologicalKrullDim Y ≠ 0 := by
      intro h0
      obtain ⟨_, _⟩ := discrete_of_dim (f ≫ π_Z) h0.le
      have hsub : Subsingleton Y := ⟨fun a b => by
        let y : Y := a
        have hcl : IsClopen ({y} : Set Y) := ⟨isClosed_discrete _, isOpen_discrete _⟩
        have huniv : ({y} : Set Y) = Set.univ :=
          (isClopen_iff.mp hcl).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨y, Set.mem_singleton y⟩)
        have hb_eq : b ∈ ({y} : Set Y) := huniv.symm ▸ Set.mem_univ b
        exact (Set.mem_singleton_iff.mp hb_eq).symm⟩
      have hZ_sub : Subsingleton Z := ⟨fun a b => by
        obtain ⟨ya, rfl⟩ := hsurj.surj a
        obtain ⟨yb, rfl⟩ := hsurj.surj b
        exact congrArg f (hsub.elim ya yb)⟩
      have : Nontrivial Z := nontrivial_of_dim (by rw [dimZ]; decide)
      obtain ⟨a, b, hab⟩ := exists_pair_ne Z
      exact hab (hZ_sub.elim a b)
    have hne_bot : topologicalKrullDim Y ≠ ⊥ := by
      intro hbot
      have hempty : IsEmpty Y := Order.krullDim_eq_bot_iff.mp (Scheme.topologicalKrullDim_eq Y ▸ hbot)
      exact hempty.false (Classical.arbitrary Y)
    cases h : topologicalKrullDim Y with
    | bot => exact (hne_bot h).elim
    | coe a =>
      cases a with
      | top =>
        have : (⊤ : ℕ∞) ≤ (1 : ℕ∞) := WithBot.coe_le_coe.mp (h ▸ hle)
        exact (by decide : ¬ (⊤ : ℕ∞) ≤ 1) this |>.elim
      | coe n =>
        have hn1 : n ≤ 1 := by
          have : (n : ℕ∞) ≤ (1 : ℕ∞) := by
            have h' : ((n : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := by
              rw [← h]; exact hle
            exact WithBot.coe_le_coe.mp h'
          exact (Nat.cast_le (α := ℕ∞)).mp this
        have hn0 : n ≠ 0 := by
          intro h0'; rw [h0', Nat.cast_zero] at h; exact hne0 h
        have hn_eq : n = 1 := by omega
        rw [hn_eq, Nat.cast_one]; rfl
  obtain ⟨A, hA⟩ := IsProjective.exists_isVeryAmple π_Z
  obtain ⟨s, hs⟩ := exists_generating_pair π_Z dimZ A hA.globallyGenerated
  let φ : Z ⟶ source k := prod.lift π_Z hs.hom
  have hφ_pull : (φ.lineMap (lineBundle k)).Isomorphic A := by
    have hcomp : φ.lineMap (lineBundle k) = hs.hom.lineMap (PSpace.O1 (Fin 2)) := by
      have hc := congrArg (fun F => F (PSpace.O1 (Fin 2)))
        (Scheme.Hom.comp_lineMap (prod.lift π_Z hs.hom) (prod.snd : source k ⟶ PSpace (Fin 2)))
      dsimp [φ, lineBundle]
      change ((Scheme.Hom.lineMap (prod.lift π_Z hs.hom)).comp (Scheme.Hom.lineMap prod.snd))
        (PSpace.O1 (Fin 2)) = _
      rw [← hc, prod.lift_snd]
    rw [hcomp]
    exact hs.hom_lineMap
  have hφ_fin : IsFinite φ := by dsimp only [φ]; exact LineBundle.Generates.isFinite (f := π_Z) hs hA.isAmple
  have hsurj : AlgebraicGeometry.Surjective φ :=
    surjective_of_dim_finite φ dimZ.ge (Line.source_dim k).le
  have hφ_dom : IsDominant φ := ⟨hsurj.surj.denseRange⟩
  have : IsDominant φ := hφ_dom
  have : AlgebraicGeometry.IsIntegral (source k) := Line.integral_source k
  have hφ_flat : Flat φ := flat_curve_target (Line.source_smooth k) φ
  have hφf_dom : IsDominant (f ≫ φ) :=
    ⟨by change DenseRange (φ ∘ f); exact hφ_dom.denseRange.comp hf.isDominant.denseRange φ.continuous⟩
  have : IsDominant (f ≫ φ) := hφf_dom
  have hφf_flat : Flat (f ≫ φ) := flat_curve_target (Line.source_smooth k) (f ≫ φ)
  have hφf_fin : IsFinite (f ≫ φ) := inferInstance
  have hdim_src : topologicalKrullDim (source k) = 1 := Line.source_dim k
  have hdeg_Z : degree A = (coverDegree φ : ℤ) * degree (lineBundle k) := by
    rw [← degree_congr π_Z dimZ hφ_pull]
    exact flat_projection (lineBase k) hdim_src π_Z dimZ φ (prod.lift_fst _ _) (lineBundle k)
  have hdeg_Y : degree (f.lineMap A) = (coverDegree (f ≫ φ) : ℤ) * degree (lineBundle k) := by
    rw [← degree_congr (f ≫ π_Z) hdimY (hφ_pull.pull f)]
    have hcomp : f.lineMap (φ.lineMap (lineBundle k)) = (f ≫ φ).lineMap (lineBundle k) :=
      (congrArg (fun F => F (lineBundle k)) (Scheme.Hom.comp_lineMap f φ)).symm
    rw [hcomp]
    exact flat_projection (lineBase k) hdim_src (f ≫ π_Z) hdimY (f ≫ φ) (by
      rw [Category.assoc, prod.lift_fst]) (lineBundle k)
  have hcov : coverDegree (f ≫ φ) = coverDegree φ := birational_image_degree f hf φ
  have hdegA : degree (f.lineMap A) = degree A := by
    rw [hdeg_Y, hdeg_Z, hcov]
  obtain ⟨_, hprop⟩ := DML.Numeric.curve_pull_proportional (K := k) π_Z dimZ (f ≫ π_Z) hdimY f A hA.isAmple
  have hmul := hprop L
  rw [hdegA] at hmul
  have hA_pos : 0 < degree A := degree_pos π_Z dimZ hA
  exact mul_left_cancel₀ hA_pos.ne' (by linarith)

/-- For any `CurveModel π x`, the degree of `c.map.lineMap H` equals `weight H x`. -/
theorem curveModel_weight_eq_degree {X : Scheme.{0}} {π : X ⟶ Sp k} [IsProjective π]
    {x : X} (c : CurveModel π x) (hx : Order.height x = 1) (H : X.Line) :
    degree (c.map.lineMap H) = weight H x := by
  have := IsProjective.isProper π
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  have : IsProjective (c.j ≫ incl x ≫ π) := by rw [← Category.assoc]; exact c.projective
  have h := degree_birat (incl x ≫ π) (locus_dim x hx) c.j c.birat ((incl x).lineMap H)
  rw [CurveModel.map, Scheme.Hom.comp_lineMap]
  exact h

/-- For a polarized finite dominant endomorphism `F : X ⟶ X` with `F^* H ≅ H^w` on a smooth
projective surface `X`, `w * weight H z₁ = coverDegree u * weight H z₂`. -/
theorem curve_lift_deg_relation
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp k) [IsProjective π] [Smooth π] (_dim : topologicalKrullDim X = 2)
    (F : X ⟶ X) [IsFinite F] [IsDominant F] (_hF : F ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {w : ℕ} (_hw_pos : 0 < w)
    (hH_pol : (F.lineMap H).Isomorphic (H ^ (w : ℤ)))
    {z₁ z₂ : X} (hz₁ : Order.height z₁ = 1) (hz₂ : Order.height z₂ = 1)
    (c₁ : CurveModel π z₁) (c₂ : CurveModel π z₂)
    (u : c₁.C ⟶ c₂.C) [IsFinite u] [IsDominant u] (hcomm : u ≫ c₂.map = c₁.map ≫ F) :
    (w : ℤ) * weight H z₁ = (coverDegree u : ℤ) * weight H z₂ := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (c₁.map ≫ π)
  have := LocallyOfFiniteType.isLocallyNoetherian (c₂.map ≫ π)
  have := c₁.smooth.smooth
  have := c₂.smooth.smooth
  have hdim₁ : topologicalKrullDim c₁.C = 1 := dim_curve c₁.smooth
  have hdim₂ : topologicalKrullDim c₂.C = 1 := dim_curve c₂.smooth
  have hnum_pow : numClass (H ^ (w : ℤ)) = ((w : ℤ) : ℝ) • numClass H := by
    rw [numClass_zpow (k := k) (π := π), Int.cast_natCast]; exact_mod_cast (natCast_zsmul (numClass H) w).symm
  have hpull_pow : degree (c₁.map.lineMap (H ^ (w : ℤ))) = (w : ℤ) * degree (c₁.map.lineMap H) :=
    DML.Numeric.degree_pull_num_scaled (K := k) π (c₁.map ≫ π) hdim₁ c₁.map rfl hH hnum_pow
  have hu_flat : Flat u := u.flat_of_smooth_lqf (c₁.map ≫ π) (c₂.map ≫ π)
    (fun _ => by rw [c₁.smooth.rdim, c₂.smooth.rdim])
  have hcov_u : degree (u.lineMap (c₂.map.lineMap H)) =
      (coverDegree u : ℤ) * degree (c₂.map.lineMap H) :=
    flat_projection (c₂.map ≫ π) hdim₂ (c₁.map ≫ π) hdim₁ u
      (by rw [← Category.assoc, hcomm, Category.assoc, Category.assoc, Category.assoc, _hF]) (c₂.map.lineMap H)
  have hdeg_eq : degree (u.lineMap (c₂.map.lineMap H)) = degree (c₁.map.lineMap (H ^ (w : ℤ))) := by
    have hcomp1 : u.lineMap (c₂.map.lineMap H) = (u ≫ c₂.map).lineMap H :=
      (congrArg (fun G => G H) (Scheme.Hom.comp_lineMap u c₂.map)).symm
    have hcomp2 : c₁.map.lineMap (F.lineMap H) = (c₁.map ≫ F).lineMap H :=
      (congrArg (fun G => G H) (Scheme.Hom.comp_lineMap c₁.map F)).symm
    rw [hcomp1, hcomm, ← hcomp2, degree_congr (c₁.map ≫ π) hdim₁ (hH_pol.pull c₁.map)]
  rw [hpull_pow, hcov_u, curveModel_weight_eq_degree c₁ hz₁ H,
    curveModel_weight_eq_degree c₂ hz₂ H] at hdeg_eq
  exact hdeg_eq.symm

end DegreeBirat


section PlaneGeometry

variable (k : Type) [Field k]

private abbrev P2p := Sp k ⨯ PSpace (Fin 3)
private abbrev π2p : P2p k ⟶ Sp k := prod.fst
private abbrev O2p : (P2p k).Line := PSpace.relO1 (Sp k) (Fin 3)

private theorem plane2IsIntegral_p : AlgebraicGeometry.IsIntegral (P2p k) :=
  (π2p k).isIntegral_of_smooth

attribute [local instance] plane2IsIntegral_p

private local instance (R : Type) [CommRing R] (x : Sp R) : x.asIdeal.IsPrime := x.isPrime
private local instance (R : Type) [CommRing R] (x : Sp R) : Algebra R ((Sp R).Os x) :=
  ((Sp R).ptOs x).toRingHom.toAlgebra
private local instance (R : Type) [CommRing R] (x : Sp R) : IsLocalization.AtPrime ((Sp R).Os x) x.asIdeal :=
  Sp.isLocalization_ptOs x


private lemma plane2p_dim : topologicalKrullDim (P2p k) = 2 := by
  simpa using PSpace.dim k (Fin 3)


private def osEquivOfEq {X : Scheme.{0}} {a b : X} (h : a = b) : X.Os a ≃+* X.Os b :=
  h ▸ RingEquiv.refl _

private lemma isUnit_of_mul_unit_isUnit {R : Type} [CommRing R] {a b : R} (h : IsUnit (a * b)) : IsUnit a := by
  rw [isUnit_iff_exists_inv] at h ⊢
  obtain ⟨c, hc⟩ := h
  exact ⟨b * c, by rw [← mul_assoc, hc]⟩

private lemma mvX_prime_plane (i : Fin 3) : Prime (MvPolynomial.X (R := k) i) := by
  let e : Fin 3 ≃ Option {l : Fin 3 // l ≠ i} :=
    { toFun := fun j => if h : j = i then none else some ⟨j, h⟩
      invFun := fun o => match o with | none => i | some l => l.val
      left_inv := fun j => by by_cases h : j = i <;> simp [h]
      right_inv := fun o => by cases o with | none => simp | some l => simp [l.2] }
  let φ : MvPolynomial (Fin 3) k ≃+* Polynomial (MvPolynomial {l : Fin 3 // l ≠ i} k) :=
    (MvPolynomial.renameEquiv k e).trans (MvPolynomial.optionEquivLeft k {l : Fin 3 // l ≠ i})
  have hφX : φ (MvPolynomial.X (R := k) i) = Polynomial.X := by
    simp [φ, e, MvPolynomial.optionEquivLeft_X_none]
  have hX_prime : Prime (Polynomial.X : Polynomial (MvPolynomial {l : Fin 3 // l ≠ i} k)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X
  rw [← hφX] at hX_prime
  rcases hX_prime with ⟨hX_ne, hX_nu, hX_dvd⟩
  refine ⟨fun h0 => hX_ne (by rw [h0, map_zero]), fun hu => hX_nu (hu.map φ.toMonoidHom), fun a b hab => ?_⟩
  obtain ⟨q, hq⟩ := hab
  rcases hX_dvd (φ a) (φ b) ⟨φ q, by rw [← map_mul, hq, map_mul]⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨φ.symm r, by apply φ.injective; rw [map_mul, RingEquiv.apply_symm_apply, hr]⟩
  · exact Or.inr ⟨φ.symm r, by apply φ.injective; rw [map_mul, RingEquiv.apply_symm_apply, hr]⟩

private lemma isUnit_of_totalDegree_eq_zero_plane {σ : Type} [Fintype σ]
    {p : MvPolynomial σ k} (hp0 : p ≠ 0) (hd : p.totalDegree = 0) : IsUnit p := by
  have hfC : p = MvPolynomial.C (MvPolynomial.coeff 0 p) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  rw [hfC]
  have hc : MvPolynomial.coeff 0 p ≠ 0 := fun h => hp0 (by rw [hfC, h, map_zero])
  exact (IsUnit.mk0 _ hc).map MvPolynomial.C

private lemma primeCompl_le_nonZeroDivisors_plane {R : Type} [CommRing R] [IsDomain R]
    (P : Ideal R) [P.IsPrime] : P.primeCompl ≤ R⁰ := by
  intro x hx
  rw [mem_nonZeroDivisors_iff_ne_zero]
  rintro rfl
  exact hx P.zero_mem

private lemma isomorphic_of_same_span_plane {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    {L₁ L₂ : Y.Line} {e₁ e₂ : Y.Raw}
    (h₁ : L₁.Reg e₁) (h₂ : L₂.Reg e₂)
    (hne : ∀ x, e₁ x ∈ (Y.Os x)⁰)
    (hspan : ∀ x, Ideal.span {e₁ x} = Ideal.span {e₂ x}) :
    L₁.Isomorphic L₂ := by
  have heq_same : ∀ {M₁ M₂ : Y.Line} {e : Y.Raw},
      M₁.Reg e → M₂.Reg e → (∀ x, e x ∈ (Y.Os x)⁰) → M₁ = M₂ := by
    intro M₁ M₂ e hM₁ hM₂ he
    apply LineBundle.ext_frame
    intro x
    obtain ⟨u, hu⟩ := M₁.exists_frame x
    obtain ⟨v, hv⟩ := M₂.exists_frame x
    refine ⟨u, hu, ?_⟩
    let w : Y.𝒪.Rawˣ := u⁻¹ * v
    let u0 : Y.Raw := fun z => u.val z
    let u1 : Y.Raw := fun z => (u⁻¹).val z
    let v0 : Y.Raw := fun z => v.val z
    let v1 : Y.Raw := fun z => (v⁻¹).val z
    let w0 : Y.Raw := fun z => w.val z
    let wi : Y.Raw := fun z => (w⁻¹).val z
    have h1 : (1 : Y.Line).RegAt x (u1 * e) := Y.regAt_𝒪.mpr (hu.frame_iff'.mp (hM₁ x))
    have h2 : (1 : Y.Line).RegAt x (v1 * e) := Y.regAt_𝒪.mpr (hv.frame_iff'.mp (hM₂ x))
    have hmul : (v1 * e) * w0 = u1 * e := by
      funext y
      have hv1 : v0 y * v1 y = 1 := congrFun v.mul_inv y
      change (v1 y * e y) * (u1 y * v0 y) = u1 y * e y
      rw [mul_left_comm, mul_comm (v1 y), mul_assoc, mul_comm (v1 y), hv1, mul_one]
    have hw : (1 : Y.Line).RegAt x w0 :=
      LineBundle.RegAt.div (L := (1 : Y.Line)) (M := (1 : Y.Line)) h2
        (Eventually.of_forall fun y =>
          mul_mem (LineBundle.isUnit_apply (v⁻¹) y).mem_nonZeroDivisors (he y))
        (by rw [one_mul]; exact hmul.symm ▸ h1)
    have hwi : Y.RegAt x wi := by
      have hw' : Y.RegAt x w0 := Y.regAt_𝒪.mp hw
      have hwu : IsUnit (w0 x) := w.isUnit.map (Pi.evalRingHom (fun z => Y.Os z) x)
      obtain ⟨t, ht, hteq⟩ := hw'.exists_inv hwu
      refine ht.congr ?_
      filter_upwards [hteq] with y hy
      have hinv_y : wi y * w0 y = 1 := congrFun w.inv_mul y
      change t y = wi y
      calc t y = 1 * t y := (one_mul (t y)).symm
        _ = (wi y * w0 y) * t y := by rw [hinv_y]
        _ = wi y * (w0 y * t y) := mul_assoc _ _ _
        _ = wi y * 1 := by rw [hy]
        _ = wi y := mul_one _
    have huv : u0 = v0 * wi := by
      funext y
      have hv1 : v0 y * v1 y = 1 := congrFun v.mul_inv y
      have hwi_y : wi y = v1 y * u0 y := by
        dsimp only [wi, v1, u0, w]; rw [mul_inv_rev, Units.val_mul]; rfl
      change u0 y = v0 y * wi y
      rw [hwi_y, ← mul_assoc, hv1, one_mul]
    change M₂.RegAt x u0
    rw [huv, mul_comm]
    exact hv.left_mul (Y.regAt_𝒪.mpr hwi)
  have hunit : ∀ x : Y, ∃ a : Y.Os x, IsUnit a ∧ a * e₁ x = e₂ x := fun x =>
    Scheme.IdealSheafData.exists_unit_of_span_eq (hne x) (hspan x)
  choose a ha_unit ha_eq using hunit
  have hu : IsUnit a := Pi.isUnit_iff.mpr ha_unit
  let u : Y.Rawˣ := hu.unit
  have hue : (↑u : Y.Raw) * e₁ = e₂ := funext ha_eq
  have hne₂ : ∀ x, e₂ x ∈ (Y.Os x)⁰ := fun x => by
    rw [← congrFun hue x, Pi.mul_apply]
    have hux : IsUnit ((↑u : Y.Raw) x) := u.isUnit.map (Pi.evalRingHom (fun z => Y.Os z) x)
    exact mul_mem hux.mem_nonZeroDivisors (hne x)
  have hL₁' : (LineBundle.principal Y.𝒪 u * L₁).Reg e₂ := by
    rw [← hue]
    exact (LineBundle.reg_principal_mul (R := Y.𝒪) (u := u) (L := L₁) (s := e₁)).mpr h₁
  have heq : LineBundle.principal Y.𝒪 u * L₁ = L₂ := heq_same hL₁' h₂ hne₂
  exact ⟨u, heq⟩

private noncomputable def fieldGammaEquiv_p : k ≃+* Γ(Sp k, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv

private noncomputable def polyGammaEquiv_p (i : Fin 3) :
    MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤) ≃+* MvPolynomial {l : Fin 3 // l ≠ i} k :=
  RingEquiv.ofBijective (MvPolynomial.map (fieldGammaEquiv_p (k := k)).symm.toRingHom)
    ⟨MvPolynomial.map_injective _ (fieldGammaEquiv_p (k := k)).symm.injective,
     MvPolynomial.map_surjective _ (fieldGammaEquiv_p (k := k)).symm.surjective⟩

private noncomputable def planeChartIso_p (i : Fin 3) :
    Sp (MvPolynomial {l : Fin 3 // l ≠ i} k) ≅ 𝔸({l : Fin 3 // l ≠ i}; Sp k) :=
  (Scheme.Spec.mapIso (polyGammaEquiv_p (k := k) i).toCommRingCatIso.op)
    ≪≫ (AffineSpace.isoOfIsAffine {l : Fin 3 // l ≠ i} (Sp k)).symm

private noncomputable def planeChartHom_p (i : Fin 3) :
    Sp (MvPolynomial {l : Fin 3 // l ≠ i} k) ⟶ P2p k :=
  (planeChartIso_p (k := k) i).hom ≫ PSpace.ofAffine (Sp k) i

private instance planeChartHom_p_isOpenImmersion (i : Fin 3) :
    IsOpenImmersion (planeChartHom_p (k := k) i) := by
  unfold planeChartHom_p; infer_instance

private lemma planeChartHom_p_opensRange (i : Fin 3) :
    (planeChartHom_p (k := k) i).opensRange = PSpace.relChart (Sp k) i := by
  unfold planeChartHom_p
  rw [Scheme.Hom.opensRange_comp_of_isIso, PSpace.opensRange_ofAffine]

private lemma planeChartHom_p_preimage (k : Type) [Field k] (i : Fin 3) :
    planeChartHom_p k i ⁻¹ᵁ PSpace.relChart (Sp k) i = ⊤ :=
  top_le_iff.mp fun y _ => by
    change planeChartHom_p k i y ∈ PSpace.relChart (Sp k) i
    rw [← PSpace.opensRange_ofAffine]
    exact ⟨(planeChartIso_p k i).hom y, rfl⟩

private lemma planeChartIso_p_hom_appTop_eval (i : Fin 3)
    (g : MvPolynomial {l : Fin 3 // l ≠ i} k) :
    (planeChartIso_p (k := k) i).hom.appTop
      ((AffineSpace.isoOfIsAffine {l : Fin 3 // l ≠ i} (Sp k)).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))).inv
          ((polyGammaEquiv_p (k := k) i).symm g))) =
      Sp.global g := by
  have hcomp : (planeChartIso_p (k := k) i).hom ≫
      (AffineSpace.isoOfIsAffine {l : Fin 3 // l ≠ i} (Sp k)).hom =
      Scheme.Spec.map (CommRingCat.ofHom (polyGammaEquiv_p (k := k) i).toRingHom).op := by
    dsimp only [planeChartIso_p]; simp
  let q₀ : MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤) := (polyGammaEquiv_p (k := k) i).symm g
  have h1 := congrArg (fun (m : Sp (MvPolynomial {l : Fin 3 // l ≠ i} k) ⟶
      Spec (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))) =>
      m.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))).inv q₀)) hcomp
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1
  have h2 : (Scheme.Spec.map (CommRingCat.ofHom (polyGammaEquiv_p (k := k) i).toRingHom).op).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))).inv q₀) =
      Sp.global g := by
    have hnat' := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (polyGammaEquiv_p (k := k) i).toRingHom)) q₀
    rw [CommRingCat.comp_apply] at hnat'
    exact hnat'.symm.trans (by
      change Sp.global ((polyGammaEquiv_p (k := k) i) ((polyGammaEquiv_p (k := k) i).symm g)) = Sp.global g
      rw [(polyGammaEquiv_p (k := k) i).apply_symm_apply])
  rw [h2] at h1; exact h1

private lemma planeChartHom_p_appLE_relChartSpecEquiv (i : Fin 3)
    (g : MvPolynomial {l : Fin 3 // l ≠ i} k) :
    (planeChartHom_p (k := k) i).appLE (PSpace.relChart (Sp k) i) ⊤ (planeChartHom_p_preimage k i).ge
      (PSpace.relChartSpecEquiv (CommRingCat.of k) i g) = Sp.global g := by
  have hinv_eval : ∀ q : MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤),
      (AffineSpace.isoOfIsAffine {l : Fin 3 // l ≠ i} (Sp k)).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))).inv q) =
      MvPolynomial.eval₂Hom ((𝔸({l : Fin 3 // l ≠ i}; Sp k) ↘ Sp k).appTop).hom
        (AffineSpace.coord (Sp k)) q := fun q => by
    rw [AffineSpace.isoOfIsAffine_hom_appTop]
    change ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))).inv ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))).hom ≫
      CommRingCat.ofHom (MvPolynomial.eval₂Hom ((𝔸({l : Fin 3 // l ≠ i}; Sp k) ↘ Sp k).appTop).hom
        (AffineSpace.coord (Sp k)))) q = _
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]; rfl
  have hcomp_aff : ∀ p : MvPolynomial {l : Fin 3 // l ≠ i} k,
      (PSpace.ofAffine (Sp k) i).appLE (PSpace.relChart (Sp k) i) ⊤
        (PSpace.preimage_ofAffine (Sp k) i).ge
        (PSpace.relChartSpecEquiv (CommRingCat.of k) i p) =
      (AffineSpace.isoOfIsAffine {l : Fin 3 // l ≠ i} (Sp k)).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))).inv
          ((polyGammaEquiv_p (k := k) i).symm p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [PSpace.relChartSpecEquiv_C, hinv_eval]
      have hC : (polyGammaEquiv_p (k := k) i).symm (MvPolynomial.C a) =
          MvPolynomial.C (fieldGammaEquiv_p (k := k) a) := by
        apply (polyGammaEquiv_p (k := k) i).injective
        rw [RingEquiv.apply_symm_apply]; dsimp only [polyGammaEquiv_p]; simp
      rw [hC, MvPolynomial.eval₂Hom_C]
      have hcomp := Scheme.Hom.appLE_comp_appLE (PSpace.ofAffine (Sp k) i) prod.fst ⊤
        (PSpace.relChart (Sp k) i) ⊤
        (by rw [Scheme.Hom.preimage_top]; exact le_top)
        (PSpace.preimage_ofAffine (Sp k) i).ge
      rw [Scheme.Hom.appLE_top] at hcomp
      have h := congrArg (fun φ => φ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)) hcomp
      rw [CommRingCat.comp_apply, PSpace.ofAffine_fst] at h
      exact h
    | add p q hp hq =>
      rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, hp,
        PSpace.relChartSpecEquiv_X, PSpace.ofAffine_ratio]
      congr 1
      have hX : (polyGammaEquiv_p (k := k) i).symm (MvPolynomial.X j) = MvPolynomial.X j := by
        apply (polyGammaEquiv_p (k := k) i).injective
        rw [RingEquiv.apply_symm_apply]; dsimp only [polyGammaEquiv_p]; simp
      rw [hX, hinv_eval, MvPolynomial.eval₂Hom_X']
  have h1 : (planeChartHom_p (k := k) i).appLE (PSpace.relChart (Sp k) i) ⊤
      (planeChartHom_p_preimage k i).ge
      (PSpace.relChartSpecEquiv (CommRingCat.of k) i g) =
      (planeChartIso_p (k := k) i).hom.appTop
        ((PSpace.ofAffine (Sp k) i).appLE (PSpace.relChart (Sp k) i) ⊤
          (PSpace.preimage_ofAffine (Sp k) i).ge
          (PSpace.relChartSpecEquiv (CommRingCat.of k) i g)) := by
    have hcomp_app := Scheme.Hom.appLE_comp_appLE (planeChartIso_p (k := k) i).hom
      (PSpace.ofAffine (Sp k) i) (PSpace.relChart (Sp k) i) ⊤ ⊤
      (PSpace.preimage_ofAffine (Sp k) i).ge le_top
    have hcomp_app' := congrArg (fun φ => φ (PSpace.relChartSpecEquiv (CommRingCat.of k) i g)) hcomp_app.symm
    dsimp only [planeChartHom_p]
    simpa only [CommRingCat.comp_apply, Scheme.Hom.appLE_top] using hcomp_app'
  rw [h1, hcomp_aff g]
  exact planeChartIso_p_hom_appTop_eval (k := k) i g

private lemma germOs_app_preimage_top_p {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)
    (hU : f ⁻¹ᵁ U = ⊤) (y : X) (hyU : y ∈ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    (X.germOs (f ⁻¹ᵁ U) y hyU) (f.app U s) = (X.germOs ⊤ y trivial) (f.appLE U ⊤ hU.ge s) :=
  (X.germOs_res (homOfLE hU.ge) y trivial (f.app U s)).symm

private lemma planeChartHom_p_mapOs_relChartSpecEquiv (i : Fin 3)
    (g : MvPolynomial {l : Fin 3 // l ≠ i} k)
    (y : Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)) :
    (planeChartHom_p (k := k) i).mapOs y
      ((P2p k).germOs (PSpace.relChart (Sp k) i) (planeChartHom_p (k := k) i y)
        (planeChartHom_p_opensRange (k := k) i ▸ Set.mem_range_self y)
        (PSpace.relChartSpecEquiv (CommRingCat.of k) i g)) =
      Sp.raw g y := by
  have hyU : planeChartHom_p (k := k) i y ∈ PSpace.relChart (Sp k) i :=
    planeChartHom_p_opensRange (k := k) i ▸ Set.mem_range_self y
  have h2 := Scheme.Hom.mapOs_germOs (planeChartHom_p (k := k) i) (PSpace.relChart (Sp k) i) y hyU
    (PSpace.relChartSpecEquiv (CommRingCat.of k) i g)
  have h3 : ((Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)).germOs
      ((planeChartHom_p (k := k) i) ⁻¹ᵁ PSpace.relChart (Sp k) i) y hyU)
      ((planeChartHom_p (k := k) i).app (PSpace.relChart (Sp k) i)
        (PSpace.relChartSpecEquiv (CommRingCat.of k) i g)) =
      Sp.raw g y := by
    rw [germOs_app_preimage_top_p (planeChartHom_p (k := k) i) (PSpace.relChart (Sp k) i)
      (planeChartHom_p_preimage k i) y hyU, planeChartHom_p_appLE_relChartSpecEquiv (k := k) i g]
    exact (Sp.raw_eq_germ g y).symm
  exact h2.trans h3

set_option maxHeartbeats 800000 in
private lemma planeChartHom_p_poly_eq (i : Fin 3) {d : ℕ}
    {P : MvPolynomial (Fin 3) k} (hP : P.IsHomogeneous d)
    (y : Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)) :
    ∃ g : MvPolynomial {l : Fin 3 // l ≠ i} k,
      PSpace.chartPoly (R := k) i P = PSpace.relChartSpecEquiv (CommRingCat.of k) i g ∧
      ∃ u : (Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)).Os y, IsUnit u ∧
        (planeChartHom_p (k := k) i).mapOs y (PSpace.poly P (planeChartHom_p (k := k) i y)) = u ^ d * Sp.raw g y := by
  have hy : planeChartHom_p (k := k) i y ∈ PSpace.relChart (Sp k) i :=
    planeChartHom_p_opensRange (k := k) i ▸ Set.mem_range_self y
  obtain ⟨g, hg⟩ := (PSpace.relChartSpecEquiv (CommRingCat.of k) i).surjective
    (PSpace.chartPoly (R := k) i P)
  let u : (Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)).Os y :=
    (planeChartHom_p (k := k) i).mapOs y (PSpace.relX (Sp k) i (planeChartHom_p (k := k) i y))
  have hu : IsUnit u := ((PSpace.isUnit_relX (Sp k) i (planeChartHom_p (k := k) i y)).mpr hy).map _
  refine ⟨g, hg.symm, u, hu, ?_⟩
  have h1 : PSpace.poly P (planeChartHom_p (k := k) i y) =
      (PSpace.relX (Sp k) i (planeChartHom_p (k := k) i y)) ^ d *
        (P2p k).germOs (PSpace.relChart (Sp k) i) (planeChartHom_p (k := k) i y) hy
          (PSpace.relChartSpecEquiv (CommRingCat.of k) i g) := by
    have h2 : (P2p k).germOs (PSpace.relChart (Sp k) i) (planeChartHom_p (k := k) i y) hy
        (PSpace.chartPoly (R := k) i P) =
        (P2p k).germOs (PSpace.relChart (Sp k) i) (planeChartHom_p (k := k) i y) hy
          (PSpace.relChartSpecEquiv (CommRingCat.of k) i g) := by
      rw [← hg]
    rw [← h2, PSpace.poly_eq i hP _ hy]
  have h3 := planeChartHom_p_mapOs_relChartSpecEquiv (k := k) i g y
  have h4 := congrArg ((planeChartHom_p (k := k) i).mapOs y) h1
  rw [map_mul, map_pow, h3] at h4
  exact h4

private noncomputable def dehomPoly (i : Fin 3) :
    MvPolynomial (Fin 3) k →+* MvPolynomial {l : Fin 3 // l ≠ i} k :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j : Fin 3 => if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩)

private lemma chartPoly_eq_dehomPoly (i : Fin 3) (P : MvPolynomial (Fin 3) k) :
    PSpace.chartPoly (R := k) i P = PSpace.relChartSpecEquiv (CommRingCat.of k) i (dehomPoly (k := k) i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [PSpace.chartPoly_C]
    dsimp only [dehomPoly]
    rw [MvPolynomial.eval₂Hom_C, PSpace.relChartSpecEquiv_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, dehomPoly, MvPolynomial.eval₂Hom_X']
    congr 1
    by_cases h : j = i
    · subst h; simp [PSpace.chartPoly_X, PSpace.relRatio_self]
    · simp [h, PSpace.chartPoly_X (R := k), ← PSpace.chartPoly_rename (R := k) i (MvPolynomial.X ⟨j, h⟩)]

private lemma dehomPoly_rename (i : Fin 3) (p : MvPolynomial {l : Fin 3 // l ≠ i} k) :
    dehomPoly (k := k) i (MvPolynomial.rename Subtype.val p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dehomPoly]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, hp]; simp [dehomPoly, j.2]

private lemma isHomogeneous_X_mul_plane (k : Type) [Field k] (i : Fin 3) {m : ℕ} {p : MvPolynomial (Fin 3) k}
    (hp : (MvPolynomial.X (R := k) i * p).IsHomogeneous (m + 1)) : p.IsHomogeneous m := by
  rw [MvPolynomial.IsHomogeneous] at hp ⊢
  intro e he
  have hne : (MvPolynomial.X (R := k) i * p).coeff (Finsupp.single i 1 + e) ≠ 0 := by
    simp only [MvPolynomial.coeff_X_mul]; exact he
  have h2 := hp hne
  have hadd : (Finsupp.weight (1 : Fin 3 → ℕ)) (Finsupp.single i 1 + e) =
      (Finsupp.weight (1 : Fin 3 → ℕ)) (Finsupp.single i 1) + (Finsupp.weight (1 : Fin 3 → ℕ)) e :=
    map_add (Finsupp.weight (1 : Fin 3 → ℕ)) _ _
  have h1 : (Finsupp.weight 1) (Finsupp.single i (1 : ℕ)) = 1 := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [hadd, h1] at h2
  omega

private lemma dehomPoly_monomial (i : Fin 3) (e : Fin 3 →₀ ℕ) (c : k) :
    dehomPoly (k := k) i (MvPolynomial.monomial e c) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun l : {l : Fin 3 // l ≠ i} => e l.val)) c := by
  let m' : (Fin 3 →₀ ℕ) → ({l : Fin 3 // l ≠ i} →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm (fun l : {l : Fin 3 // l ≠ i} => e l.val)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.monomial_eq, Finsupp.prod]
  conv_rhs => rw [Finsupp.prod]
  have h0' : (dehomPoly (k := k) i) (∏ j ∈ e.support, MvPolynomial.X (R := k) j ^ e j) =
      ∏ j ∈ e.support, (dehomPoly (k := k) i) (MvPolynomial.X (R := k) j) ^ e j := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => map_pow _ _ _
  rw [h0']
  have h1 : ∏ j ∈ e.support, (dehomPoly (k := k) i (MvPolynomial.X (R := k) j) ^ e j) =
      ∏ j : Fin 3, (dehomPoly (k := k) i (MvPolynomial.X (R := k) j) ^ e j) := by
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
    rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  have h2 : ∏ j ∈ (m' e).support, (MvPolynomial.X (R := k) j ^ (m' e) j) =
      ∏ j : {l : Fin 3 // l ≠ i}, (MvPolynomial.X (R := k) j ^ (m' e) j) := by
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
    have h0 : (m' e) j = 0 := Finsupp.notMem_support_iff.mp hj
    rw [h0, pow_zero]
  rw [h2]
  have hC : (dehomPoly (k := k) i) (MvPolynomial.C c) = MvPolynomial.C c := by simp [dehomPoly]
  change (dehomPoly (k := k) i) (MvPolynomial.C c) *
      ∏ j ∈ e.support, (dehomPoly (k := k) i) (MvPolynomial.X (R := k) j) ^ e j =
    MvPolynomial.C c * ∏ j : {l : Fin 3 // l ≠ i}, MvPolynomial.X (R := k) j ^ (m' e) j
  rw [hC, h1, Fintype.prod_eq_mul_prod_compl i]
  have hi1 : dehomPoly (k := k) i (MvPolynomial.X i) ^ e i = 1 := by simp [dehomPoly]
  rw [hi1, one_mul]
  congr 1
  refine Finset.prod_bij
      (s := ({i} : Finset (Fin 3))ᶜ) (t := (Finset.univ : Finset {l : Fin 3 // l ≠ i}))
      (f := fun j => (dehomPoly (k := k) i (MvPolynomial.X (R := k) j) ^ e j))
      (g := fun j => (MvPolynomial.X (R := k) j ^ (m' e) j))
      (fun j hj => (⟨j, fun h => (Finset.mem_compl.mp hj) (Finset.mem_singleton.mpr h)⟩ : {l : Fin 3 // l ≠ i})) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro y _; exact ⟨y.val, Finset.mem_compl.mpr (by simp [y.2]), rfl⟩
  · intro j hj
    have hne : j ≠ i := fun h => (Finset.mem_compl.mp hj) (Finset.mem_singleton.mpr h)
    simp [dehomPoly, hne, m']

private lemma totalDegree_dehomPoly_le_of_isHomogeneous (i : Fin 3) {m : ℕ}
    {P : MvPolynomial (Fin 3) k} (hP : P.IsHomogeneous m) :
    (dehomPoly (k := k) i P).totalDegree ≤ m := by
  let m' : (Fin 3 →₀ ℕ) → ({l : Fin 3 // l ≠ i} →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm (fun l : {l : Fin 3 // l ≠ i} => e l.val)
  have hsum_m' : ∀ e : Fin 3 →₀ ℕ, (m' e).sum (fun _ n => n) + e i = e.sum (fun _ n => n) := fun e => by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have h1 : ∑ l : {l : Fin 3 // l ≠ i}, (m' e) l = ∑ j ∈ Finset.univ.erase i, e j :=
      Finset.sum_bij (fun l _ => l.val) (fun l _ => Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
        (fun l _ => rfl)
    have h2 : e i + ∑ j ∈ Finset.univ.erase i, e j = ∑ j : Fin 3, e j :=
      Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
    omega
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro e' he'
  have hdehom_sum : dehomPoly (k := k) i P =
      ∑ e ∈ P.support, MvPolynomial.monomial (m' e) (P.coeff e) := by
    conv_lhs => rw [P.as_sum]; rw [map_sum]
    exact Finset.sum_congr rfl fun e _ => dehomPoly_monomial (k := k) i e (P.coeff e)
  rw [hdehom_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he'
  have hex : ∃ e ∈ P.support, MvPolynomial.coeff e' (MvPolynomial.monomial (m' e) (P.coeff e)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he' (Finset.sum_eq_zero hall)
  obtain ⟨e, heP, hne⟩ := hex
  have he'e : m' e = e' := by
    by_contra hneq
    exact hne (by simp only [MvPolynomial.coeff_monomial, ite_eq_right hneq])
  have hdeg := hP (MvPolynomial.mem_support_iff.mp heP)
  rw [Finsupp.weight_apply] at hdeg
  have hsum_e : e.sum (fun _ n => n) = m := by simpa [Finsupp.sum] using hdeg
  have h1 := hsum_m' e
  rw [he'e, hsum_e] at h1
  change e'.sum (fun _ n => n) ≤ m
  omega

private lemma exists_X_mul_of_isHomogeneous_of_dehomPoly_eq_zero (i : Fin 3) {n : ℕ}
    {D : MvPolynomial (Fin 3) k} (hD_hom : D.IsHomogeneous (n + 1))
    (hD : dehomPoly (k := k) i D = 0) :
    ∃ Q : MvPolynomial (Fin 3) k, D = MvPolynomial.X i * Q := by
  let m' : (Fin 3 →₀ ℕ) → ({l : Fin 3 // l ≠ i} →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm (fun l : {l : Fin 3 // l ≠ i} => e l.val)
  have hsum_m' : ∀ e : Fin 3 →₀ ℕ, (m' e).sum (fun _ l => l) + e i = e.sum (fun _ l => l) := fun e => by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have h1 : ∑ l : {l : Fin 3 // l ≠ i}, (m' e) l = ∑ j ∈ Finset.univ.erase i, e j :=
      Finset.sum_bij (fun l _ => l.val) (fun l _ => Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
        (fun l _ => rfl)
    have h2 : e i + ∑ j ∈ Finset.univ.erase i, e j = ∑ j : Fin 3, e j :=
      Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
    omega
  have hcoeff0 : ∀ e ∈ D.support, e i ≠ 0 := by
    intro e he he0
    have hc_ne : D.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have hce : MvPolynomial.coeff (m' e) (dehomPoly (k := k) i D) = D.coeff e := by
      have hsum : dehomPoly (k := k) i D =
          ∑ e' ∈ D.support, MvPolynomial.monomial (m' e') (D.coeff e') := by
        conv_lhs => rw [D.as_sum]; rw [map_sum]
        exact Finset.sum_congr rfl fun e' _ => dehomPoly_monomial (k := k) i e' (D.coeff e')
      rw [hsum]
      have hcs : MvPolynomial.coeff (m' e) (∑ e' ∈ D.support, MvPolynomial.monomial (m' e') (D.coeff e')) =
          ∑ e' ∈ D.support, MvPolynomial.coeff (m' e) (MvPolynomial.monomial (m' e') (D.coeff e')) :=
        MvPolynomial.coeff_sum _ _ _
      rw [hcs, Finset.sum_eq_single e]
      · simp only [MvPolynomial.coeff_monomial, ite_true]
      · intro e' he' hne'
        simp only [MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso; apply hne'
          have hdeg1 := hD_hom (MvPolynomial.mem_support_iff.mp he)
          have hdeg2 := hD_hom (MvPolynomial.mem_support_iff.mp he')
          have hsum_e : e.sum (fun _ n => n) = n + 1 := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg1
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            simpa using hdeg1
          have hsum_e' : e'.sum (fun _ n => n) = n + 1 := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg2
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            simpa using hdeg2
          have h1 := hsum_m' e; have h2 := hsum_m' e'
          have heq' : (m' e').sum (fun _ l => l) = (m' e).sum (fun _ l => l) := congrArg (fun s => s.sum (fun _ l => l)) heq
          rw [he0, hsum_e] at h1; rw [heq', hsum_e'] at h2
          ext j
          by_cases hj : j = i
          · subst hj; omega
          · exact congrFun (congrArg DFunLike.coe heq) ⟨j, hj⟩
        · rfl
      · intro hnot; exact (hnot he).elim
    rw [hD] at hce
    have h0 : MvPolynomial.coeff (m' e) (0 : MvPolynomial {l : Fin 3 // l ≠ i} k) = 0 :=
      map_zero (MvPolynomial.coeffAddMonoidHom (σ := _) (R := k) (m' e))
    rw [h0] at hce
    exact hc_ne hce.symm
  refine ⟨∑ e ∈ D.support, MvPolynomial.monomial (e - Finsupp.single i 1) (D.coeff e), ?_⟩
  conv_lhs => rw [D.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hei : e i ≠ 0 := hcoeff0 e he
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (fun s => MvPolynomial.monomial s (D.coeff e)) ?_
  ext j
  by_cases hj : j = i
  · subst hj; simp; omega
  · simp [hj]

private lemma eq_zero_of_isHomogeneous_of_dehomPoly_eq_zero (i : Fin 3) :
    ∀ n : ℕ, ∀ D : MvPolynomial (Fin 3) k, D.IsHomogeneous n →
      dehomPoly (k := k) i D = 0 → D = 0 := by
  intro n
  induction n with
  | zero =>
    intro D hD hD0
    have hdeg0 : D.totalDegree ≤ 0 := by
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro m hm
      have hne : D.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hdeg := hD hne
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
    have hDC : D = MvPolynomial.C (D.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg0)
    rw [hDC] at hD0; dsimp only [dehomPoly] at hD0; rw [MvPolynomial.eval₂Hom_C] at hD0
    have hc0 : D.coeff 0 = 0 := MvPolynomial.C_eq_zero.mp hD0
    rw [hDC, hc0, map_zero]
  | succ n ih =>
    intro D hD hD0
    obtain ⟨Q, hDQ⟩ := exists_X_mul_of_isHomogeneous_of_dehomPoly_eq_zero (k := k) i hD hD0
    have hQ_hom : Q.IsHomogeneous n := isHomogeneous_X_mul_plane (k := k) i (hDQ ▸ hD)
    have hQ0 : dehomPoly (k := k) i Q = 0 := by
      have : dehomPoly (k := k) i (MvPolynomial.X i * Q) = 0 := hDQ.symm ▸ hD0
      rwa [map_mul, show dehomPoly (k := k) i (MvPolynomial.X i) = 1 by simp [dehomPoly], one_mul] at this
    rw [hDQ, ih Q hQ_hom hQ0, mul_zero]

private lemma poly_eq_of_chartPoly_eq {i : Fin 3} {d : ℕ}
    {P Q : MvPolynomial (Fin 3) k} (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (heq : PSpace.chartPoly (R := k) i P = PSpace.chartPoly (R := k) i Q) :
    P = Q := by
  let D : MvPolynomial (Fin 3) k := P - Q
  have hD0 : dehomPoly (k := k) i D = 0 := by
    apply (PSpace.relChartSpecEquiv (CommRingCat.of k) i).injective
    rw [← chartPoly_eq_dehomPoly, map_zero, map_sub, heq, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_dehomPoly_eq_zero (k := k) i d D (hP.sub hQ) hD0)

private lemma totalDegree_le_rename_subtype {i : Fin 3}
    (p : MvPolynomial {l : Fin 3 // l ≠ i} k) :
    p.totalDegree ≤ (MvPolynomial.rename (Subtype.val : {l : Fin 3 // l ≠ i} → Fin 3) p).totalDegree := by
  let m' : ({l : Fin 3 // l ≠ i} →₀ ℕ) → (Fin 3 →₀ ℕ) :=
    fun d => Finsupp.equivFunOnFinite.symm (fun j : Fin 3 => if h : j = i then 0 else d ⟨j, h⟩)
  change (p.support.sup fun s => s.sum fun _ n => n) ≤
    ((MvPolynomial.rename (Subtype.val : {l : Fin 3 // l ≠ i} → Fin 3) p).support.sup fun s => s.sum fun _ n => n)
  refine Finset.sup_le fun e he => ?_
  have hcoeff : (MvPolynomial.rename (Subtype.val : {l : Fin 3 // l ≠ i} → Fin 3) p).coeff (m' e) = p.coeff e := by
    have hsum : MvPolynomial.rename (Subtype.val : {l : Fin 3 // l ≠ i} → Fin 3) p =
        ∑ d ∈ p.support, MvPolynomial.monomial (m' d) (p.coeff d) := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.monomial_eq, MvPolynomial.rename_C]
      congr 1
      let S0 : Finset {l : Fin 3 // l ≠ i} := d.support
      have hL : (d.prod fun l n => MvPolynomial.X (R := k) l ^ n) =
          ∏ l ∈ S0, MvPolynomial.X (R := k) l ^ d l := by
        rfl
      have hR : ((m' d).prod fun j n => MvPolynomial.X (R := k) j ^ n) =
          ∏ l ∈ S0, MvPolynomial.X (R := k) l.val ^ d l := by
        change ∏ j ∈ (m' d).support, MvPolynomial.X (R := k) j ^ (m' d) j =
          ∏ l ∈ S0, MvPolynomial.X (R := k) l.val ^ d l
        have hEq : ∏ l ∈ S0, MvPolynomial.X (R := k) l.val ^ d l =
            ∏ l ∈ S0, MvPolynomial.X (R := k) l.val ^ (m' d) l.val :=
          Finset.prod_congr rfl fun l _ => by simp [m', l.2]
        have himg : ∏ j ∈ S0.image Subtype.val, MvPolynomial.X (R := k) j ^ (m' d) j =
            ∏ l ∈ S0, MvPolynomial.X (R := k) l.val ^ (m' d) l.val :=
          Finset.prod_image (fun a _ b _ hab => Subtype.ext hab)
        rw [hEq, ← himg]
        have hsub : S0.image Subtype.val ⊆ (m' d).support := by
          intro j hj
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
          exact Finsupp.mem_support_iff.mpr (by simp [m', l.2, Finsupp.mem_support_iff.mp hl])
        rw [← Finset.prod_subset hsub (fun j hj hnot => by
          have hne : (m' d) j ≠ 0 := Finsupp.mem_support_iff.mp hj
          have hji : j ≠ i := by
            intro heq; subst heq
            exact hne (by simp [m'])
          exact (hnot (Finset.mem_image.mpr ⟨⟨j, hji⟩, Finsupp.mem_support_iff.mpr (fun hd0 => hne (by simp [m', hji, hd0])), rfl⟩)).elim)]
      rw [hL, map_prod, hR]
      refine Finset.prod_congr rfl fun l _ => by rw [map_pow, MvPolynomial.rename_X]
    rw [hsum, show ∀ (f : _ → MvPolynomial (Fin 3) k),
        MvPolynomial.coeff (m' e) (∑ d ∈ p.support, f d) = ∑ d ∈ p.support, MvPolynomial.coeff (m' e) (f d) from
      fun f => map_sum (MvPolynomial.coeffAddMonoidHom (m' e)) f p.support]
    by_cases he' : e ∈ p.support
    · rw [Finset.sum_eq_single e]
      · simp [MvPolynomial.coeff_monomial]
      · intro d _ hd
        simp only [MvPolynomial.coeff_monomial]
        split_ifs with h
        · exfalso; apply hd
          ext l
          have hl := congrFun (congrArg DFunLike.coe h) l.val
          simpa [m', l.2] using hl
        · rfl
      · intro h; exact (h he').elim
    · have hp0 : p.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he'
      rw [hp0]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hne : m' d ≠ m' e := fun h => he' (by
        have hde : d = e := by
          ext l
          have hl := congrFun (congrArg DFunLike.coe h) l.val
          simpa [m', l.2] using hl
        exact hde ▸ hd)
      simp [MvPolynomial.coeff_monomial, hne]
  have he'_mem : m' e ∈ (MvPolynomial.rename (Subtype.val : {l : Fin 3 // l ≠ i} → Fin 3) p).support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    exact MvPolynomial.mem_support_iff.mp he (hcoeff.symm.trans h0)
  have hsum_eq : (m' e).sum (fun _ n => n) = e.sum (fun _ n => n) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have h1 : ∑ l : {l : Fin 3 // l ≠ i}, e l = ∑ j ∈ Finset.univ.erase i, (m' e) j :=
      Finset.sum_bij (fun l _ => l.val) (fun l _ => Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
        (fun l _ => by simp [m', l.2])
    have h2 : (m' e) i + ∑ j ∈ Finset.univ.erase i, (m' e) j = ∑ j : Fin 3, (m' e) j :=
      Finset.add_sum_erase Finset.univ (m' e) (Finset.mem_univ i)
    have hei : (m' e) i = 0 := by simp [m']
    omega
  have hle := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ n => n) he'_mem
  omega

private lemma planeChartIso_p_hom_comp_fst (k : Type) [Field k] (j : Fin 3) :
    (planeChartIso_p (k := k) j).hom ≫ (𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := k) (σ := {l : Fin 3 // l ≠ j}))) := by
  apply AlgebraicGeometry.ext_of_isAffine
  rw [Scheme.Hom.comp_appTop]
  ext r
  let r₀ : k := (Scheme.ΓSpecIso (CommRingCat.of k)).hom r
  have hr_eq : r = (Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀ :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id r).symm
  have h0 : PSpace.ofAffine (Sp k) j ≫ (prod.fst : P2p k ⟶ Sp k) = 𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k :=
    PSpace.ofAffine_fst (Sp k) j
  have h1' : ((planeChartIso_p (k := k) j).hom ≫ (𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ j} k))).inv
        (MvPolynomial.C (R := k) (σ := {l : Fin 3 // l ≠ j}) r₀) := by
    have hcomp := Scheme.Hom.appLE_comp_appLE (PSpace.ofAffine (Sp k) j) prod.fst ⊤
      (PSpace.relChart (Sp k) j) ⊤
      (by rw [Scheme.Hom.preimage_top]; exact le_top)
      (PSpace.preimage_ofAffine (Sp k) j).ge
    rw [Scheme.Hom.appLE_top] at hcomp
    have h2 := congrArg (fun φ => φ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀)) hcomp
    rw [CommRingCat.comp_apply, PSpace.ofAffine_fst] at h2
    have hC_eq : (PSpace.ofAffine (Sp k) j).appLE (PSpace.relChart (Sp k) j) ⊤
        (PSpace.preimage_ofAffine (Sp k) j).ge
        (((π2p k).appLE ⊤ (PSpace.relChart (Sp k) j) (by rw [Scheme.Hom.preimage_top]; exact le_top))
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀)) =
        (PSpace.ofAffine (Sp k) j).appLE (PSpace.relChart (Sp k) j) ⊤
          (PSpace.preimage_ofAffine (Sp k) j).ge
          (PSpace.relChartSpecEquiv (CommRingCat.of k) j
            (MvPolynomial.C (R := k) (σ := {l : Fin 3 // l ≠ j}) r₀)) :=
      congrArg ((PSpace.ofAffine (Sp k) j).appLE (PSpace.relChart (Sp k) j) ⊤ (PSpace.preimage_ofAffine (Sp k) j).ge)
        (PSpace.relChartSpecEquiv_C (CommRingCat.of k) j r₀).symm
    have h3 : ((planeChartIso_p (k := k) j).hom ≫ (𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀) =
        (planeChartIso_p (k := k) j).hom.appTop
          ((PSpace.ofAffine (Sp k) j).appLE (PSpace.relChart (Sp k) j) ⊤ (PSpace.preimage_ofAffine (Sp k) j).ge
            (PSpace.relChartSpecEquiv (CommRingCat.of k) j
              (MvPolynomial.C (R := k) (σ := {l : Fin 3 // l ≠ j}) r₀))) := by
      have h5 : (planeChartIso_p (k := k) j).hom ≫ (𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k) =
          (planeChartIso_p (k := k) j).hom ≫ (PSpace.ofAffine (Sp k) j ≫ prod.fst) := by
        rw [PSpace.ofAffine_fst]
      rw [h5, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have h2' : (PSpace.ofAffine (Sp k) j).appLE (PSpace.relChart (Sp k) j) ⊤
          (PSpace.preimage_ofAffine (Sp k) j).ge
          ((π2p k).appLE ⊤ (PSpace.relChart (Sp k) j) (by rw [Scheme.Hom.preimage_top]; exact le_top)
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀)) =
          (PSpace.ofAffine (Sp k) j ≫ prod.fst).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀) := by
        have h2r : (𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀) =
            (PSpace.ofAffine (Sp k) j ≫ prod.fst).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀) := by
          rw [h0]
        exact h2.trans h2r
      exact congrArg (planeChartIso_p (k := k) j).hom.appTop (h2'.symm.trans hC_eq)
    have hcomp_φ := (Scheme.Hom.appLE_comp_appLE (planeChartIso_p (k := k) j).hom
      (PSpace.ofAffine (Sp k) j) (PSpace.relChart (Sp k) j) ⊤ ⊤
      (PSpace.preimage_ofAffine (Sp k) j).ge le_top).symm
    rw [Scheme.Hom.appLE_top] at hcomp_φ
    rw [h3]
    have hstep := ConcreteCategory.congr_hom hcomp_φ
      (PSpace.relChartSpecEquiv (CommRingCat.of k) j (MvPolynomial.C (R := k) (σ := {l : Fin 3 // l ≠ j}) r₀))
    rw [CommRingCat.comp_apply] at hstep
    exact hstep.symm.trans
      (planeChartHom_p_appLE_relChartSpecEquiv (k := k) j (MvPolynomial.C (R := k) (σ := {l : Fin 3 // l ≠ j}) r₀))
  have hRHS : (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := k) (σ := {l : Fin 3 // l ≠ j})))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ j} k))).inv
        (MvPolynomial.C (R := k) (σ := {l : Fin 3 // l ≠ j}) r₀) := by
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.C (R := k) (σ := {l : Fin 3 // l ≠ j})))) r₀
    rw [CommRingCat.comp_apply] at hnat
    exact hnat.symm
  rw [hr_eq]
  have hcomp_top : Scheme.Hom.appTop (𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k) ≫
      Scheme.Hom.appTop (planeChartIso_p (k := k) j).hom =
      Scheme.Hom.appTop ((planeChartIso_p (k := k) j).hom ≫ 𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k) :=
    (Scheme.Hom.comp_appTop (planeChartIso_p (k := k) j).hom (𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k)).symm
  have hlhs : ((Scheme.Hom.appTop (𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k) ≫
      Scheme.Hom.appTop (planeChartIso_p (k := k) j).hom).hom) ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀) =
      ((Scheme.Hom.appTop ((planeChartIso_p (k := k) j).hom ≫ 𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k)).hom)
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀) :=
    ConcreteCategory.congr_hom hcomp_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀)
  change (CommRingCat.Hom.hom
      (Scheme.Hom.appTop (𝔸({l : Fin 3 // l ≠ j}; Sp k) ↘ Sp k) ≫
        Scheme.Hom.appTop (planeChartIso_p (k := k) j).hom))
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r₀) = _
  rw [hlhs]
  exact h1'.trans hRHS.symm

private lemma height_eq_zero_of_isMaximal_plane_chart (j : Fin 3)
    (m_pt : PrimeSpectrum (MvPolynomial {l : Fin 3 // l ≠ j} k)) (hm_max : m_pt.asIdeal.IsMaximal) :
    Order.height (planeChartHom_p (k := k) j m_pt) = 0 := by
  let R_j := MvPolynomial {l : Fin 3 // l ≠ j} k
  let Φ_j := planeChartHom_p (k := k) j
  let K_m : Type := R_j ⧸ m_pt.asIdeal
  have hfield : IsField K_m :=
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m_pt.asIdeal).mp hm_max)
  let : Field K_m := hfield.toField
  have hint : ((Ideal.Quotient.mk m_pt.asIdeal).comp MvPolynomial.C).IsIntegral :=
    MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing (Ideal.Quotient.mk m_pt.asIdeal)
      Ideal.Quotient.mk_surjective
  have hft_C : (MvPolynomial.C : k →+* R_j).FiniteType := by
    rw [RingHom.FiniteType]
    let : Algebra k R_j := RingHom.toAlgebra (MvPolynomial.C : k →+* R_j)
    refine ⟨Finset.univ.image (MvPolynomial.X (R := k) (σ := {l : Fin 3 // l ≠ j})), ?_⟩
    rw [eq_top_iff]
    rintro p -
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : MvPolynomial.C c = algebraMap k R_j c := rfl
      rw [hc]; exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | mul_X p l hp =>
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
  have hft : ((Ideal.Quotient.mk m_pt.asIdeal).comp MvPolynomial.C).FiniteType :=
    RingHom.FiniteType.comp (f := MvPolynomial.C) (g := Ideal.Quotient.mk m_pt.asIdeal)
      (RingHom.FiniteType.of_surjective (Ideal.Quotient.mk m_pt.asIdeal) Ideal.Quotient.mk_surjective) hft_C
  have hfin_hom : ((Ideal.Quotient.mk m_pt.asIdeal).comp MvPolynomial.C).Finite :=
    RingHom.IsIntegral.to_finite hint hft
  have hfin_spec : IsFinite (Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk m_pt.asIdeal).comp MvPolynomial.C))) :=
    (IsFinite.SpecMap_iff _).mpr hfin_hom
  have hprop_base : IsProper (Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk m_pt.asIdeal).comp MvPolynomial.C))) :=
    IsProper.instOfIsFinite _
  let ι_m : Sp K_m ⟶ P2p k := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m_pt.asIdeal)) ≫ Φ_j
  have hcomp : ι_m ≫ π2p k = Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk m_pt.asIdeal).comp MvPolynomial.C)) := by
    dsimp only [ι_m, Φ_j, planeChartHom_p, π2p]
    rw [Category.assoc, Category.assoc, PSpace.ofAffine_fst, planeChartIso_p_hom_comp_fst]
    exact (Scheme.Spec.map_comp (CommRingCat.ofHom (Ideal.Quotient.mk m_pt.asIdeal)).op (CommRingCat.ofHom MvPolynomial.C).op).symm
  have : IsProper ι_m := by
    have := IsProjective.isProper (π2p k)
    have hprop : IsProper (ι_m ≫ π2p k) := by rw [hcomp]; exact hprop_base
    exact IsProper.of_comp ι_m (π2p k)
  have hcl_range : IsClosed (Set.range ι_m) := ι_m.isClosedMap.isClosed_range
  have hrange : Set.range ι_m = {Φ_j m_pt} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change Φ_j (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m_pt.asIdeal)) z) = Φ_j m_pt
      congr 1
      apply PrimeSpectrum.ext
      change Ideal.comap (Ideal.Quotient.mk m_pt.asIdeal) z.asIdeal = m_pt.asIdeal
      have hzbot : z.asIdeal = ⊥ := Ideal.eq_bot_of_prime z.asIdeal
      ext a
      simp only [Ideal.mem_comap, hzbot, Ideal.mem_bot]
      exact Ideal.Quotient.eq_zero_iff_mem
    · rintro rfl
      let z_m : Sp K_m := ⟨⊥, inferInstance⟩
      refine ⟨z_m, ?_⟩
      change Φ_j (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m_pt.asIdeal)) z_m) = Φ_j m_pt
      congr 1
      apply PrimeSpectrum.ext
      change Ideal.comap (Ideal.Quotient.mk m_pt.asIdeal) (⊥ : Ideal K_m) = m_pt.asIdeal
      ext a
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      exact Ideal.Quotient.eq_zero_iff_mem
  have hcl : IsClosed ({Φ_j m_pt} : Set (P2p k)) := hrange ▸ hcl_range
  exact Scheme.height_of_isClosed hcl

set_option backward.isDefEq.respectTransparency false in
private lemma height_prime_eq_one_of_plane_chart (j : Fin 3)
    (w_j : Sp (MvPolynomial {l : Fin 3 // l ≠ j} k))
    (hw_j : Order.height (planeChartHom_p (k := k) j w_j) = 1) :
    w_j.asIdeal ≠ ⊥ ∧ w_j.asIdeal.height = 1 := by
  let R_j := MvPolynomial {l : Fin 3 // l ≠ j} k
  let Φ_j := planeChartHom_p (k := k) j
  have hΦ_lt : ∀ {a b : Sp R_j}, a < b → Φ_j a < Φ_j b := fun {a b} hab => by
    have h1 : b ⤳ a ∧ ¬ a ⤳ b := by
      rw [← Scheme.le_iff_specializes, ← Scheme.le_iff_specializes]
      exact lt_iff_le_not_ge.mp hab
    refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr (h1.1.map Φ_j.continuous), fun hle => ?_⟩
    exact h1.2 (Φ_j.isOpenEmbedding.isEmbedding.specializes_iff.mp (Scheme.le_iff_specializes.mp hle))
  have hnot_max : ¬ w_j.asIdeal.IsMaximal := by
    intro hwm
    have hht0 := height_eq_zero_of_isMaximal_plane_chart (k := k) j w_j hwm
    rw [hw_j] at hht0
    exact one_ne_zero hht0
  have hΦ_ht_ge : ∀ (z : Sp R_j) (c : LTSeries (P2p k)), c.last ≤ Φ_j z → (c.length : WithTop ℕ) ≤ Order.height (Φ_j z) :=
    fun z c hle => le_iSup₂_of_le c hle le_rfl
  let η_j : Sp R_j := ⟨⊥, inferInstance⟩
  have hΦ_gen : Φ_j η_j = genericPoint (P2p k) := by
    have hopen : IsOpen (Φ_j.opensRange : Set (P2p k)) := Φ_j.isOpenEmbedding.isOpen_range
    have hmem : genericPoint (P2p k) ∈ (Φ_j.opensRange : Set (P2p k)) := by
      by_contra hnot
      have hsub : closure ({genericPoint (P2p k)} : Set (P2p k)) ⊆ (Φ_j.opensRange : Set (P2p k))ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr hnot) hopen.isClosed_compl
      rw [genericPoint_spec] at hsub
      exact hsub (Set.mem_univ (Φ_j η_j)) (Set.mem_range_self η_j)
    obtain ⟨z, hz⟩ : genericPoint (P2p k) ∈ Set.range Φ_j := hmem
    have hsp : Φ_j z ⤳ Φ_j η_j := by
      rw [hz]; exact (genericPoint_spec (P2p k)).specializes (Set.mem_univ (Φ_j η_j))
    have hsp' : z ⤳ η_j := Φ_j.isOpenEmbedding.isEmbedding.specializes_iff.mp hsp
    have hηz : η_j ⤳ z := (PrimeSpectrum.le_iff_specializes η_j z).mp bot_le
    exact (congrArg Φ_j (Specializes.antisymm hsp' hηz).eq.symm).trans hz
  have hw_ne_bot : w_j.asIdeal ≠ ⊥ := by
    intro hbot
    have hw_eq : w_j = η_j := PrimeSpectrum.ext hbot
    have hcard : 1 < Fintype.card {l : Fin 3 // l ≠ j} := by simp
    obtain ⟨l₀, l₁, hl₀₁⟩ := Fintype.one_lt_card_iff.mp hcard
    have hX0_irr : Irreducible (MvPolynomial.X (R := k) l₀) := by
      refine ⟨fun hu => ?_, fun a b hab => ?_⟩
      · obtain ⟨v, hv⟩ := hu
        have hvm : v.val * v⁻¹.val = 1 := v.mul_inv
        have hv0 : v.val ≠ 0 := fun h => by rw [h, zero_mul] at hvm; exact one_ne_zero hvm.symm
        have hvi0 : v⁻¹.val ≠ 0 := fun h => by rw [h, mul_zero] at hvm; exact one_ne_zero hvm.symm
        have h1' : (v.val * v⁻¹.val).totalDegree = 0 := by rw [hvm]; simp
        rw [MvPolynomial.totalDegree_mul_of_isDomain hv0 hvi0] at h1'
        have hvd : v.val.totalDegree = 0 := by omega
        have hv1 : v.val.totalDegree = 1 := by rw [hv]; exact MvPolynomial.totalDegree_X l₀
        omega
      · have h1 : (a * b).totalDegree = 1 := by rw [← hab]; exact MvPolynomial.totalDegree_X l₀
        have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact MvPolynomial.X_ne_zero l₀ hab
        have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact MvPolynomial.X_ne_zero l₀ hab
        rw [MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0] at h1
        rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
        · left; exact isUnit_of_totalDegree_eq_zero_plane (k := k) ha0 ha
        · right; exact isUnit_of_totalDegree_eq_zero_plane (k := k) hb0 hb
    let P₁ : Ideal R_j := Ideal.span {MvPolynomial.X (R := k) l₀}
    have hP₁_prime : P₁.IsPrime := (Ideal.span_singleton_prime hX0_irr.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hX0_irr)
    let ev : R_j →+* k := MvPolynomial.eval₂Hom (RingHom.id k) (fun _ => 0)
    have hev_C : ∀ c : k, ev (MvPolynomial.C c) = c := fun c => MvPolynomial.eval₂_C _ _ _
    have hev_X : ∀ l : {l : Fin 3 // l ≠ j}, ev (MvPolynomial.X l) = 0 := fun l => MvPolynomial.eval₂_X _ _ _
    have hev_surj : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, hev_C c⟩
    have hP₂_max : (RingHom.ker ev).IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      exact (RingHom.quotientKerEquivOfSurjective hev_surj).toMulEquiv.isField (Field.toIsField k)
    let p₁ : Sp R_j := ⟨P₁, hP₁_prime⟩
    let p₂ : Sp R_j := ⟨RingHom.ker ev, hP₂_max.isPrime⟩
    have hp₁₀ : p₁ < η_j := by
      rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes]
      have hηp1 : η_j ⤳ p₁ := (PrimeSpectrum.le_iff_specializes η_j p₁).mp bot_le
      refine ⟨hηp1, fun hsp => ?_⟩
      have heq : η_j = p₁ := (Specializes.antisymm hsp hηp1).eq.symm
      have hmem : MvPolynomial.X (R := k) l₀ ∈ η_j.asIdeal := by
        rw [heq]; exact Ideal.subset_span (Set.mem_singleton _)
      exact MvPolynomial.X_ne_zero l₀ (Ideal.mem_bot.mp hmem)
    have hp₂₁ : p₂ < p₁ := by
      rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes]
      have hP₁_le : P₁ ≤ RingHom.ker ev := by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hev_X]
      have hsp12 : p₁ ⤳ p₂ := (PrimeSpectrum.le_iff_specializes p₁ p₂).mp
        ((PrimeSpectrum.asIdeal_le_asIdeal p₁ p₂).mp hP₁_le)
      refine ⟨hsp12, fun hsp => ?_⟩
      have hP₂_le : RingHom.ker ev ≤ P₁ :=
        (PrimeSpectrum.asIdeal_le_asIdeal p₂ p₁).mpr ((PrimeSpectrum.le_iff_specializes p₂ p₁).mpr hsp)
      have hX1_mem : MvPolynomial.X (R := k) l₁ ∈ P₁ := hP₂_le (RingHom.mem_ker.mpr (hev_X l₁))
      rw [Ideal.mem_span_singleton] at hX1_mem
      obtain ⟨q, hq⟩ := hX1_mem
      have hc := congrArg (fun g : MvPolynomial {l : Fin 3 // l ≠ j} k => g.coeff (Finsupp.single l₁ 1)) hq
      have hL : (MvPolynomial.X (R := k) l₁).coeff (Finsupp.single l₁ 1) = 1 := by simp
      have hR : (MvPolynomial.X (R := k) l₀ * q).coeff (Finsupp.single l₁ 1) = 0 := by
        simp only [MvPolynomial.coeff_X_mul']
        simp [hl₀₁]
      exact one_ne_zero (hL.symm.trans (hc.trans hR))
    let c2 : LTSeries (P2p k) :=
      RelSeries.mk (length := 2) ![Φ_j p₂, Φ_j p₁, Φ_j η_j] (fun i => by
        fin_cases i
        · exact hΦ_lt hp₂₁
        · exact hΦ_lt hp₁₀)
    have h2le : (2 : ℕ∞) ≤ Order.height (Φ_j w_j) := by
      have h1 : (2 : ℕ∞) ≤ Order.height (Φ_j η_j) := hΦ_ht_ge η_j c2 le_rfl
      have hΦw : Φ_j w_j = Φ_j η_j := congrArg Φ_j hw_eq
      simpa only [hΦw, hΦ_gen] using h1
    rw [hw_j] at h2le
    exact not_le_of_gt (by decide : (1 : ℕ∞) < 2) h2le
  have hge1 : 1 ≤ w_j.asIdeal.height := by
    let w_j' : PrimeSpectrum R_j := w_j
    have h0w : (⟨⊥, inferInstance⟩ : PrimeSpectrum R_j) < w_j' :=
      lt_of_le_of_ne bot_le (fun h => hw_ne_bot (congrArg PrimeSpectrum.asIdeal h).symm)
    let c : LTSeries (PrimeSpectrum R_j) :=
      RelSeries.mk (length := 1) ![⟨⊥, inferInstance⟩, w_j'] (fun i => by
        fin_cases i; exact h0w)
    have hht : (1 : ℕ∞) ≤ Order.height w_j' :=
      le_iSup₂_of_le c (show c.last ≤ w_j' from le_rfl) (by change (1 : ℕ∞) ≤ (1 : ℕ); exact le_rfl)
    have heq_ht : (w_j'.asIdeal.height : ℕ∞) = Order.height w_j' :=
      PrimeSpectrum.height_eq_orderHeight w_j'
    rw [← heq_ht] at hht
    exact_mod_cast hht
  have hht_le1 : w_j.asIdeal.height ≤ 1 := by
    let w_j' : PrimeSpectrum R_j := w_j
    have heq_ht : (w_j.asIdeal.height : ℕ∞) = Order.height w_j' :=
      PrimeSpectrum.height_eq_orderHeight w_j'
    change (w_j.asIdeal.height : ℕ∞) ≤ (1 : ℕ∞)
    rw [heq_ht, Order.height]
    refine iSup₂_le fun c hc_last => ?_
    by_contra hgt
    have hlen2 : 2 ≤ c.length := by
      have : (1 : ℕ∞) < (c.length : ℕ∞) := by simpa using hgt
      have : 1 < c.length := by exact_mod_cast this
      omega
    obtain ⟨m, hm_max, hwm_le⟩ := Ideal.exists_le_maximal w_j.asIdeal w_j.isPrime.ne_top
    let m_pt : PrimeSpectrum R_j := ⟨m, hm_max.isPrime⟩
    let mkSp : PrimeSpectrum R_j → Sp R_j := fun p => ⟨p.asIdeal, p.isPrime⟩
    have hsp_lt : ∀ {a b : PrimeSpectrum R_j}, a.asIdeal < b.asIdeal → mkSp b < mkSp a := fun {a b} hab => by
      have h1 : mkSp b ≤ mkSp a := by
        rw [Scheme.le_iff_specializes]
        exact (PrimeSpectrum.le_iff_specializes a b).mp (show a.asIdeal ≤ b.asIdeal from hab.le)
      refine lt_iff_le_not_ge.mpr ⟨h1, fun hle => ?_⟩
      exact (not_le_of_gt hab) ((PrimeSpectrum.asIdeal_le_asIdeal b a).mp
        ((PrimeSpectrum.le_iff_specializes b a).mpr (Scheme.le_iff_specializes.mp hle)))
    have h01_lt : c 0 < c 1 := by
      have h : c.toFun (⟨0, by omega⟩ : Fin c.length).castSucc < c.toFun (⟨0, by omega⟩ : Fin c.length).succ :=
        c.step ⟨0, by omega⟩
      have h0 : (0 : Fin (c.length + 1)) = (⟨0, by omega⟩ : Fin c.length).castSucc := by ext; simp
      have h1 : (1 : Fin (c.length + 1)) = (⟨0, by omega⟩ : Fin c.length).succ := by
        ext; simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ (by omega : 0 < c.length))]
      exact h0 ▸ h1 ▸ h
    have h12_lt : c 1 < c 2 := by
      have h : c.toFun (⟨1, by omega⟩ : Fin c.length).castSucc < c.toFun (⟨1, by omega⟩ : Fin c.length).succ :=
        c.step ⟨1, by omega⟩
      have h1 : (1 : Fin (c.length + 1)) = (⟨1, by omega⟩ : Fin c.length).castSucc := by
        ext; simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ (by omega : 0 < c.length))]
      have h2 : (2 : Fin (c.length + 1)) = (⟨1, by omega⟩ : Fin c.length).succ := by
        ext; simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ (by omega : 1 < c.length))]
      exact h1 ▸ h2 ▸ h
    have h01 : (c 0).asIdeal < (c 1).asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal (c 0) (c 1)).mpr h01_lt
    have h12 : (c 1).asIdeal < (c 2).asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal (c 1) (c 2)).mpr h12_lt
    have h2lt : 2 < c.length + 1 := Nat.lt_succ_of_le hlen2
    have hc2w : c 2 ≤ w_j' := by
      have hchain : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < c.length + 1), c ⟨a, lt_of_le_of_lt hab hb⟩ ≤ c ⟨b, hb⟩ := by
        intro a b hab hb
        induction hab with
        | refl => exact le_rfl
        | @step k hk ih =>
          refine (ih (by omega)).trans ?_
          exact (c.step (⟨k, by omega⟩ : Fin c.length)).le
      have hstep2 : c ⟨2, h2lt⟩ ≤ w_j' :=
        (hchain 2 c.length hlen2 (Nat.lt_succ_self c.length)).trans hc_last
      have hc2_eq : c 2 = c ⟨2, h2lt⟩ := by
        change c.toFun ⟨2 % (c.length + 1), _⟩ = c.toFun ⟨2, h2lt⟩
        congr 1; ext; exact Nat.mod_eq_of_lt h2lt
      exact hc2_eq.le.trans hstep2
    have hwm_lt_m : w_j.asIdeal < m := lt_of_le_of_ne hwm_le (fun h => hnot_max (h ▸ hm_max))
    let p_m : Sp R_j := mkSp m_pt
    let p_w : Sp R_j := mkSp w_j'
    let p_2 : Sp R_j := mkSp (c 2)
    let p_1 : Sp R_j := mkSp (c 1)
    let p_0 : Sp R_j := mkSp (c 0)
    let p_g : Sp R_j := ⟨⊥, inferInstance⟩
    have hlt_mw : p_m < p_w := hsp_lt hwm_lt_m
    have hlt_21 : p_2 < p_1 := hsp_lt h12
    have hlt_10 : p_1 < p_0 := hsp_lt h01
    have hlt_w2 : p_w ≤ p_2 := by
      rw [Scheme.le_iff_specializes]
      exact (PrimeSpectrum.le_iff_specializes (c 2) w_j').mp (show (c 2).asIdeal ≤ w_j.asIdeal from hc2w)
    have hlt_w1 : p_w < p_1 := lt_of_le_of_lt hlt_w2 hlt_21
    by_cases hc0 : (c 0).asIdeal = ⊥
    · have hΦ_p0_gen : Φ_j p_0 = genericPoint (P2p k) := by
        rw [← hΦ_gen]; exact congrArg Φ_j (PrimeSpectrum.ext hc0)
      let f3 : Fin 4 → P2p k := ![Φ_j p_m, Φ_j p_w, Φ_j p_1, genericPoint (P2p k)]
      let c3 : LTSeries (P2p k) :=
        RelSeries.mk (length := 3) f3
          (fun i => by
            fin_cases i
            · exact hΦ_lt hlt_mw
            · show Φ_j p_w < Φ_j p_1
              exact hΦ_lt hlt_w1
            · show Φ_j p_1 < genericPoint (P2p k)
              rw [← hΦ_p0_gen]; exact hΦ_lt hlt_10)
      have hc3_last : c3.last ≤ genericPoint (P2p k) := le_rfl
      have h1 : (c3.length : ℕ∞) ≤ Order.height (genericPoint (P2p k)) :=
        le_iSup₂_of_le (f := fun c _ => (c.length : ℕ∞)) c3 hc3_last le_rfl
      have h3le : ((3 : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim (P2p k) := by
        rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
        exact (WithBot.coe_le_coe.mpr (h1 : (3 : ℕ∞) ≤ Order.height (genericPoint (P2p k)))).trans
          (le_iSup (fun x : P2p k => (Order.height x : WithBot ℕ∞)) (genericPoint (P2p k)))
      rw [plane2p_dim k] at h3le
      exact not_le_of_gt (WithBot.coe_lt_coe.mpr (by decide : (2 : ℕ∞) < 3)) h3le
    · have hc0_ne : (c 0).asIdeal ≠ ⊥ := hc0
      let bot_pt : PrimeSpectrum R_j := ⟨⊥, inferInstance⟩
      have hlt_0g : p_0 < p_g :=
        hsp_lt (show bot_pt.asIdeal < (c 0).asIdeal from lt_of_le_of_ne bot_le (fun h => hc0_ne h.symm))
      let f4 : Fin 5 → P2p k := ![Φ_j p_m, Φ_j p_w, Φ_j p_1, Φ_j p_0, genericPoint (P2p k)]
      let c4 : LTSeries (P2p k) :=
        RelSeries.mk (length := 4) f4
          (fun i => by
            fin_cases i
            · exact hΦ_lt hlt_mw
            · show Φ_j p_w < Φ_j p_1
              exact hΦ_lt hlt_w1
            · show Φ_j p_1 < Φ_j p_0
              exact hΦ_lt hlt_10
            · show Φ_j p_0 < genericPoint (P2p k)
              rw [← hΦ_gen]; exact hΦ_lt hlt_0g)
      have hc4_last : c4.last ≤ genericPoint (P2p k) := le_rfl
      have h4le : ((4 : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim (P2p k) := by
        have h1 : (c4.length : ℕ∞) ≤ Order.height (genericPoint (P2p k)) :=
          le_iSup₂_of_le (f := fun c _ => (c.length : ℕ∞)) c4 hc4_last le_rfl
        rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
        exact (WithBot.coe_le_coe.mpr (h1 : (4 : ℕ∞) ≤ Order.height (genericPoint (P2p k)))).trans
          (le_iSup (fun x : P2p k => (Order.height x : WithBot ℕ∞)) (genericPoint (P2p k)))
      rw [plane2p_dim k] at h4le
      exact not_le_of_gt (WithBot.coe_lt_coe.mpr (by decide : (2 : ℕ∞) < 4)) h4le
  exact ⟨hw_ne_bot, le_antisymm hht_le1 hge1⟩

private lemma exists_irreducible_of_height_one_plane (i : Fin 3)
    (P : Ideal (MvPolynomial {j : Fin 3 // j ≠ i} k)) [hPprime : P.IsPrime]
    (hP : P.height = 1) :
    ∃ f : MvPolynomial {j : Fin 3 // j ≠ i} k, Irreducible f ∧ 1 ≤ f.totalDegree ∧
      P = Ideal.span {f} := by
  let R := MvPolynomial {j : Fin 3 // j ≠ i} k
  have hbot_height : (⊥ : Ideal R).height = 0 := Ideal.height_bot
  have hspan_height_ge1 : ∀ {Q : Ideal R} [Q.IsPrime], Q ≠ ⊥ → 1 ≤ Q.height := fun {Q} hQ hne => by
    have h0 : Order.height (⟨⊥, inferInstance⟩ : PrimeSpectrum R) = 0 :=
      (PrimeSpectrum.height_eq_orderHeight ⟨⊥, inferInstance⟩).symm.trans (by exact_mod_cast hbot_height)
    have hle : (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ≤ ⟨Q, hQ⟩ := fun _ hx => bot_le (a := Q) hx
    have hlt : (⟨⊥, inferInstance⟩ : PrimeSpectrum R) < ⟨Q, hQ⟩ :=
      lt_of_le_of_ne hle (fun h => hne (congrArg PrimeSpectrum.asIdeal h.symm))
    have htop : Order.height (⟨⊥, inferInstance⟩ : PrimeSpectrum R) < (⊤ : ℕ∞) := by
      rw [h0]; decide
    have hmono : Order.height (⟨⊥, inferInstance⟩ : PrimeSpectrum R) <
        Order.height (⟨Q, hQ⟩ : PrimeSpectrum R) :=
      Order.height_strictMono hlt htop
    rw [h0, ← PrimeSpectrum.height_eq_orderHeight ⟨Q, hQ⟩] at hmono
    exact Order.one_le_iff_pos.mpr hmono
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot; rw [hbot, hbot_height] at hP; exact one_ne_zero hP.symm
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne_bot
  have hna : ¬ IsUnit a := fun hu => hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P haP hu)
  obtain ⟨l, hl_irr, hl_assoc⟩ := WfDvdMonoid.exists_factors a ha0
  have hl_prod_mem : l.prod ∈ P := by
    obtain ⟨u, hu⟩ := hl_assoc
    have hmul : l.prod * (u : R) ∈ P := hu.symm ▸ haP
    exact (hPprime.mem_or_mem hmul).resolve_right (fun huP => hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P huP u.isUnit))
  have hmult_ex : ∀ (m : Multiset R), (∀ p ∈ m, Irreducible p) → m.prod ∈ P → m ≠ 0 →
      ∃ p ∈ m, p ∈ P := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => intro _ hne; exact (hne rfl).elim
    | cons p m ih =>
      intro hmem hne
      rw [Multiset.prod_cons] at hmem
      rcases hPprime.mem_or_mem hmem with hpP | hmP
      · exact ⟨p, Multiset.mem_cons_self p m, hpP⟩
      · have hm_ne : m ≠ 0 := by
          intro hm0; rw [hm0, Multiset.prod_zero] at hmP
          exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P hmP isUnit_one)
        obtain ⟨q, hqm, hqP⟩ := ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr)) hmP hm_ne
        exact ⟨q, Multiset.mem_cons_of_mem hqm, hqP⟩
  have hl_ne : l ≠ 0 := by
    intro hl0; rw [hl0, Multiset.prod_zero] at hl_prod_mem
    exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P hl_prod_mem isUnit_one)
  obtain ⟨f, hfl, hfP⟩ := hmult_ex l hl_irr hl_prod_mem hl_ne
  have hf_irr : Irreducible f := hl_irr f hfl
  have hf_ne0 : f ≠ 0 := hf_irr.ne_zero
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
  have hspan_prime : (Ideal.span ({f} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime hf_ne0).mpr hf_prime
  have hspan_ne_bot : Ideal.span ({f} : Set R) ≠ ⊥ := by
    intro hbot
    have hmem : f ∈ (⊥ : Ideal R) := hbot ▸ Ideal.subset_span (Set.mem_singleton f)
    exact hf_ne0 (Ideal.mem_bot.mp hmem)
  have hspan_height : 1 ≤ (Ideal.span ({f} : Set R)).height := hspan_height_ge1 hspan_ne_bot
  have hspan_le_P : Ideal.span ({f} : Set R) ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hfP
  have hspan_eq_P : Ideal.span ({f} : Set R) = P := by
    by_contra hne
    have hlt : (⟨Ideal.span ({f} : Set R), hspan_prime⟩ : PrimeSpectrum R) < ⟨P, hPprime⟩ :=
      lt_of_le_of_ne hspan_le_P (fun h => hne (congrArg PrimeSpectrum.asIdeal h))
    have htop : Order.height (⟨Ideal.span ({f} : Set R), hspan_prime⟩ : PrimeSpectrum R) < (⊤ : ℕ∞) := by
      rw [← PrimeSpectrum.height_eq_orderHeight ⟨Ideal.span ({f} : Set R), hspan_prime⟩]
      have hle : (Ideal.span ({f} : Set R)).height ≤ P.height := Ideal.height_mono hspan_le_P
      exact lt_of_le_of_lt hle (by rw [hP]; decide)
    have hht_lt : Order.height (⟨Ideal.span ({f} : Set R), hspan_prime⟩ : PrimeSpectrum R) <
        Order.height (⟨P, hPprime⟩ : PrimeSpectrum R) :=
      Order.height_strictMono hlt htop
    rw [← PrimeSpectrum.height_eq_orderHeight ⟨Ideal.span ({f} : Set R), hspan_prime⟩,
      ← PrimeSpectrum.height_eq_orderHeight ⟨P, hPprime⟩] at hht_lt
    rw [hP] at hht_lt
    exact not_lt_of_ge hspan_height hht_lt
  have hdeg_pos : 1 ≤ f.totalDegree := by
    by_contra hlt
    have hd0 : f.totalDegree = 0 := by omega
    exact hf_irr.not_isUnit (isUnit_of_totalDegree_eq_zero_plane (k := k) hf_ne0 hd0)
  exact ⟨f, hf_irr, hdeg_pos, hspan_eq_P.symm⟩

private lemma raw_eq_zero_of_eq_zero_genericPoint {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {L : X.Line} {s : X.Raw} (hs : L.Reg s) (h0 : s (genericPoint X) = 0) (z : X) : s z = 0 := by
  obtain ⟨u, hu⟩ := L.exists_frame z
  let u0 : X.Raw := fun y => u.val y
  let u1 : X.Raw := fun y => (u⁻¹).val y
  obtain ⟨V, hzV, tV, htV⟩ := X.regAt_𝒪.mp (hu.frame_iff.mp (hs z))
  obtain ⟨_, ⟨(W' : X.Opens), hW'_aff, rfl⟩, hzW', hW'V⟩ :=
    (AlgebraicGeometry.Scheme.isBasis_affineOpens (X := X)).exists_subset_of_mem_open hzV V.isOpen
  have : Nonempty W' := ⟨⟨z, hzW'⟩⟩
  have : IsDomain Γ(X, W') := inferInstance
  have hW'_aff' : IsAffineOpen W' := hW'_aff
  have : IsOpenImmersion hW'_aff'.fromSpec := inferInstance
  let RW := Γ(X, W')
  let tW' : RW := (X.presheaf.map (homOfLE hW'V).op).hom tV
  let P₀ : Sp RW := ⟨⊥, inferInstance⟩
  have : IsLocalization.AtPrime ((Sp RW).Os P₀) P₀.asIdeal := Sp.isLocalization_ptOs (R := RW) P₀
  let y : X := hW'_aff'.fromSpec P₀
  have hyW' : y ∈ W' := by rw [← hW'_aff'.opensRange_fromSpec]; exact ⟨P₀, rfl⟩
  have hyV : y ∈ V := hW'V hyW'
  have hy_gen : y = genericPoint X := by
    have hcl_P₀ : closure ({P₀} : Set (Sp RW)) = Set.univ := by
      let P₀' : PrimeSpectrum RW := ⟨⊥, inferInstance⟩
      change closure ({P₀'} : Set (PrimeSpectrum RW)) = Set.univ
      rw [PrimeSpectrum.closure_singleton (R := RW) P₀']
      ext Q; simp [P₀']
    have hpre_y : hW'_aff'.fromSpec ⁻¹' ({y} : Set X) = ({P₀} : Set (Sp RW)) := by
      have hy_eq : ({y} : Set X) = hW'_aff'.fromSpec '' ({P₀} : Set (Sp RW)) := by ext a; simp [y]
      rw [hy_eq]; exact Set.preimage_image_eq {P₀} hW'_aff'.fromSpec.isOpenEmbedding.injective
    have hcl_pre := IsOpenMap.preimage_closure_eq_closure_preimage
      hW'_aff'.fromSpec.isOpenEmbedding.isOpenMap hW'_aff'.fromSpec.continuous ({y} : Set X)
    rw [hpre_y, hcl_P₀] at hcl_pre
    have hgenW' : genericPoint X ∈ W' := by
      by_contra hnot
      have hsub : Set.univ ⊆ (W' : Set X)ᶜ := by
        rw [← genericPoint_spec X]
        exact closure_minimal (Set.singleton_subset_iff.mpr hnot) W'.isOpen.isClosed_compl
      exact hsub (Set.mem_univ z) hzW'
    have hgen_range : genericPoint X ∈ hW'_aff'.fromSpec.opensRange := by
      rw [hW'_aff'.opensRange_fromSpec]; exact hgenW'
    obtain ⟨Q, hQ⟩ := hgen_range
    have hQcl : Q ∈ hW'_aff'.fromSpec ⁻¹' closure ({y} : Set X) := by rw [hcl_pre]; trivial
    have hsp1 : y ⤳ genericPoint X :=
      (specializes_iff_mem_closure (x := y) (y := genericPoint X)).mpr (by rw [← hQ]; exact hQcl)
    have hsp2 : genericPoint X ⤳ y :=
      (specializes_iff_mem_closure (x := genericPoint X) (y := y)).mpr
        ((genericPoint_spec X).symm ▸ Set.mem_univ y)
    exact (Specializes.antisymm hsp1 hsp2).eq
  have htW'_zero : tW' = 0 := by
    have hgerm_y : X.germOs W' y hyW' tW' = 0 := by
      have hres := X.germOs_res (homOfLE hW'V) y hyW' tV
      have hty : u1 y * s y = X.germOs V y hyV tV := htV y hyV
      change X.germOs W' y hyW' ((X.presheaf.map (homOfLE hW'V).op).hom tV) = 0
      rw [show X.germOs W' y hyW' ((X.presheaf.map (homOfLE hW'V).op).hom tV) = X.germOs V y hyV tV from hres, ← hty]
      have hsy : s y = 0 := by rw [hy_gen]; exact h0
      rw [hsy, mul_zero]
    have hφ_eq : hW'_aff'.fromSpec.mapOs P₀ (X.germOs W' y hyW' tW') =
        algebraMap RW ((Sp RW).Os P₀) tW' := by
      rw [Scheme.Hom.mapOs_germOs, hW'_aff'.fromSpec_app_self, ConcreteCategory.comp_apply]
      have hpreW : hW'_aff'.fromSpec ⁻¹ᵁ W' = ⊤ := top_le_iff.mp fun Q _ =>
        show hW'_aff'.fromSpec Q ∈ W' by
          have hQ : hW'_aff.fromSpec Q ∈ Set.range hW'_aff'.fromSpec := ⟨Q, rfl⟩
          rwa [IsAffineOpen.range_fromSpec hW'_aff'] at hQ
      have hres := (Sp RW).germOs_res (eqToHom hpreW) P₀ hyW' ((Scheme.ΓSpecIso RW).inv tW')
      change ((Sp RW).germOs (hW'_aff.fromSpec ⁻¹ᵁ W') P₀ hyW')
        (((Sp RW).presheaf.map (eqToHom hpreW).op).hom ((Scheme.ΓSpecIso RW).inv tW')) = _
      rw [hres]
      change ((Sp RW).germOs ⊤ P₀ trivial) (Sp.global tW') = algebraMap RW ((Sp RW).Os P₀) tW'
      rw [← Sp.raw_eq_germ tW' P₀]; rfl
    have halg0 : algebraMap RW ((Sp RW).Os P₀) tW' = 0 := by rw [← hφ_eq, hgerm_y, map_zero]
    by_contra hne
    have hmem : tW' ∉ P₀.asIdeal := fun hm => hne (Ideal.mem_bot.mp hm)
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff ((Sp RW).Os P₀) P₀.asIdeal tW').mpr hmem).ne_zero halg0
  have ht_z : X.germOs W' z hzW' tW' = 0 := by rw [htW'_zero, map_zero]
  have hres_z := X.germOs_res (homOfLE hW'V) z hzW' tV
  have htz : u1 z * s z = X.germOs V z (hW'V hzW') tV := htV z (hW'V hzW')
  change X.germOs W' z hzW' ((X.presheaf.map (homOfLE hW'V).op).hom tV) = 0 at ht_z
  rw [show X.germOs W' z hzW' ((X.presheaf.map (homOfLE hW'V).op).hom tV) = X.germOs V z (hW'V hzW') tV from hres_z, ← htz] at ht_z
  have hu_ne0 : u1 z ≠ 0 := fun hu0 => by
    have h1 : u1 z * u0 z = 1 := congrFun u.inv_mul z
    rw [hu0, zero_mul] at h1; exact one_ne_zero h1.symm
  exact (mul_eq_zero.mp ht_z).resolve_left hu_ne0

private lemma ker_stalk_eq_span_of_plane_chart {w : P2p k}
    {i : Fin 3} {w_i y : Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)}
    (hw_i : planeChartHom_p (k := k) i w_i = w)
    (hyL : planeChartHom_p (k := k) i y ∈ closure ({w} : Set (P2p k)))
    {g : MvPolynomial {l : Fin 3 // l ≠ i} k}
    (hP_eq : w_i.asIdeal = Ideal.span {g})
    (hker_gen : ∀ (z : locus w) (hz : incl w z ∈ PSpace.relChart (Sp k) i)
      (_hz_eq : incl w z = planeChartHom_p (k := k) i y) (r : MvPolynomial {l : Fin 3 // l ≠ i} k),
      (incl w).mapOs z ((P2p k).germOs (PSpace.relChart (Sp k) i) (incl w z) hz
        (PSpace.relChartSpecEquiv (CommRingCat.of k) i r)) = 0 ↔
      r ∈ w_i.asIdeal) :
    (incl w).ker.stalk (planeChartHom_p (k := k) i y) =
      Ideal.span {(RingEquiv.ofBijective ((planeChartHom_p (k := k) i).mapOs y)
        ((planeChartHom_p (k := k) i).bijective_mapOs y)).symm (Sp.raw g y)} := by
  let R_i := MvPolynomial {l : Fin 3 // l ≠ i} k
  let Φ_i := planeChartHom_p (k := k) i
  let e_y : (P2p k).Os (Φ_i y) ≃+* (Sp R_i).Os y :=
    RingEquiv.ofBijective (Φ_i.mapOs y) (Φ_i.bijective_mapOs y)
  let z : locus w := Classical.choose (show Φ_i y ∈ Set.range (incl w) from (locus_range w).symm ▸ hyL)
  have hz_eq : incl w z = Φ_i y := Classical.choose_spec (show Φ_i y ∈ Set.range (incl w) from (locus_range w).symm ▸ hyL)
  have hz_chart : incl w z ∈ PSpace.relChart (Sp k) i := by
    rw [hz_eq]; exact planeChartHom_p_opensRange (k := k) i ▸ Set.mem_range_self y
  let e_z : (P2p k).Os (incl w z) ≃+* (Sp R_i).Os y :=
    (osEquivOfEq hz_eq).trans e_y
  have hraw_pull : ∀ r : R_i,
      (P2p k).germOs (PSpace.relChart (Sp k) i) (incl w z) hz_chart
        (PSpace.relChartSpecEquiv (CommRingCat.of k) i r) = e_z.symm (Sp.raw r y) := fun r => by
    apply e_z.injective
    rw [e_z.apply_symm_apply]
    have h1 := planeChartHom_p_mapOs_relChartSpecEquiv (k := k) i r y
    have h2 : (P2p k).germOs (PSpace.relChart (Sp k) i) (Φ_i y)
        (planeChartHom_p_opensRange (k := k) i ▸ Set.mem_range_self y)
        (PSpace.relChartSpecEquiv (CommRingCat.of k) i r) =
        osEquivOfEq hz_eq ((P2p k).germOs (PSpace.relChart (Sp k) i) (incl w z) hz_chart
          (PSpace.relChartSpecEquiv (CommRingCat.of k) i r)) := by
      have aux : ∀ {a b : P2p k} (hab : a = b) (ha : a ∈ PSpace.relChart (Sp k) i) (hb : b ∈ PSpace.relChart (Sp k) i),
          (P2p k).germOs (PSpace.relChart (Sp k) i) b hb (PSpace.relChartSpecEquiv (CommRingCat.of k) i r) =
          osEquivOfEq hab ((P2p k).germOs (PSpace.relChart (Sp k) i) a ha (PSpace.relChartSpecEquiv (CommRingCat.of k) i r)) := by
        intro a b hab; subst hab; intro ha hb; rfl
      exact aux hz_eq _ _
    change e_y (osEquivOfEq hz_eq ((P2p k).germOs (PSpace.relChart (Sp k) i) (incl w z) hz_chart
      (PSpace.relChartSpecEquiv (CommRingCat.of k) i r))) = Sp.raw r y
    rw [← h2]
    exact h1
  have hy_g : g ∈ y.asIdeal := by
    have hsp : Φ_i y ∈ closure ({w} : Set (P2p k)) ↔ w_i ⤳ y := by
      rw [← specializes_iff_mem_closure, ← hw_i, Φ_i.isOpenEmbedding.isEmbedding.specializes_iff]
    have hsp2 : w_i ⤳ y ↔ w_i.asIdeal ≤ y.asIdeal :=
      (PrimeSpectrum.le_iff_specializes (w_i : PrimeSpectrum R_i) (y : PrimeSpectrum R_i)).symm.trans
        (PrimeSpectrum.asIdeal_le_asIdeal (w_i : PrimeSpectrum R_i) (y : PrimeSpectrum R_i))
    exact (hP_eq ▸ Ideal.span_singleton_le_iff_mem (I := y.asIdeal)).mp ((hsp.trans hsp2).mp hyL)
  have hwi_le_y : w_i.asIdeal ≤ y.asIdeal := fun r hr => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp (hP_eq.symm ▸ hr)
    exact y.asIdeal.mul_mem_right q hy_g
  let Q : Ideal ((Sp R_i).Os y) := Ideal.map e_y.toRingHom ((incl w).ker.stalk (Φ_i y))
  have hQ_eq : Q = Ideal.span {Sp.raw g y} := by
    apply le_antisymm
    · intro a ha
      dsimp only [Q] at ha
      rw [Ideal.mem_map_iff_of_surjective e_y.toRingHom e_y.surjective] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      let a' : (P2p k).Os (incl w z) := (osEquivOfEq hz_eq).symm a₀
      have ha' : a' ∈ (incl w).ker.stalk (incl w z) := by
        have aux : ∀ {a b : P2p k} (hab : a = b) (u : (P2p k).Os b),
            u ∈ (incl w).ker.stalk b → (osEquivOfEq hab).symm u ∈ (incl w).ker.stalk a := by
          intro a b hab; subst hab; intro u hu; exact hu
        exact aux hz_eq a₀ ha₀
      have heza : e_z a' = e_y a₀ := e_y.congr_arg ((osEquivOfEq hz_eq).apply_symm_apply a₀)
      obtain ⟨⟨r, s⟩, hrsa⟩ := IsLocalization.surj y.asIdeal.primeCompl (e_z a')
      have hmk_eq : IsLocalization.mk' ((Sp R_i).Os y) r s = e_y a₀ := by
        obtain ⟨us, hus⟩ := (IsLocalization.AtPrime.isUnit_to_map_iff ((Sp R_i).Os y) y.asIdeal (s : R_i)).mpr s.2
        have hmul : IsLocalization.mk' ((Sp R_i).Os y) r s * algebraMap R_i ((Sp R_i).Os y) (s : R_i) =
            e_y a₀ * algebraMap R_i ((Sp R_i).Os y) (s : R_i) := by
          rw [IsLocalization.mk'_spec, ← heza]; exact hrsa.symm
        have hus' : (us : (Sp R_i).Os y) = algebraMap R_i ((Sp R_i).Os y) (s : R_i) := hus
        rw [← hus'] at hmul
        exact mul_right_cancel₀ us.ne_zero hmul
      have hψa : (incl w).mapOs z a' = 0 := by
        have hker_eq : (incl w).ker.stalk (incl w z) = RingHom.ker ((incl w).mapOs z) :=
          (incl w).stalk_ker z
        rw [hker_eq] at ha'; exact ha'
      have hs_notP : (s : R_i) ∉ w_i.asIdeal := fun hsP => s.2 (hwi_le_y hsP)
      have hs_ne0 : (incl w).mapOs z (e_z.symm (Sp.raw (R := R_i) (s : R_i) y)) ≠ 0 := by
        rw [← hraw_pull (s : R_i)]; exact mt (hker_gen z hz_chart hz_eq (s : R_i)).mp hs_notP
      have hr_zero : (incl w).mapOs z (e_z.symm (Sp.raw (R := R_i) r y)) = 0 := by
        have hmul0 : (incl w).mapOs z a' * (incl w).mapOs z (e_z.symm (Sp.raw (R := R_i) (s : R_i) y)) = 0 := by
          rw [hψa, zero_mul]
        have hmul_eq : (incl w).mapOs z a' * (incl w).mapOs z (e_z.symm (Sp.raw (R := R_i) (s : R_i) y)) =
            (incl w).mapOs z (e_z.symm (Sp.raw (R := R_i) r y)) := by
          rw [← map_mul]; congr 1; apply e_z.injective
          rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
          change e_z a' * algebraMap R_i ((Sp R_i).Os y) (s : R_i) = algebraMap R_i ((Sp R_i).Os y) r
          exact hrsa
        exact hmul_eq.symm.trans hmul0
      have hr_mem : r ∈ w_i.asIdeal := (hker_gen z hz_chart hz_eq r).mp (hraw_pull r ▸ hr_zero)
      rw [hP_eq, Ideal.mem_span_singleton] at hr_mem
      obtain ⟨q, rfl⟩ := hr_mem
      rw [Ideal.mem_span_singleton]
      refine ⟨IsLocalization.mk' ((Sp R_i).Os y) q s, ?_⟩
      change e_y a₀ = Sp.raw g y * IsLocalization.mk' ((Sp R_i).Os y) q s
      rw [← hmk_eq]
      have h1 : Sp.raw g y * IsLocalization.mk' ((Sp R_i).Os y) q s =
          IsLocalization.mk' ((Sp R_i).Os y) (g * q) s := by
        change algebraMap R_i ((Sp R_i).Os y) g * IsLocalization.mk' ((Sp R_i).Os y) q s =
          IsLocalization.mk' ((Sp R_i).Os y) (g * q) s
        rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
      exact h1.symm
    · rw [Ideal.span_singleton_le_iff_mem]
      have hmem_z : e_z.symm (Sp.raw g y) ∈ (incl w).ker.stalk (incl w z) := by
        have hker_eq : (incl w).ker.stalk (incl w z) = RingHom.ker ((incl w).mapOs z) :=
          (incl w).stalk_ker z
        rw [hker_eq, RingHom.mem_ker, ← hraw_pull g]
        exact (hker_gen z hz_chart hz_eq g).mpr (hP_eq ▸ Ideal.subset_span (Set.mem_singleton g))
      rw [Ideal.mem_map_iff_of_surjective e_y.toRingHom e_y.surjective]
      refine ⟨osEquivOfEq hz_eq (e_z.symm (Sp.raw g y)), ?_, ?_⟩
      · have aux : ∀ {a b : P2p k} (hab : a = b) (u : (P2p k).Os a),
            u ∈ (incl w).ker.stalk a → osEquivOfEq hab u ∈ (incl w).ker.stalk b := by
          intro a b hab; subst hab; intro u hu; exact hu
        exact aux hz_eq _ hmem_z
      · change e_y (osEquivOfEq hz_eq ((osEquivOfEq hz_eq).symm (e_y.symm (Sp.raw g y)))) = Sp.raw g y
        rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  ext u
  constructor
  · intro hu
    have h1 : e_y u ∈ Ideal.span {Sp.raw g y} := hQ_eq ▸ Ideal.mem_map_of_mem e_y.toRingHom hu
    rw [Ideal.mem_span_singleton] at h1 ⊢
    obtain ⟨c, hc⟩ := h1
    exact ⟨e_y.symm c, by
      apply e_y.injective
      dsimp only [e_y]
      rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hc]⟩
  · intro hu
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    have h1 : Sp.raw g y * e_y c ∈ Q := by
      rw [hQ_eq]
      exact (Ideal.span {Sp.raw g y}).mul_mem_right (e_y c) (Ideal.subset_span (Set.mem_singleton (Sp.raw g y)))
    dsimp only [Q] at h1
    rw [Ideal.mem_map_iff_of_surjective e_y.toRingHom e_y.surjective] at h1
    obtain ⟨a', ha', hae⟩ := h1
    have : a' = e_y.symm (Sp.raw g y) * c := by
      apply e_y.injective
      have hae' : e_y a' = Sp.raw g y * e_y c := hae
      rw [map_mul, RingEquiv.apply_symm_apply, hae']
    rwa [← this]

private lemma appLE_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (hf : f ⁻¹ᵁ U = ⊤) (hg : g ⁻¹ᵁ U = ⊤) :
    f.appLE U ⊤ hf.ge = g.appLE U ⊤ hg.ge := by
  subst h; rfl

private lemma appLE_comp_appTop_eq {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (hU' : g ⁻¹ᵁ U = ⊤) (hU : (f ≫ g) ⁻¹ᵁ U = ⊤) :
    g.appLE U ⊤ hU'.ge ≫ f.appTop = (f ≫ g).appLE U ⊤ hU.ge := by
  have h1 := Scheme.Hom.appLE_comp_appLE f g U ⊤ ⊤
    hU'.ge (by rw [Scheme.Hom.preimage_top])
  rw [Scheme.Hom.appLE_top] at h1
  exact h1

set_option maxHeartbeats 1600000 in
/-- Every height-1 point `w` on `ℙ²_k = Sp k ⨯ PSpace (Fin 3)` has `primeLine w ≅ (O2 k) ^ d`
for some positive integer `1 ≤ d`. -/
theorem primeLine_iso_O2_pow {w : P2p k} (hw : Order.height w = 1) :
    ∃ d : ℕ, 1 ≤ d ∧ ((O2p k) ^ d).Isomorphic (primeLine w) := by
  have hsm2 : SmoothN (π2p k) 2 := ⟨inferInstance, fun x => by
    have h1 : (((π2p k).rdim x : ℕ∞) : WithBot ℕ∞) =
        ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) :=
      congrArg WithBot.some ((π2p k).rdim_eq x)
    have h2 : ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := by
      have h := (π2p k).height_add_coheight x
      rw [plane2p_dim k] at h
      exact h
    exact ENat.natCast_inj.mp (WithBot.coe_injective (h1.trans h2))⟩
  have hpcart : (incl w).ker.IsCartier := prime_cartier hsm2 w hw
  have hcut := cuts_cartier hpcart
  obtain ⟨i, hi⟩ := PSpace.exists_mem_relChart (Sp k) w
  let R_i := MvPolynomial {l : Fin 3 // l ≠ i} k
  let Φ_i := planeChartHom_p (k := k) i
  have hi' : w ∈ Φ_i.opensRange := by rw [planeChartHom_p_opensRange (k := k) i]; exact hi
  obtain ⟨w_i, hw_i⟩ := hi'
  obtain ⟨hP_ne_bot, hP_ht⟩ := height_prime_eq_one_of_plane_chart (k := k) i w_i (hw_i.symm ▸ hw)
  obtain ⟨f, hf_irr, hd_ge, hP_eq⟩ :=
    @exists_irreducible_of_height_one_plane k _ i w_i.asIdeal w_i.isPrime hP_ht
  let d : ℕ := f.totalDegree
  have hd_le : (MvPolynomial.rename Subtype.val f).totalDegree ≤ d :=
    MvPolynomial.totalDegree_rename_le Subtype.val f
  obtain ⟨F, hF_hom, hF_chart⟩ := PSpace.exists_homogeneous_chartPoly i hd_le
  have hF_chart' : PSpace.chartPoly (R := k) i F = PSpace.relChartSpecEquiv (CommRingCat.of k) i f := by
    rw [hF_chart, PSpace.chartPoly_rename]
  let s_F : (P2p k).Raw := PSpace.poly (R := k) (ι := Fin 3) F
  have hs_F_reg : ((O2p k) ^ d).Reg s_F := PSpace.reg_poly hF_hom
  have hs_F_i : ∀ y : Sp R_i, ∃ u : (Sp R_i).Os y, IsUnit u ∧
      Φ_i.mapOs y (PSpace.poly F (Φ_i y)) = u ^ d * Sp.raw f y := fun y => by
    obtain ⟨g, hg_ch, u, hu, hg_y⟩ := planeChartHom_p_poly_eq (k := k) i hF_hom y
    have hgf : g = f := by
      apply (PSpace.relChartSpecEquiv (CommRingCat.of k) i).injective
      rw [← hg_ch, hF_chart']
    subst hgf; exact ⟨u, hu, hg_y⟩
  have hF_ne0 : F ≠ 0 := by
    intro h0
    have hf0 : f = 0 := by
      apply (PSpace.relChartSpecEquiv (CommRingCat.of k) i).injective
      rw [← hF_chart', h0, map_zero, map_zero]
    exact hf_irr.ne_zero hf0
  have hs_F_ne0 : ∀ x : P2p k, s_F x ∈ ((P2p k).Os x)⁰ := by
    let η_i : Sp R_i := ⟨⊥, inferInstance⟩
    have hΦ_gen : Φ_i η_i = genericPoint (P2p k) := by
      have hopen : IsOpen (Φ_i.opensRange : Set (P2p k)) := Φ_i.isOpenEmbedding.isOpen_range
      have hmem : genericPoint (P2p k) ∈ (Φ_i.opensRange : Set (P2p k)) := by
        by_contra hnot
        have hsub : closure ({genericPoint (P2p k)} : Set (P2p k)) ⊆ (Φ_i.opensRange : Set (P2p k))ᶜ :=
          closure_minimal (Set.singleton_subset_iff.mpr hnot) hopen.isClosed_compl
        rw [genericPoint_spec] at hsub
        exact hsub (Set.mem_univ (Φ_i η_i)) (Set.mem_range_self η_i)
      obtain ⟨z, hz⟩ : genericPoint (P2p k) ∈ Set.range Φ_i := hmem
      have hsp : Φ_i z ⤳ Φ_i η_i := by
        rw [hz]; exact (genericPoint_spec (P2p k)).specializes (Set.mem_univ (Φ_i η_i))
      have hsp' : z ⤳ η_i := Φ_i.isOpenEmbedding.isEmbedding.specializes_iff.mp hsp
      have hηz : η_i ⤳ z := (PrimeSpectrum.le_iff_specializes η_i z).mp bot_le
      exact (congrArg Φ_i (Specializes.antisymm hsp' hηz).eq.symm).trans hz
    have hgen_mem : genericPoint (P2p k) ∈ PSpace.relChart (Sp k) i := by
      rw [← hΦ_gen]
      exact planeChartHom_p_opensRange (k := k) i ▸ Set.mem_range_self η_i
    have hgen_ne0 : s_F (genericPoint (P2p k)) ≠ 0 := by
      have h1 := PSpace.poly_eq i hF_hom (genericPoint (P2p k)) hgen_mem
      rw [hF_chart'] at h1
      change s_F (genericPoint (P2p k)) = _ at h1
      intro h0
      rw [h0] at h1
      have hrel_u : IsUnit (PSpace.relX (Sp k) i (genericPoint (P2p k)) ^ d) :=
        ((PSpace.isUnit_relX (Sp k) i (genericPoint (P2p k))).mpr hgen_mem).pow d
      have hgerm0 : (P2p k).germOs (PSpace.relChart (Sp k) i) (genericPoint (P2p k)) hgen_mem
          (PSpace.relChartSpecEquiv (CommRingCat.of k) i f) = 0 :=
        (mul_eq_zero.mp h1.symm).resolve_left hrel_u.ne_zero
      have hinj_i : Function.Injective ((P2p k).germOs (PSpace.relChart (Sp k) i) (genericPoint (P2p k)) hgen_mem) :=
        germ_injective_of_isIntegral (P2p k) (genericPoint (P2p k)) hgen_mem
      have hch0 : PSpace.relChartSpecEquiv (CommRingCat.of k) i f = 0 :=
        hinj_i (by rw [hgerm0, map_zero])
      exact hf_irr.ne_zero ((PSpace.relChartSpecEquiv (CommRingCat.of k) i).injective (by rw [hch0, map_zero]))
    intro x
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hx0
    obtain ⟨u, hu⟩ := ((O2p k) ^ d).exists_frame x
    obtain ⟨U, hxU, g, hg⟩ := (P2p k).regAt_𝒪.mp (hu.frame_iff.mp (hs_F_reg x))
    have hgx : (P2p k).germOs U x hxU g = 0 := by
      rw [← hg x hxU, Pi.mul_apply, hx0, mul_zero]
    have hgenU : genericPoint (P2p k) ∈ U := by
      by_contra hnot
      have hsub : Set.univ ⊆ (U : Set (P2p k))ᶜ := by
        rw [← genericPoint_spec (P2p k)]
        exact closure_minimal (Set.singleton_subset_iff.mpr hnot) U.isOpen.isClosed_compl
      exact hsub (Set.mem_univ x) hxU
    have hg0 : g = 0 := by
      have hinj : Function.Injective ((P2p k).germOs U x hxU) :=
        germ_injective_of_isIntegral (P2p k) x hxU
      exact hinj (a₁ := g) (a₂ := 0) (by rw [map_zero, hgx])
    have hggen : (P2p k).germOs U (genericPoint (P2p k)) hgenU g = 0 := by
      rw [hg0, map_zero]
    rw [← hg (genericPoint (P2p k)) hgenU, Pi.mul_apply] at hggen
    have hu_ne0 : (u⁻¹).val (genericPoint (P2p k)) ≠ 0 := fun h0 => by
      have h1 : (u⁻¹).val (genericPoint (P2p k)) * u.val (genericPoint (P2p k)) = 1 := congrFun u.inv_mul _
      rw [h0, zero_mul] at h1
      exact one_ne_zero (α := (P2p k).Os (genericPoint (P2p k))) h1.symm
    exact hgen_ne0 ((mul_eq_zero.mp hggen).resolve_left hu_ne0)
  have hmem_locus_i : ∀ y : Sp R_i, Φ_i y ∈ closure ({w} : Set (P2p k)) ↔ f ∈ y.asIdeal := fun y => by
    have hsp : Φ_i y ∈ closure ({w} : Set (P2p k)) ↔ w_i ⤳ y := by
      rw [← specializes_iff_mem_closure, ← hw_i, Φ_i.isOpenEmbedding.isEmbedding.specializes_iff]
    have hsp2 : w_i ⤳ y ↔ w_i.asIdeal ≤ y.asIdeal :=
      (PrimeSpectrum.le_iff_specializes (w_i : PrimeSpectrum R_i) (y : PrimeSpectrum R_i)).symm.trans
        (PrimeSpectrum.asIdeal_le_asIdeal (w_i : PrimeSpectrum R_i) (y : PrimeSpectrum R_i))
    rw [hsp, hsp2, hP_eq, Ideal.span_singleton_le_iff_mem]
  have hker_gen_chart : ∀ (j : Fin 3) (w_j : Sp (MvPolynomial {l : Fin 3 // l ≠ j} k))
      (z : locus w) (hz_chart : incl w z ∈ PSpace.relChart (Sp k) j)
      (hw_j : planeChartHom_p (k := k) j w_j = w)
      (g : MvPolynomial {l : Fin 3 // l ≠ j} k),
      (incl w).mapOs z ((P2p k).germOs (PSpace.relChart (Sp k) j) (incl w z) hz_chart
        (PSpace.relChartSpecEquiv (CommRingCat.of k) j g)) = 0 ↔
      g ∈ w_j.asIdeal := by
    intro j w_j z hz_chart hw_j g
    let R_j := MvPolynomial {l : Fin 3 // l ≠ j} k
    let Φ_j := planeChartHom_p (k := k) j
    let U_j : (P2p k).Opens := PSpace.relChart (Sp k) j
    let W : (locus w).Opens := incl w ⁻¹ᵁ U_j
    let z₀ : locus w := genericPoint (locus w)
    have hz₀_chart : z₀ ∈ W := by
      change incl w z₀ ∈ U_j
      rw [locus_generic w, ← hw_j]; exact SetLike.le_def.mp (planeChartHom_p_opensRange (k := k) j).le ⟨w_j, rfl⟩
    let ψ : R_j →+* Γ(locus w, W) :=
      ((incl w).app U_j).hom.comp (PSpace.relChartSpecEquiv (CommRingCat.of k) j).toRingHom
    obtain ⟨_, ⟨(W' : (locus w).Opens), hW'_aff, rfl⟩, hz_W', hW'W⟩ :=
      (AlgebraicGeometry.Scheme.isBasis_affineOpens (X := locus w)).exists_subset_of_mem_open hz_chart W.isOpen
    have hz₀_W' : z₀ ∈ W' := by
      by_contra hnot
      have hsub : Set.univ ⊆ (W' : Set (locus w))ᶜ := by
        rw [← genericPoint_spec (locus w)]
        exact closure_minimal (Set.singleton_subset_iff.mpr hnot) W'.isOpen.isClosed_compl
      exact hsub (Set.mem_univ z) hz_W'
    have : Nonempty W' := ⟨⟨z₀, hz₀_W'⟩⟩
    have : IsDomain Γ(locus w, W') := inferInstance
    have hW'_aff' : IsAffineOpen W' := hW'_aff
    have : IsOpenImmersion hW'_aff'.fromSpec := inferInstance
    let RW := Γ(locus w, W')
    let res : Γ(locus w, W) →+* RW := ((locus w).presheaf.map (homOfLE hW'W).op).hom
    have hres_inj : Function.Injective res := by
      have hinj : Function.Injective ((locus w).germOs W z₀ hz₀_chart) :=
        germ_injective_of_isIntegral (locus w) z₀ hz₀_chart
      intro a b hab
      exact hinj (a₁ := a) (a₂ := b) (by
        rw [← (locus w).germOs_res (homOfLE hW'W) z₀ hz₀_W' a,
          ← (locus w).germOs_res (homOfLE hW'W) z₀ hz₀_W' b]
        exact congrArg ((locus w).germOs W' z₀ hz₀_W') hab)
    let α : Sp RW ⟶ Sp R_j := Spec.map (CommRingCat.ofHom (res.comp ψ))
    have hα_comp : α ≫ Φ_j = hW'_aff'.fromSpec ≫ (incl w) := by
      have hU_pre : (hW'_aff'.fromSpec ≫ (incl w)) ⁻¹ᵁ U_j = ⊤ := top_le_iff.mp fun Q _ =>
        hW'W (show hW'_aff'.fromSpec Q ∈ W' from by
          have hQ : hW'_aff'.fromSpec Q ∈ Set.range hW'_aff'.fromSpec := ⟨Q, rfl⟩
          rwa [IsAffineOpen.range_fromSpec hW'_aff'] at hQ)
      let e_aff : Sp R_j ≅ 𝔸({l : Fin 3 // l ≠ j}; Sp k) := planeChartIso_p (k := k) j
      let e : Sp R_j ≅ (U_j : Scheme.{0}) := e_aff ≪≫ (PSpace.relChartIso (Sp k) j).symm
      have he_ι : e.hom ≫ U_j.ι = Φ_j := by
        have h1 : (PSpace.relChartIso (Sp k) j).inv ≫ U_j.ι = PSpace.ofAffine (Sp k) j := by
          simp [U_j, PSpace.relChartIso, PSpace.ofAffine]
        rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, h1]; rfl
      let e_aff : Sp R_j ≅ 𝔸({l : Fin 3 // l ≠ j}; Sp k) := planeChartIso_p (k := k) j
      let e : Sp R_j ≅ (U_j : Scheme.{0}) := e_aff ≪≫ (PSpace.relChartIso (Sp k) j).symm
      have he_ι : e.hom ≫ U_j.ι = Φ_j := by
        have h1 : (PSpace.relChartIso (Sp k) j).inv ≫ U_j.ι = PSpace.ofAffine (Sp k) j := by
          simp [U_j, PSpace.relChartIso, PSpace.ofAffine]
        rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, h1]; rfl
      have hlift_sub : Set.range (hW'_aff'.fromSpec ≫ incl w) ⊆ Set.range U_j.ι := fun Q hQ => by
        obtain ⟨P, rfl⟩ := hQ
        have hPW : incl w (hW'_aff'.fromSpec P) ∈ U_j := hW'W (show hW'_aff'.fromSpec P ∈ W' from by
          have hP : hW'_aff'.fromSpec P ∈ Set.range hW'_aff'.fromSpec := ⟨P, rfl⟩
          rwa [IsAffineOpen.range_fromSpec hW'_aff'] at hP)
        exact ⟨⟨incl w (hW'_aff'.fromSpec P), hPW⟩, rfl⟩
      let f_lift : Sp RW ⟶ (U_j : Scheme.{0}) :=
        IsOpenImmersion.lift (f := U_j.ι) (g := hW'_aff'.fromSpec ≫ incl w) hlift_sub
      have hα_e_eq : α ≫ e.hom = f_lift := by
        have : IsAffine (U_j : Scheme.{0}) := IsAffine.of_isIso e.inv
        apply AlgebraicGeometry.ext_of_isAffine
        have hι_iso : IsIso (U_j.ι.appLE U_j ⊤ (by simp)) := by
          have himg : (U_j.ι ''ᵁ (⊤ : (U_j : Scheme.{0}).Opens)) = U_j := by
            ext x
            constructor
            · rintro ⟨⟨y, hy⟩, _, rfl⟩; exact hy
            · intro hx; exact ⟨⟨x, hx⟩, ⟨trivial, rfl⟩⟩
          have h1 : IsIso (U_j.ι.app (U_j.ι ''ᵁ (⊤ : (U_j : Scheme.{0}).Opens))) := inferInstance
          rw [himg] at h1
          have h2 : IsIso ((U_j : Scheme.{0}).presheaf.map (eqToHom (by simp : ⊤ = U_j.ι ⁻¹ᵁ U_j)).op) := inferInstance
          change IsIso (U_j.ι.app U_j ≫ (U_j : Scheme.{0}).presheaf.map (eqToHom (by simp : ⊤ = U_j.ι ⁻¹ᵁ U_j)).op)
          exact @IsIso.comp_isIso _ _ _ _ _ (U_j.ι.app U_j)
            ((U_j : Scheme.{0}).presheaf.map (eqToHom (by simp : ⊤ = U_j.ι ⁻¹ᵁ U_j)).op) h1 h2
        have hmid : U_j.ι.appLE U_j ⊤ (by simp) ≫ (α ≫ e.hom).appTop =
            U_j.ι.appLE U_j ⊤ (by simp) ≫ f_lift.appTop := by
          ext r
          have hr := ((PSpace.relChartSpecEquiv (CommRingCat.of k) j).apply_symm_apply r).symm
          rw [hr]
          set r0 : MvPolynomial {l : Fin 3 // l ≠ j} k := (PSpace.relChartSpecEquiv (CommRingCat.of k) j).symm r
          have hL : (U_j.ι.appLE U_j ⊤ (by simp) ≫ (α ≫ e.hom).appTop)
              (PSpace.relChartSpecEquiv (CommRingCat.of k) j r0) =
              (Scheme.ΓSpecIso RW).inv (res (ψ r0)) := by
            have hcomp1 : U_j.ι.appLE U_j ⊤ (by simp) ≫ (α ≫ e.hom).appTop =
                Φ_j.appLE U_j ⊤ (planeChartHom_p_preimage k j).ge ≫ α.appTop := by
              have h1' : U_j.ι.appLE U_j ⊤ (by simp) ≫ e.hom.appTop =
                  Φ_j.appLE U_j ⊤ (planeChartHom_p_preimage k j).ge := by
                rw [appLE_comp_appTop_eq e.hom U_j.ι U_j (by simp) (by rw [he_ι]; exact planeChartHom_p_preimage k j)]
                exact appLE_congr he_ι U_j (by rw [he_ι]; exact planeChartHom_p_preimage k j) (planeChartHom_p_preimage k j)
              rw [Scheme.Hom.comp_appTop, ← Category.assoc, h1']
            rw [hcomp1, CommRingCat.comp_apply, planeChartHom_p_appLE_relChartSpecEquiv (k := k) j r0]
            have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (res.comp ψ))) r0
            rw [CommRingCat.comp_apply] at hnat
            exact hnat.symm
          have hR : (U_j.ι.appLE U_j ⊤ (by simp) ≫ f_lift.appTop)
              (PSpace.relChartSpecEquiv (CommRingCat.of k) j r0) =
              (Scheme.ΓSpecIso RW).inv (res (ψ r0)) := by
            have hfac : f_lift ≫ U_j.ι = hW'_aff'.fromSpec ≫ incl w :=
              IsOpenImmersion.lift_fac (f := U_j.ι) (g := hW'_aff'.fromSpec ≫ incl w) hlift_sub
            have hcomp2 : U_j.ι.appLE U_j ⊤ (by simp) ≫ f_lift.appTop =
                (hW'_aff'.fromSpec ≫ incl w).appLE U_j ⊤ hU_pre.ge := by
              rw [appLE_comp_appTop_eq f_lift U_j.ι U_j (by simp) (by rw [hfac]; exact hU_pre)]
              exact appLE_congr hfac U_j (by rw [hfac]; exact hU_pre) hU_pre
            rw [hcomp2]
            change ((hW'_aff'.fromSpec ≫ incl w).appLE U_j ⊤ hU_pre.ge)
              (PSpace.relChartSpecEquiv (CommRingCat.of k) j r0) = _
            have hpreW' : hW'_aff'.fromSpec ⁻¹ᵁ W = ⊤ := top_le_iff.mp fun Q _ => hW'W (by
              have hQ : hW'_aff'.fromSpec Q ∈ Set.range hW'_aff'.fromSpec := ⟨Q, rfl⟩
              rwa [IsAffineOpen.range_fromSpec hW'_aff'] at hQ)
            have hfrom_app : (hW'_aff'.fromSpec ≫ incl w).appLE U_j ⊤ hU_pre.ge
                (PSpace.relChartSpecEquiv (CommRingCat.of k) j r0) =
                (Scheme.ΓSpecIso RW).inv (res (ψ r0)) := by
              have hW'_pre : hW'_aff'.fromSpec ⁻¹ᵁ W' = ⊤ := top_le_iff.mp fun Q _ => by
                have hQ : hW'_aff'.fromSpec Q ∈ Set.range hW'_aff'.fromSpec := ⟨Q, rfl⟩
                rwa [IsAffineOpen.range_fromSpec hW'_aff'] at hQ
              have hcomp_in := Scheme.Hom.appLE_comp_appLE hW'_aff'.fromSpec (incl w) U_j W' ⊤
                hW'W hW'_pre.ge
              rw [← hcomp_in, CommRingCat.comp_apply]
              have ht2_eq : (incl w).appLE U_j W' hW'W (PSpace.relChartSpecEquiv (CommRingCat.of k) j r0) =
                  res (ψ r0) := by
                change (locus w).presheaf.map (homOfLE hW'W).op
                  ((incl w).app U_j (PSpace.relChartSpecEquiv (CommRingCat.of k) j r0)) =
                  (locus w).presheaf.map (homOfLE hW'W).op
                    ((incl w).app U_j (PSpace.relChartSpecEquiv (CommRingCat.of k) j r0))
                rfl
              rw [ht2_eq]
              let t2 : RW := res (ψ r0)
              change (Sp RW).presheaf.map (homOfLE hW'_pre.ge).op (hW'_aff'.fromSpec.app W' t2) =
                (Scheme.ΓSpecIso RW).inv t2
              have hself : hW'_aff'.fromSpec.app W' t2 =
                  (Sp RW).presheaf.map (eqToHom hW'_aff'.fromSpec_preimage_self).op
                    ((Scheme.ΓSpecIso RW).inv t2) :=
                ConcreteCategory.congr_hom hW'_aff'.fromSpec_app_self t2
              rw [hself]
              have hcomp_map : (Sp RW).presheaf.map (homOfLE hW'_pre.ge).op
                  ((Sp RW).presheaf.map (eqToHom hW'_aff'.fromSpec_preimage_self).op ((Scheme.ΓSpecIso RW).inv t2)) =
                  (Sp RW).presheaf.map ((eqToHom hW'_aff'.fromSpec_preimage_self).op ≫
                    (homOfLE hW'_pre.ge).op) ((Scheme.ΓSpecIso RW).inv t2) :=
                (ConcreteCategory.congr_hom ((Sp RW).presheaf.map_comp
                  (eqToHom hW'_aff'.fromSpec_preimage_self).op (homOfLE hW'_pre.ge).op)
                  ((Scheme.ΓSpecIso RW).inv t2)).symm
              rw [hcomp_map]
              have heq_id : ((eqToHom hW'_aff'.fromSpec_preimage_self).op ≫
                    (homOfLE hW'_pre.ge).op) =
                  𝟙 (Opposite.op (⊤ : (Sp RW).Opens)) := by
                apply Subsingleton.elim
              rw [heq_id]
              exact ConcreteCategory.congr_hom ((Sp RW).presheaf.map_id (Opposite.op (⊤ : (Sp RW).Opens)))
                ((Scheme.ΓSpecIso RW).inv t2)
            exact hfrom_app
          exact hL.trans hR.symm
        let φ_U := U_j.ι.appLE U_j ⊤ (by simp)
        rw [← Category.id_comp (α ≫ e.hom).appTop, ← IsIso.inv_hom_id φ_U,
          Category.assoc, hmid, ← Category.assoc, IsIso.inv_hom_id φ_U, Category.id_comp]
      rw [← he_ι, ← Category.assoc, hα_e_eq]
      exact IsOpenImmersion.lift_fac (f := U_j.ι) (g := hW'_aff'.fromSpec ≫ incl w) hlift_sub
    have hker_eq : RingHom.ker (res.comp ψ) = w_j.asIdeal := by
      let P₀ : Sp RW := ⟨⊥, inferInstance⟩
      have hP₀_gen : hW'_aff'.fromSpec P₀ = z₀ := by
        have hcl_P₀ : closure ({P₀} : Set (Sp RW)) = Set.univ := by
          let P₀' : PrimeSpectrum RW := ⟨⊥, inferInstance⟩
          change closure ({P₀'} : Set (PrimeSpectrum RW)) = Set.univ
          rw [PrimeSpectrum.closure_singleton (R := RW) P₀']
          ext Q; simp [P₀']
        have hpre_y : hW'_aff'.fromSpec ⁻¹' ({hW'_aff'.fromSpec P₀} : Set (locus w)) = ({P₀} : Set (Sp RW)) := by
          have hy_eq : ({hW'_aff'.fromSpec P₀} : Set (locus w)) = hW'_aff'.fromSpec '' ({P₀} : Set (Sp RW)) := by
            ext z; simp
          rw [hy_eq]
          exact Set.preimage_image_eq {P₀} hW'_aff'.fromSpec.isOpenEmbedding.injective
        have hcl_pre := IsOpenMap.preimage_closure_eq_closure_preimage
          hW'_aff'.fromSpec.isOpenEmbedding.isOpenMap hW'_aff'.fromSpec.continuous ({hW'_aff'.fromSpec P₀} : Set (locus w))
        rw [hpre_y, hcl_P₀] at hcl_pre
        have hgenW' : genericPoint (locus w) ∈ hW'_aff'.fromSpec.opensRange := by
          rw [hW'_aff'.opensRange_fromSpec]; exact hz₀_W'
        obtain ⟨Q, hQ⟩ := hgenW'
        have hQcl : Q ∈ hW'_aff'.fromSpec ⁻¹' closure ({hW'_aff'.fromSpec P₀} : Set (locus w)) := by
          rw [hcl_pre]; trivial
        have hsp1 : hW'_aff'.fromSpec P₀ ⤳ genericPoint (locus w) :=
          (specializes_iff_mem_closure (x := hW'_aff'.fromSpec P₀) (y := genericPoint (locus w))).mpr (by rw [← hQ]; exact hQcl)
        have hsp2 : z₀ ⤳ hW'_aff'.fromSpec P₀ :=
          (specializes_iff_mem_closure (x := z₀) (y := hW'_aff'.fromSpec P₀)).mpr
            ((genericPoint_spec (locus w)).symm ▸ Set.mem_univ _)
        exact (Specializes.antisymm hsp1 hsp2).eq
      have hαP₀ : α P₀ = w_j := by
        apply Φ_j.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, hα_comp, Scheme.Hom.comp_apply]
        change incl w (hW'_aff'.fromSpec P₀) = Φ_j w_j
        rw [hP₀_gen, locus_generic w, hw_j]
      have : RingHom.ker (res.comp ψ) = (α P₀).asIdeal := rfl
      rw [this, hαP₀]
    rw [Scheme.Hom.mapOs_germOs (incl w) U_j z hz_chart]
    have hiff_res : (locus w).germOs W z hz_chart (ψ g) = 0 ↔ res (ψ g) = 0 := by
      constructor
      · intro h0
        have hinj : Function.Injective ((locus w).germOs W z hz_chart) :=
          germ_injective_of_isIntegral (locus w) z hz_chart
        have hψ0 : ψ g = 0 := hinj (a₁ := ψ g) (a₂ := 0) (by rw [map_zero]; exact h0)
        rw [hψ0, map_zero]
      · intro h0
        rw [← (locus w).germOs_res (homOfLE hW'W) z hz_W' (ψ g)]
        change (locus w).germOs W' z hz_W' (res (ψ g)) = 0
        rw [h0, map_zero]
    change (locus w).germOs W z hz_chart (ψ g) = 0 ↔ g ∈ w_j.asIdeal
    rw [hiff_res, ← hker_eq, RingHom.mem_ker]; rfl
  have hspan_i : ∀ y : Sp R_i,
      Ideal.span {s_F (Φ_i y)} = Ideal.span {cartierSection (incl w).ker (Φ_i y)} := fun y => by
    let e_y : (P2p k).Os (Φ_i y) ≃+* (Sp R_i).Os y :=
      RingEquiv.ofBijective (Φ_i.mapOs y) (Φ_i.bijective_mapOs y)
    obtain ⟨u_y, hu_y, hsu_raw⟩ := hs_F_i y
    have hsu : s_F (Φ_i y) = e_y.symm (u_y ^ d) * e_y.symm (Sp.raw f y) := by
      apply e_y.injective
      rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      exact hsu_raw
    have hu_rel : IsUnit (e_y.symm (u_y ^ d)) := (hu_y.pow d).map e_y.symm.toRingHom
    by_cases hyL : Φ_i y ∈ closure ({w} : Set (P2p k))
    · have hQ_image : (incl w).ker.stalk (Φ_i y) = Ideal.span {e_y.symm (Sp.raw f y)} :=
        ker_stalk_eq_span_of_plane_chart (k := k) hw_i hyL hP_eq (fun z' hz' hzeq r' => hker_gen_chart i w_i z' hz' hw_i r')
      have hspan_sF : Ideal.span {s_F (Φ_i y)} = Ideal.span {e_y.symm (Sp.raw f y)} := by
        rw [hsu]
        rcases hu_rel with ⟨u, hu⟩
        ext z'
        rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← hu]
        constructor
        · rintro ⟨c, rfl⟩; exact ⟨(u : (P2p k).Os (Φ_i y)) * c, by rw [mul_comm (u : (P2p k).Os (Φ_i y)) (e_y.symm (Sp.raw f y)), mul_assoc]⟩
        · rintro ⟨c, rfl⟩; exact ⟨(u⁻¹ : ((P2p k).Os (Φ_i y))ˣ).val * c, by
            rw [mul_comm (u : (P2p k).Os (Φ_i y)) (e_y.symm (Sp.raw f y)), mul_assoc,
              ← mul_assoc (u : (P2p k).Os (Φ_i y)), u.mul_inv, one_mul]⟩
      rw [← hcut.stalk (Φ_i y), hspan_sF, hQ_image]
    · have hf_not : f ∉ y.asIdeal := fun hf => hyL ((hmem_locus_i y).mpr hf)
      have hnot_supp : Φ_i y ∉ (incl w).ker.support := fun hmem =>
        hyL ((locus_range w) ▸ ((incl w).mem_support_ker (Φ_i y)).mp hmem)
      have htop1 : (incl w).ker.stalk (Φ_i y) = ⊤ := by
        by_contra hne
        exact hnot_supp ((incl w).ker.mem_support_iff_stalk_ne_top.mpr hne)
      have hu_f : IsUnit (Sp.raw f y) := (Sp.raw_unit_iff y f).mpr hf_not
      have hu_s : IsUnit (s_F (Φ_i y)) := by
        rw [hsu]; exact hu_rel.mul (hu_f.map e_y.symm.toRingHom)
      rw [← hcut.stalk (Φ_i y), htop1, Ideal.span_singleton_eq_top.mpr hu_s]
  have hs_F_mem_ker_on_locus : ∀ x ∈ closure ({w} : Set (P2p k)), s_F x ∈ (incl w).ker.stalk x := fun x hx => by
    let z : locus w := Classical.choose (show x ∈ Set.range (incl w) from (locus_range w).symm ▸ hx)
    have hz_eq : incl w z = x := Classical.choose_spec (show x ∈ Set.range (incl w) from (locus_range w).symm ▸ hx)
    let z₀ : locus w := genericPoint (locus w)
    have hz₀_eq : incl w z₀ = w := locus_generic w
    have hw_span := hspan_i w_i
    rw [hw_i, ← hcut.stalk w] at hw_span
    have hw_mem : s_F w ∈ (incl w).ker.stalk w := by
      rw [← hw_span]; exact Ideal.subset_span (Set.mem_singleton _)
    have hz₀_van : (incl w).rawMap s_F z₀ = 0 := by
      have hz₀_mem : s_F (incl w z₀) ∈ (incl w).ker.stalk (incl w z₀) := by
        rw [hz₀_eq]; exact hw_mem
      rw [(incl w).stalk_ker z₀, RingHom.mem_ker] at hz₀_mem
      exact hz₀_mem
    have hz_van : (incl w).rawMap s_F z = 0 :=
      raw_eq_zero_of_eq_zero_genericPoint (hs_F_reg.pull (incl w)) hz₀_van z
    rw [← hz_eq, (incl w).stalk_ker z, RingHom.mem_ker]
    exact hz_van
  have hunit_on_Uj_of_w_notMem : ∀ (j : Fin 3) (hji : j ≠ i),
      w ∉ PSpace.relChart (Sp k) j → ∀ x ∈ PSpace.relChart (Sp k) j, IsUnit (s_F x) := by
    intro j hji hw_notUj x hxj
    have hXj_mem : MvPolynomial.X (R := k) ⟨j, hji⟩ ∈ w_i.asIdeal := by
      have hnu_raw : ¬ IsUnit (Sp.raw (MvPolynomial.X (R := k) ⟨j, hji⟩) w_i) := by
        intro hu
        have hmap : IsUnit (Φ_i.mapOs w_i (PSpace.poly (MvPolynomial.X (R := k) j) (Φ_i w_i))) := by
          have hXi_rel : PSpace.relX (Sp k) i (Φ_i w_i) *
              (P2p k).germOs (PSpace.relChart (Sp k) i) (Φ_i w_i)
                (planeChartHom_p_opensRange (k := k) i ▸ Set.mem_range_self w_i)
                (PSpace.chartPoly (R := k) i (MvPolynomial.X (R := k) j)) =
              PSpace.relX (Sp k) j (Φ_i w_i) := by
            rw [PSpace.chartPoly_X (R := k) i j]
            exact PSpace.relX_mul_relRatio (Sp k) i j (Φ_i w_i)
              (planeChartHom_p_opensRange (k := k) i ▸ Set.mem_range_self w_i)
          have hch_eq : PSpace.chartPoly (R := k) i (MvPolynomial.X (R := k) j) =
              PSpace.relChartSpecEquiv (CommRingCat.of k) i (MvPolynomial.X (R := k) ⟨j, hji⟩) := by
            have hren : MvPolynomial.X (R := k) j =
                MvPolynomial.rename (Subtype.val : {l : Fin 3 // l ≠ i} → Fin 3) (MvPolynomial.X (R := k) ⟨j, hji⟩) := by
              have h1 := MvPolynomial.rename_X (R := k) (σ := {l : Fin 3 // l ≠ i}) (f := (Subtype.val : {l : Fin 3 // l ≠ i} → Fin 3)) ⟨j, hji⟩
              exact h1.symm
            rw [hren, PSpace.chartPoly_rename]
          rw [PSpace.poly_X, ← hXi_rel, hch_eq, map_mul]
          have hmp := planeChartHom_p_mapOs_relChartSpecEquiv (k := k) i (MvPolynomial.X (R := k) (⟨j, hji⟩ : {l : Fin 3 // l ≠ i})) w_i
          have h1 : IsUnit (Φ_i.mapOs w_i (PSpace.relX (Sp k) i (Φ_i w_i))) :=
            ((PSpace.isUnit_relX (Sp k) i (Φ_i w_i)).mpr
              (planeChartHom_p_opensRange (k := k) i ▸ Set.mem_range_self w_i)).map (Φ_i.mapOs w_i)
          have h2 : IsUnit (Φ_i.mapOs w_i ((P2p k).germOs (PSpace.relChart (Sp k) i) (Φ_i w_i)
              (planeChartHom_p_opensRange (k := k) i ▸ Set.mem_range_self w_i)
              (PSpace.relChartSpecEquiv (CommRingCat.of k) i (MvPolynomial.X (R := k) (⟨j, hji⟩ : {l : Fin 3 // l ≠ i}))))) := by
            convert hu using 1
          exact h1.mul h2
        have hu_poly : IsUnit (PSpace.poly (MvPolynomial.X (R := k) j) (Φ_i w_i)) := by
          simpa [RingEquiv.ofBijective] using
            hmap.map (RingEquiv.ofBijective (Φ_i.mapOs w_i) (Φ_i.bijective_mapOs w_i)).symm.toRingHom
        rw [PSpace.poly_X, hw_i] at hu_poly
        exact hw_notUj ((PSpace.isUnit_relX (Sp k) j w).mp hu_poly)
      exact not_not.mp (mt (Sp.raw_unit_iff w_i _).mpr hnu_raw)
    rw [hP_eq, Ideal.mem_span_singleton] at hXj_mem
    have hXj_irr : Irreducible (MvPolynomial.X (R := k) (σ := {l : Fin 3 // l ≠ i}) ⟨j, hji⟩) := by
      have h := mvX_prime_plane (k := k) j
      let ren : MvPolynomial {l : Fin 3 // l ≠ i} k →+* MvPolynomial (Fin 3) k :=
        MvPolynomial.rename (R := k) (σ := {l : Fin 3 // l ≠ i}) (Subtype.val : {l : Fin 3 // l ≠ i} → Fin 3)
      have hren_X : ren (MvPolynomial.X (R := k) (σ := {l : Fin 3 // l ≠ i}) ⟨j, hji⟩) = MvPolynomial.X (R := k) j :=
        MvPolynomial.rename_X (R := k) (σ := {l : Fin 3 // l ≠ i}) (f := (Subtype.val : {l : Fin 3 // l ≠ i} → Fin 3)) ⟨j, hji⟩
      refine ⟨fun hu => h.not_isUnit (by
        have h1 := hu.map ren.toMonoidHom
        change IsUnit (ren (MvPolynomial.X (R := k) (σ := {l : Fin 3 // l ≠ i}) ⟨j, hji⟩)) at h1
        rwa [hren_X] at h1), fun a b hab => ?_⟩
      have h1 : ren a * ren b = MvPolynomial.X (R := k) j := by
        rw [← map_mul, ← hab]; exact hren_X
      have hdvd : MvPolynomial.X (R := k) j ∣ ren a * ren b := dvd_of_eq h1.symm
      rcases h.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
      · right
        have hdeg : (MvPolynomial.X (R := k) j).totalDegree = 1 := MvPolynomial.totalDegree_X j
        have ha0 : ren a ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at h1; exact MvPolynomial.X_ne_zero j h1.symm
        have hb0 : ren b ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at h1; exact MvPolynomial.X_ne_zero j h1.symm
        have hq0 : q ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hq
          exact ha0 hq
        have htot := congrArg MvPolynomial.totalDegree hq
        rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero j) hq0, hdeg] at htot
        have hle : (ren a).totalDegree + (ren b).totalDegree = 1 := by
          rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, h1, hdeg]
        have hb_deg0 : (ren b).totalDegree = 0 := by
          have ha_pos : 1 ≤ (ren a).totalDegree := by omega
          omega
        have hb0_ne : b ≠ 0 := fun h => hb0 (by rw [h, map_zero])
        have hb_eq : b.totalDegree = 0 :=
          Nat.eq_zero_of_le_zero ((totalDegree_le_rename_subtype (k := k) b).trans hb_deg0.le)
        exact isUnit_of_totalDegree_eq_zero_plane (k := k) hb0_ne hb_eq
      · left
        have hdeg : (MvPolynomial.X (R := k) j).totalDegree = 1 := MvPolynomial.totalDegree_X j
        have ha0 : ren a ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at h1; exact MvPolynomial.X_ne_zero j h1.symm
        have hb0 : ren b ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at h1; exact MvPolynomial.X_ne_zero j h1.symm
        have hq0 : q ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hq
          exact hb0 hq
        have htot := congrArg MvPolynomial.totalDegree hq
        rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero j) hq0, hdeg] at htot
        have hle : (ren a).totalDegree + (ren b).totalDegree = 1 := by
          rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, h1, hdeg]
        have ha_deg0 : (ren a).totalDegree = 0 := by
          have hb_pos : 1 ≤ (ren b).totalDegree := by omega
          omega
        have ha0_ne : a ≠ 0 := fun h => ha0 (by rw [h, map_zero])
        have ha_eq : a.totalDegree = 0 :=
          Nat.eq_zero_of_le_zero ((totalDegree_le_rename_subtype (k := k) a).trans ha_deg0.le)
        exact isUnit_of_totalDegree_eq_zero_plane (k := k) ha0_ne ha_eq
    obtain ⟨u, hu⟩ := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr).associated_of_dvd
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hXj_irr) hXj_mem
    have hd1 : d = 1 := by
      have hdeg := congrArg MvPolynomial.totalDegree hu
      rw [MvPolynomial.totalDegree_mul_of_isDomain hf_irr.ne_zero u.ne_zero,
        MvPolynomial.totalDegree_X] at hdeg
      have hu0 : u.val.totalDegree = 0 := by
        have hvm : u.val * u⁻¹.val = 1 := u.mul_inv
        have h1 : (u.val * u⁻¹.val).totalDegree = 0 := by rw [hvm]; simp
        rw [MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero (fun h => by rw [h, mul_zero] at hvm; exact one_ne_zero hvm.symm)] at h1
        omega
      omega
    have hu_deg0 : u.val.totalDegree = 0 := by
      have hvm : u.val * u⁻¹.val = 1 := u.mul_inv
      have h1 : (u.val * u⁻¹.val).totalDegree = 0 := by rw [hvm]; simp
      rw [MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero (fun h => by rw [h, mul_zero] at hvm; exact one_ne_zero hvm.symm)] at h1
      omega
    have huC : u.val = MvPolynomial.C (u.val.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_deg0
    have huf : u.val * f = MvPolynomial.X (R := k) (σ := {l : Fin 3 // l ≠ i}) ⟨j, hji⟩ := by
      have h1 : u.val * f * u.val = MvPolynomial.X (R := k) (σ := {l : Fin 3 // l ≠ i}) ⟨j, hji⟩ * u.val := by
        rw [mul_assoc, ← hu, mul_comm (u.val)]
      exact mul_right_cancel₀ u.ne_zero h1
    have hF_eq : MvPolynomial.C (u.val.coeff 0) * F = MvPolynomial.X j := by
      apply poly_eq_of_chartPoly_eq (k := k) (i := i) (d := 1)
      · exact (MvPolynomial.isHomogeneous_C _ _).mul (hd1 ▸ hF_hom)
      · exact MvPolynomial.isHomogeneous_X k j
      · rw [map_mul, PSpace.chartPoly_C, PSpace.chartPoly_X, hF_chart']
        have hcf : MvPolynomial.C (u.val.coeff 0) * f = MvPolynomial.X (R := k) (σ := {l : Fin 3 // l ≠ i}) ⟨j, hji⟩ := by
          rw [← huC]; exact huf
        have hC : ((π2p k).appLE ⊤ (PSpace.relChart (Sp k) i) (by rw [Scheme.Hom.preimage_top]; exact le_top))
            (Sp.global (u.val.coeff 0)) =
            PSpace.relChartSpecEquiv (CommRingCat.of k) i (MvPolynomial.C (u.val.coeff 0)) :=
          (PSpace.relChartSpecEquiv_C (CommRingCat.of k) i (u.val.coeff 0)).symm
        rw [hC, ← map_mul, hcf, ← PSpace.chartPoly_rename (R := k) i (MvPolynomial.X (R := k) (σ := {l : Fin 3 // l ≠ i}) ⟨j, hji⟩),
          MvPolynomial.rename_X, PSpace.chartPoly_X]
    have hunit_c : IsUnit (u.val.coeff 0) := by
      have hc0 : u.val.coeff 0 ≠ 0 := fun h => u.ne_zero (by rw [huC, h, map_zero])
      exact IsUnit.mk0 _ hc0
    obtain ⟨y, rfl⟩ : x ∈ (planeChartHom_p (k := k) j).opensRange := by
      rw [planeChartHom_p_opensRange (k := k) j]; exact hxj
    have hrel_unit : IsUnit (PSpace.relX (Sp k) j (planeChartHom_p (k := k) j y)) :=
      (PSpace.isUnit_relX (Sp k) j (planeChartHom_p (k := k) j y)).mpr hxj
    have hs_unit : IsUnit (s_F (planeChartHom_p (k := k) j y)) := by
      have h1 : PSpace.poly (MvPolynomial.C (u.val.coeff 0) * F) (planeChartHom_p (k := k) j y) =
          PSpace.poly (MvPolynomial.X (R := k) j) (planeChartHom_p (k := k) j y) :=
        congrArg (fun P => PSpace.poly P (planeChartHom_p (k := k) j y)) hF_eq
      rw [map_mul, PSpace.poly_C, PSpace.poly_X] at h1
      have hc_unit : IsUnit (((π2p k).spCoord (u.val.coeff 0)) (planeChartHom_p (k := k) j y)) := by
        rcases hunit_c with ⟨v, hv⟩
        rw [← hv]
        exact (v.isUnit.map ((π2p k).spCoord)).map (Pi.evalRingHom (fun z => (P2p k).Os z) (planeChartHom_p (k := k) j y))
      have h2 : ((π2p k).spCoord (u.val.coeff 0) * PSpace.poly F) (planeChartHom_p (k := k) j y) =
          ((π2p k).spCoord (u.val.coeff 0)) (planeChartHom_p (k := k) j y) *
            s_F (planeChartHom_p (k := k) j y) := rfl
      rw [← h1, h2, mul_comm] at hrel_unit
      exact isUnit_of_mul_unit_isUnit hrel_unit
    exact hs_unit
  have hnot_unit_iff_locus : ∀ x : P2p k, ¬ IsUnit (s_F x) ↔ x ∈ closure ({w} : Set (P2p k)) := fun x => by
    constructor
    · intro hx_nu
      by_contra hx_notL
      by_cases hxi : x ∈ PSpace.relChart (Sp k) i
      · obtain ⟨y, rfl⟩ : x ∈ Φ_i.opensRange := by rw [planeChartHom_p_opensRange (k := k) i]; exact hxi
        have hs_nu : ¬ IsUnit (s_F (Φ_i y)) := hx_nu
        let e_y : (P2p k).Os (Φ_i y) ≃+* (Sp R_i).Os y :=
          RingEquiv.ofBijective (Φ_i.mapOs y) (Φ_i.bijective_mapOs y)
        have hf_nu : ¬ IsUnit (Sp.raw f y) := by
          intro hu
          have hsu : IsUnit (Φ_i.mapOs y (s_F (Φ_i y))) := by
            obtain ⟨u, hu_u, hsu_u⟩ := hs_F_i y; rw [show s_F (Φ_i y) = PSpace.poly F (Φ_i y) from rfl, hsu_u]; exact (hu_u.pow d).mul hu
          exact hs_nu (by simpa [e_y, RingEquiv.ofBijective] using hsu.map e_y.symm.toRingHom)
        exact hx_notL ((hmem_locus_i y).mpr (not_not.mp (mt (Sp.raw_unit_iff y f).mpr hf_nu)))
      · obtain ⟨j, hj⟩ := PSpace.exists_mem_relChart (Sp k) x
        have hji : j ≠ i := fun heq => hxi (heq ▸ hj)
        by_cases hwj : w ∈ PSpace.relChart (Sp k) j
        · let R_j := MvPolynomial {l : Fin 3 // l ≠ j} k
          let Φ_j := planeChartHom_p (k := k) j
          obtain ⟨y, rfl⟩ : x ∈ Φ_j.opensRange := by rw [planeChartHom_p_opensRange (k := k) j]; exact hj
          let Z_j : Set (Sp R_j) := Φ_j ⁻¹' closure ({w} : Set (P2p k))
          have hZ_cl : IsClosed Z_j := isClosed_closure.preimage Φ_j.continuous
          have hex_h : ∃ h : R_j, h ∉ y.asIdeal ∧ ∀ z ∈ Z_j, h ∈ z.asIdeal := by
            obtain ⟨U, ⟨h, rfl⟩, hyU, hUsub⟩ :=
              PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx_notL hZ_cl.isOpen_compl
            exact ⟨h, hyU, fun z hz => by
              by_contra hnot
              let z' : PrimeSpectrum R_j := z
              have hmemU : z' ∈ (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R_j)) := by
                rw [SetLike.mem_coe]
                exact (PrimeSpectrum.mem_basicOpen (R := R_j) h z').mpr hnot
              exact hUsub hmemU hz⟩
          obtain ⟨h, hh_nu, hh_van⟩ := hex_h
          let N : ℕ := d + h.totalDegree
          have hh_le : (MvPolynomial.rename Subtype.val h).totalDegree ≤ N := by
            have := MvPolynomial.totalDegree_rename_le Subtype.val h; omega
          obtain ⟨H, hH_hom, hH_chart⟩ := PSpace.exists_homogeneous_chartPoly j hh_le
          have hH_chart' : PSpace.chartPoly (R := k) j H = PSpace.relChartSpecEquiv (CommRingCat.of k) j h := by
            rw [hH_chart, PSpace.chartPoly_rename]
          have hs_H_y : PSpace.poly H (Φ_j y) = (PSpace.relX (Sp k) j (Φ_j y)) ^ N *
              (P2p k).germOs (PSpace.relChart (Sp k) j) (Φ_j y) hj (PSpace.chartPoly (R := k) j H) :=
            PSpace.poly_eq j hH_hom _ hj
          have hH_unit : IsUnit (PSpace.poly H (Φ_j y)) := by
            rw [hs_H_y]
            have hu_g : IsUnit (Φ_j.mapOs y ((P2p k).germOs (PSpace.relChart (Sp k) j) (Φ_j y) hj
                (PSpace.chartPoly (R := k) j H))) := by
              rw [hH_chart', planeChartHom_p_mapOs_relChartSpecEquiv (k := k) j h y]
              exact (Sp.raw_unit_iff y h).mpr hh_nu
            let e_yj : (P2p k).Os (Φ_j y) ≃+* (Sp R_j).Os y :=
              RingEquiv.ofBijective (Φ_j.mapOs y) (Φ_j.bijective_mapOs y)
            exact (((PSpace.isUnit_relX (Sp k) j (Φ_j y)).mpr hj).pow N).mul
              (by simpa [e_yj, RingEquiv.ofBijective] using hu_g.map e_yj.symm.toRingHom)
          obtain ⟨η_j, hη_j⟩ : w ∈ Φ_j.opensRange := by rw [planeChartHom_p_opensRange (k := k) j]; exact hwj
          have hh_eta : h ∈ η_j.asIdeal := by
            rw [← η_j.isPrime.radical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
            rintro J ⟨hPJ, hJprime⟩
            let y' : Sp R_j := ⟨J, hJprime⟩
            have hy' : y' ∈ Z_j := by
              change Φ_j y' ∈ closure ({w} : Set (P2p k))
              rw [← specializes_iff_mem_closure, ← hη_j,
                Φ_j.isOpenEmbedding.isEmbedding.specializes_iff]
              exact (PrimeSpectrum.le_iff_specializes η_j y').mp
                ((PrimeSpectrum.asIdeal_le_asIdeal η_j y').mp hPJ)
            exact hh_van y' hy'
          have hH_nu_w : ¬ IsUnit (PSpace.poly H w) := by
            have h1 : ¬ IsUnit (PSpace.poly H (Φ_j η_j)) := by
              have hpe := PSpace.poly_eq j hH_hom (Φ_j η_j) (hη_j.symm ▸ hwj)
              rw [hpe, hH_chart']
              intro hu
              have hmap := hu.map (Φ_j.mapOs η_j)
              rw [map_mul, map_pow, planeChartHom_p_mapOs_relChartSpecEquiv (k := k) j h η_j] at hmap
              rw [mul_comm] at hmap
              exact (Sp.raw_unit_iff η_j h).mp (isUnit_of_mul_unit_isUnit hmap) hh_eta
            rwa [hη_j] at h1
          obtain ⟨g_i, hg_i_ch, u_i, hu_i, hg_i_w⟩ := planeChartHom_p_poly_eq (k := k) i hH_hom w_i
          have hg_i_mem : g_i ∈ w_i.asIdeal := by
            have hraw_nu : ¬ IsUnit (Sp.raw g_i w_i) := by
              intro hu
              have hu_prod : IsUnit (Φ_i.mapOs w_i (PSpace.poly H (Φ_i w_i))) := by
                rw [hg_i_w]; exact (hu_i.pow N).mul hu
              let e_wi' : (P2p k).Os (Φ_i w_i) ≃+* (Sp R_i).Os w_i :=
                RingEquiv.ofBijective (Φ_i.mapOs w_i) (Φ_i.bijective_mapOs w_i)
              have hH_u : IsUnit (PSpace.poly H (Φ_i w_i)) := by
                simpa [e_wi', RingEquiv.ofBijective] using hu_prod.map e_wi'.symm.toRingHom
              exact hH_nu_w (hw_i ▸ hH_u)
            exact not_not.mp (mt (Sp.raw_unit_iff w_i g_i).mpr hraw_nu)
          rw [hP_eq, Ideal.mem_span_singleton] at hg_i_mem
          obtain ⟨q, hq_eq⟩ := hg_i_mem
          let M : ℕ := max N (d + q.totalDegree)
          have hNM : N ≤ M := le_max_left _ _
          have hdM : d ≤ M := (Nat.le_add_right d q.totalDegree).trans (le_max_right _ _)
          have hqM : (MvPolynomial.rename Subtype.val q).totalDegree ≤ M - d := by
            have h1 : d + q.totalDegree ≤ max N (d + q.totalDegree) := le_max_right _ _
            have h2 := MvPolynomial.totalDegree_rename_le Subtype.val q
            change (MvPolynomial.rename Subtype.val q).totalDegree ≤ max N (d + q.totalDegree) - d
            omega
          obtain ⟨Q, hQ_hom, hQ_chart⟩ := PSpace.exists_homogeneous_chartPoly i hqM
          have hQ_chart' : PSpace.chartPoly (R := k) i Q = PSpace.relChartSpecEquiv (CommRingCat.of k) i q := by
            rw [hQ_chart, PSpace.chartPoly_rename]
          have hFQ_eq : MvPolynomial.X i ^ (M - N) * H = F * Q := by
            apply poly_eq_of_chartPoly_eq (k := k) (i := i) (d := M)
            · convert (MvPolynomial.isHomogeneous_X_pow (R := k) i (M - N)).mul hH_hom using 2
              exact (Nat.sub_add_cancel hNM).symm
            · convert hF_hom.mul hQ_hom using 2
              exact (Nat.add_sub_of_le hdM).symm
            · rw [map_mul, map_pow, PSpace.chartPoly_X, PSpace.relRatio_self, one_pow, one_mul,
                map_mul, hQ_chart', hg_i_ch, hq_eq, map_mul]
              exact congrArg (· * _) hF_chart'.symm
          have hXi_ndvd_F : ¬ (MvPolynomial.X (R := k) i ∣ F) := by
            rintro ⟨F₁, rfl⟩
            have hF₁_hom : F₁.IsHomogeneous (d - 1) :=
              isHomogeneous_X_mul_plane (k := k) i (m := d - 1) (by have hd1 : (d - 1) + 1 = d := Nat.sub_add_cancel hd_ge; exact hd1.symm ▸ hF_hom)
            have hF₁_ch : PSpace.chartPoly (R := k) i F₁ = PSpace.relChartSpecEquiv (CommRingCat.of k) i f := by
              rw [map_mul, PSpace.chartPoly_X, PSpace.relRatio_self, one_mul] at hF_chart'
              exact hF_chart'
            have hf_eq_dehom : dehomPoly (k := k) i F₁ = f := by
              apply (PSpace.relChartSpecEquiv (CommRingCat.of k) i).injective
              rw [← chartPoly_eq_dehomPoly, hF₁_ch]
            have hf_deg_le : f.totalDegree ≤ d - 1 := by
              rw [← hf_eq_dehom]
              exact totalDegree_dehomPoly_le_of_isHomogeneous (k := k) i hF₁_hom
            omega
          have hXi_ndvd_H : ¬ (MvPolynomial.X (R := k) i ∣ H) := by
            rintro ⟨H₁, rfl⟩
            have h1 : PSpace.poly (MvPolynomial.X (R := k) i * H₁) (Φ_j y) =
                PSpace.relX (Sp k) i (Φ_j y) * PSpace.poly H₁ (Φ_j y) := by
              rw [map_mul, PSpace.poly_X]; rfl
            have hunit_i : IsUnit (PSpace.relX (Sp k) i (Φ_j y)) :=
              isUnit_of_mul_unit_isUnit (h1.symm ▸ hH_unit)
            exact hxi ((PSpace.isUnit_relX (Sp k) i (Φ_j y)).mp hunit_i)
          have hcancel : ∀ r : ℕ, ∀ H' Q' : MvPolynomial (Fin 3) k,
              MvPolynomial.X i ^ r * H' = F * Q' →
              ¬ (MvPolynomial.X (R := k) i ∣ F) → ¬ (MvPolynomial.X (R := k) i ∣ H') →
              ∃ Q₀ : MvPolynomial (Fin 3) k, H' = F * Q₀ := by
            intro r
            induction r with
            | zero => intro H' Q' heq _ _; exact ⟨Q', by simpa using heq⟩
            | succ r ih =>
              intro H' Q' heq hndF hndH
              have hdvd : MvPolynomial.X (R := k) i ∣ F * Q' :=
                ⟨MvPolynomial.X i ^ r * H', by rw [← heq, pow_succ', mul_assoc]⟩
              have hXiQ : MvPolynomial.X (R := k) i ∣ Q' :=
                ((mvX_prime_plane (k := k) i).dvd_or_dvd hdvd).resolve_left hndF
              obtain ⟨Q₁, rfl⟩ := hXiQ
              have heq' : MvPolynomial.X i ^ r * H' = F * Q₁ := by
                have h1 : MvPolynomial.X i * (MvPolynomial.X i ^ r * H') =
                    MvPolynomial.X i * (F * Q₁) := by
                  rw [← mul_assoc, ← pow_succ', heq]; ring
                exact mul_left_cancel₀ (MvPolynomial.X_ne_zero i) h1
              exact ih H' Q₁ heq' hndF hndH
          obtain ⟨Q₀, hHQ₀⟩ := hcancel (M - N) H Q hFQ_eq hXi_ndvd_F hXi_ndvd_H
          have hs_H_eq : PSpace.poly H (Φ_j y) = s_F (Φ_j y) * PSpace.poly Q₀ (Φ_j y) := by
            rw [hHQ₀, map_mul]; rfl
          rw [hs_H_eq] at hH_unit
          exact hx_nu (isUnit_of_mul_unit_isUnit hH_unit)
        · exact hx_nu (hunit_on_Uj_of_w_notMem j hji hwj x hj)
    · intro hxL hu
      have htop : (incl w).ker.stalk x = ⊤ := Ideal.eq_top_of_isUnit_mem _ (hs_F_mem_ker_on_locus x hxL) hu
      have hsupp : x ∈ (incl w).ker.support := (incl w).mem_support_ker x |>.mpr (locus_range w ▸ hxL)
      exact ((incl w).ker.mem_support_iff_stalk_ne_top.mp hsupp) htop
  have hspan_all : ∀ x : P2p k,
      Ideal.span {s_F x} = Ideal.span {cartierSection (incl w).ker x} := fun x => by
    by_cases hxL : x ∈ closure ({w} : Set (P2p k))
    · obtain ⟨j, hj⟩ := PSpace.exists_mem_relChart (Sp k) x
      by_cases hwj : w ∈ PSpace.relChart (Sp k) j
      · let R_j := MvPolynomial {l : Fin 3 // l ≠ j} k
        let Φ_j := planeChartHom_p (k := k) j
        obtain ⟨y, rfl⟩ : x ∈ Φ_j.opensRange := by rw [planeChartHom_p_opensRange (k := k) j]; exact hj
        obtain ⟨η_j, hη_j⟩ : w ∈ Φ_j.opensRange := by rw [planeChartHom_p_opensRange (k := k) j]; exact hwj
        obtain ⟨_, hη_ht⟩ := height_prime_eq_one_of_plane_chart (k := k) j η_j (hη_j.symm ▸ hw)
        obtain ⟨g, hg_irr, _, hη_eq⟩ :=
          @exists_irreducible_of_height_one_plane k _ j η_j.asIdeal η_j.isPrime hη_ht
        have hmem_locus_j : ∀ z : Sp R_j, Φ_j z ∈ closure ({w} : Set (P2p k)) ↔ g ∈ z.asIdeal := fun z => by
          have hsp : Φ_j z ∈ closure ({w} : Set (P2p k)) ↔ η_j ⤳ z := by
            rw [← specializes_iff_mem_closure, ← hη_j, Φ_j.isOpenEmbedding.isEmbedding.specializes_iff]
          have hsp2 : η_j ⤳ z ↔ η_j.asIdeal ≤ z.asIdeal :=
            (PrimeSpectrum.le_iff_specializes (η_j : PrimeSpectrum R_j) (z : PrimeSpectrum R_j)).symm.trans
              (PrimeSpectrum.asIdeal_le_asIdeal (η_j : PrimeSpectrum R_j) (z : PrimeSpectrum R_j))
          rw [hsp, hsp2, hη_eq, Ideal.span_singleton_le_iff_mem]
        let e_y : (P2p k).Os (Φ_j y) ≃+* (Sp R_j).Os y :=
          RingEquiv.ofBijective (Φ_j.mapOs y) (Φ_j.bijective_mapOs y)
        have hspan_cart_j : Ideal.span {cartierSection (incl w).ker (Φ_j y)} =
            Ideal.span {e_y.symm (Sp.raw g y)} := by
          rw [← hcut.stalk (Φ_j y)]
          exact ker_stalk_eq_span_of_plane_chart (k := k) hη_j hxL hη_eq
            (fun z' hz' hzeq r' => hker_gen_chart j η_j z' hz' hη_j r')
        obtain ⟨g_F, hg_F_ch, u_F, hu_F, hg_F_y⟩ := planeChartHom_p_poly_eq (k := k) j hF_hom y
        have hg_F_mem : g_F ∈ η_j.asIdeal := by
          have hs_w_mem : s_F w ∈ (incl w).ker.stalk w := by
            have hw_span := hspan_i w_i
            rw [hw_i, ← hcut.stalk w] at hw_span
            rw [← hw_span]; exact Ideal.subset_span (Set.mem_singleton _)
          have hz₀_c : incl w (genericPoint (locus w)) ∈ PSpace.relChart (Sp k) j := by
            rw [locus_generic w, ← hη_j]; exact planeChartHom_p_opensRange (k := k) j ▸ Set.mem_range_self η_j
          have h0 := (hker_gen_chart j η_j (genericPoint (locus w)) hz₀_c hη_j g_F).mp (by
            have h1 : (incl w).mapOs (genericPoint (locus w)) (s_F (incl w (genericPoint (locus w)))) = 0 := by
              have hmem0 : s_F (incl w (genericPoint (locus w))) ∈ (incl w).ker.stalk (incl w (genericPoint (locus w))) := by
                rw [locus_generic w]; exact hs_w_mem
              rw [(incl w).stalk_ker (genericPoint (locus w)), RingHom.mem_ker] at hmem0
              exact hmem0
            let e_gη : (P2p k).Os (incl w (genericPoint (locus w))) ≃+* (P2p k).Os (Φ_j η_j) :=
              osEquivOfEq ((locus_generic w).trans hη_j.symm)
            have hpeq0 : s_F (Φ_j η_j) = (PSpace.relX (Sp k) j (Φ_j η_j)) ^ d *
                (P2p k).germOs (PSpace.relChart (Sp k) j) (Φ_j η_j) (hη_j.symm ▸ hwj)
                  (PSpace.relChartSpecEquiv (CommRingCat.of k) j g_F) := by
              rw [show s_F (Φ_j η_j) = PSpace.poly F (Φ_j η_j) from rfl,
                PSpace.poly_eq j hF_hom (Φ_j η_j) (hη_j.symm ▸ hwj), hg_F_ch]
            have hsf_eq : s_F (incl w (genericPoint (locus w))) = e_gη.symm (s_F (Φ_j η_j)) := by
              apply e_gη.injective
              rw [RingEquiv.apply_symm_apply]
              have aux : ∀ {a b : P2p k} (hab : a = b), osEquivOfEq hab (s_F a) = s_F b := by
                intro a b hab; subst hab; rfl
              exact aux ((locus_generic w).trans hη_j.symm)
            have hvan0 : (incl w).mapOs (genericPoint (locus w)) (e_gη.symm (s_F (Φ_j η_j))) = 0 := by
              rw [← hsf_eq]; exact h1
            have hsf_eq2 : e_gη.symm (s_F (Φ_j η_j)) = e_gη.symm ((PSpace.relX (Sp k) j (Φ_j η_j)) ^ d) *
                (P2p k).germOs (PSpace.relChart (Sp k) j) (incl w (genericPoint (locus w))) hz₀_c
                  (PSpace.relChartSpecEquiv (CommRingCat.of k) j g_F) := by
              apply e_gη.injective
              rw [RingEquiv.apply_symm_apply, map_mul, RingEquiv.apply_symm_apply]
              have hgerm_eq : e_gη ((P2p k).germOs (PSpace.relChart (Sp k) j) (incl w (genericPoint (locus w))) hz₀_c
                  (PSpace.relChartSpecEquiv (CommRingCat.of k) j g_F)) =
                  (P2p k).germOs (PSpace.relChart (Sp k) j) (Φ_j η_j) (hη_j.symm ▸ hwj)
                    (PSpace.relChartSpecEquiv (CommRingCat.of k) j g_F) := by
                have aux : ∀ {a b : P2p k} (hab : a = b) (ha : a ∈ PSpace.relChart (Sp k) j) (hb : b ∈ PSpace.relChart (Sp k) j),
                    osEquivOfEq hab ((P2p k).germOs (PSpace.relChart (Sp k) j) a ha
                      (PSpace.relChartSpecEquiv (CommRingCat.of k) j g_F)) =
                    (P2p k).germOs (PSpace.relChart (Sp k) j) b hb
                      (PSpace.relChartSpecEquiv (CommRingCat.of k) j g_F) := by
                  intro a b hab; subst hab; intro ha hb; rfl
                exact aux ((locus_generic w).trans hη_j.symm) _ _
              rw [hgerm_eq]
              exact hpeq0
            rw [hsf_eq2, map_mul] at hvan0
            have hrel_unit : IsUnit ((incl w).mapOs (genericPoint (locus w)) (e_gη.symm ((PSpace.relX (Sp k) j (Φ_j η_j)) ^ d))) :=
              (((PSpace.isUnit_relX (Sp k) j (Φ_j η_j)).mpr (hη_j.symm ▸ hwj)).pow d |>.map e_gη.symm.toRingHom).map _
            rcases hrel_unit with ⟨u, hu⟩
            have hprod0 : (u : (locus w).Os (genericPoint (locus w))) *
                (incl w).mapOs (genericPoint (locus w))
                  ((P2p k).germOs (PSpace.relChart (Sp k) j) (incl w (genericPoint (locus w))) hz₀_c
                    (PSpace.relChartSpecEquiv (CommRingCat.of k) j g_F)) = 0 := by
              rw [hu]; exact hvan0
            exact (mul_eq_zero.mp hprod0).resolve_left u.ne_zero)
          exact h0
        rw [hη_eq, Ideal.mem_span_singleton] at hg_F_mem
        obtain ⟨b, hb_eq⟩ := hg_F_mem
        have hb_notMem : b ∉ y.asIdeal := by
          intro hby
          have hrad_eq : (Ideal.span ({g * b} : Set R_j)).radical = (Ideal.span ({g} : Set R_j)).radical := by
            have hZ_eq : PrimeSpectrum.zeroLocus ((Ideal.span ({g * b} : Set R_j) : Ideal R_j) : Set R_j) =
                PrimeSpectrum.zeroLocus ((Ideal.span ({g} : Set R_j) : Ideal R_j) : Set R_j) := by
              ext z
              simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
              have : z.asIdeal.IsPrime := z.isPrime
              let zM : Sp (MvPolynomial {l : Fin 3 // l ≠ j} k) := z
              obtain ⟨g_z, hg_z_ch, u_z, hu_z, hsu_z⟩ := planeChartHom_p_poly_eq (k := k) j hF_hom zM
              let e_z : (P2p k).Os (Φ_j zM) ≃+* (Sp (MvPolynomial {l : Fin 3 // l ≠ j} k)).Os zM :=
                RingEquiv.ofBijective (Φ_j.mapOs zM) (Φ_j.bijective_mapOs zM)
              have hgf_z : g_z = g * b := by
                apply (PSpace.relChartSpecEquiv (CommRingCat.of k) j).injective
                rw [← hg_z_ch, hg_F_ch, hb_eq]
              have hraw_eq : Φ_j.mapOs zM (s_F (Φ_j zM)) = u_z ^ d * Sp.raw (R := MvPolynomial {l : Fin 3 // l ≠ j} k) (g * b) zM := by
                change Φ_j.mapOs zM (PSpace.poly F (Φ_j zM)) = _
                rw [hsu_z, hgf_z, map_mul, Pi.mul_apply]
              have hiff_u : IsUnit (s_F (Φ_j zM)) ↔ g * b ∉ zM.asIdeal := by
                constructor
                · intro hu hgb
                  have h1 : IsUnit (Φ_j.mapOs zM (s_F (Φ_j zM))) := hu.map (Φ_j.mapOs zM)
                  rw [hraw_eq] at h1
                  have h2 : IsUnit (Sp.raw (R := MvPolynomial {l : Fin 3 // l ≠ j} k) (g * b) zM * u_z ^ d) := by
                    rwa [mul_comm] at h1
                  exact ((Sp.raw_unit_iff zM (g * b)).mp (isUnit_of_mul_unit_isUnit h2)) hgb
                · intro hngb
                  have hraw_u : IsUnit (Sp.raw (R := MvPolynomial {l : Fin 3 // l ≠ j} k) (g * b) zM) :=
                    (Sp.raw_unit_iff zM (g * b)).mpr hngb
                  have h1 : IsUnit (Φ_j.mapOs zM (s_F (Φ_j zM))) := by rw [hraw_eq]; exact (hu_z.pow d).mul hraw_u
                  simpa [e_z, RingEquiv.ofBijective] using h1.map e_z.symm.toRingHom
              change g * b ∈ zM.asIdeal ↔ g ∈ zM.asIdeal
              rw [← hmem_locus_j zM, ← hnot_unit_iff_locus (Φ_j zM), hiff_u, not_not]
            rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
              ← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hZ_eq]
          have hpow : ∃ m : ℕ, 1 ≤ m ∧ ∃ c : R_j, g ^ m = (g * b) * c := by
            have hg_rad : g ∈ (Ideal.span ({g * b} : Set R_j)).radical := by
              rw [hrad_eq, Ideal.mem_radical_iff]
              exact ⟨1, by rw [pow_one]; exact Ideal.subset_span (Set.mem_singleton g)⟩
            obtain ⟨m, hm⟩ := hg_rad
            have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
              rw [h0, pow_zero, Ideal.mem_span_singleton] at hm
              obtain ⟨c', hc'⟩ := hm
              exact hg_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨b * c', (mul_assoc g b c').symm.trans hc'.symm⟩))
            exact ⟨m, hm1, Ideal.mem_span_singleton.mp hm⟩
          obtain ⟨m, hm1, c, hc⟩ := hpow
          have hstep : ∀ t : ℕ, (∃ c' : R_j, g ^ t = b * c') → IsUnit b ∨ g ∣ b := by
            intro t
            induction t with
            | zero =>
              rintro ⟨c', hc'⟩
              rw [pow_zero] at hc'
              exact Or.inl (isUnit_iff_exists_inv.mpr ⟨c', hc'.symm⟩)
            | succ t ih =>
              rintro ⟨c', hc'⟩
              rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr).dvd_or_dvd
                  (show g ∣ b * c' from ⟨g ^ t, by rw [← hc']; exact pow_succ' g t⟩) with ⟨q, hq⟩ | ⟨q, hq⟩
              · exact Or.inr ⟨q, hq⟩
              · rw [hq] at hc'
                have h3 : g ^ t = b * q := by
                  have : g * g ^ t = g * (b * q) :=
                    calc g * g ^ t = g ^ (t + 1) := (pow_succ' g t).symm
                      _ = b * (g * q) := hc'
                      _ = (b * g) * q := (mul_assoc b g q).symm
                      _ = (g * b) * q := by rw [mul_comm b g]
                      _ = g * (b * q) := mul_assoc g b q
                  exact mul_left_cancel₀ hg_irr.ne_zero this
                exact ih ⟨q, h3⟩
          rcases hstep (m - 1) ⟨c, by
            have h1 : g * g ^ (m - 1) = g * (b * c) :=
              calc g * g ^ (m - 1) = g ^ (m - 1 + 1) := (pow_succ' g (m - 1)).symm
                _ = g ^ m := by rw [Nat.sub_add_cancel hm1]
                _ = (g * b) * c := hc
                _ = g * (b * c) := mul_assoc g b c
            exact mul_left_cancel₀ hg_irr.ne_zero h1⟩ with hub | ⟨b', hb'⟩
          · exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hby hub)
          · have hgF_sq : g_F = g * g * b' := by rw [hb_eq, hb']; ring
            let e_wi : (P2p k).Os w ≃+* (Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)).Os w_i :=
              (osEquivOfEq hw_i.symm).trans (RingEquiv.ofBijective (Φ_i.mapOs w_i) (Φ_i.bijective_mapOs w_i))
            let e_η : (P2p k).Os w ≃+* (Sp (MvPolynomial {l : Fin 3 // l ≠ j} k)).Os η_j :=
              (osEquivOfEq hη_j.symm).trans (RingEquiv.ofBijective (Φ_j.mapOs η_j) (Φ_j.bijective_mapOs η_j))
            have hmax_wi : Ideal.span {Sp.raw f w_i} = IsLocalRing.maximalIdeal ((Sp R_i).Os w_i) := by
              apply le_antisymm
              · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal]
                have h1 : ¬ IsUnit (Sp.raw (R := R_i) f w_i) := by
                  rw [Sp.raw_unit_iff, not_not, hP_eq]; exact Ideal.subset_span (Set.mem_singleton f)
                exact h1
              · intro a ha
                obtain ⟨⟨r, s⟩, hrsa⟩ := IsLocalization.surj w_i.asIdeal.primeCompl a
                have hrP : r ∈ w_i.asIdeal := by
                  by_contra hnr
                  have hu : IsUnit a := by
                    obtain ⟨u, hu⟩ := (IsLocalization.AtPrime.isUnit_to_map_iff ((Sp R_i).Os w_i) w_i.asIdeal r).mpr hnr
                    exact isUnit_iff_exists_inv.mpr ⟨algebraMap R_i ((Sp R_i).Os w_i) (s : R_i) * (u⁻¹ : _),
                      by rw [← mul_assoc, hrsa, ← hu, Units.mul_inv]⟩
                  exact (show ¬ IsUnit a from (IsLocalRing.mem_maximalIdeal _).mp ha) hu
                rw [hP_eq, Ideal.mem_span_singleton] at hrP
                obtain ⟨q, rfl⟩ := hrP
                rw [Ideal.mem_span_singleton]
                refine ⟨IsLocalization.mk' ((Sp R_i).Os w_i) q s, ?_⟩
                have h1 : Sp.raw (R := R_i) f w_i * IsLocalization.mk' ((Sp R_i).Os w_i) q s =
                    IsLocalization.mk' ((Sp R_i).Os w_i) (f * q) s := by
                  change algebraMap R_i ((Sp R_i).Os w_i) f * IsLocalization.mk' ((Sp R_i).Os w_i) q s =
                    IsLocalization.mk' ((Sp R_i).Os w_i) (f * q) s
                  exact IsLocalization.mul_mk'_eq_mk'_of_mul (S := (Sp R_i).Os w_i) (M := w_i.asIdeal.primeCompl) f q s
                obtain ⟨us, hus⟩ := (IsLocalization.AtPrime.isUnit_to_map_iff ((Sp R_i).Os w_i) w_i.asIdeal (s : R_i)).mpr s.2
                have hmul : a * algebraMap R_i ((Sp R_i).Os w_i) (s : R_i) =
                    Sp.raw (R := R_i) f w_i * IsLocalization.mk' ((Sp R_i).Os w_i) q s *
                      algebraMap R_i ((Sp R_i).Os w_i) (s : R_i) := by
                  rw [mul_assoc, IsLocalization.mk'_spec]
                  change a * algebraMap R_i ((Sp R_i).Os w_i) (s : R_i) =
                    algebraMap R_i ((Sp R_i).Os w_i) f * algebraMap R_i ((Sp R_i).Os w_i) q
                  rw [← map_mul]; exact hrsa
                have hus' : (us : (Sp R_i).Os w_i) = algebraMap R_i ((Sp R_i).Os w_i) (s : R_i) := hus
                rw [← hus'] at hmul
                exact mul_right_cancel₀ us.ne_zero hmul
            have hs_w_span : Ideal.span {s_F w} = IsLocalRing.maximalIdeal ((P2p k).Os w) := by
              have h1 : Ideal.span {s_F w} = Ideal.span {e_wi.symm (Sp.raw f w_i)} := by
                obtain ⟨u_w, hu_w, hsu_w⟩ := hs_F_i w_i
                have hsu : s_F w = e_wi.symm (u_w ^ d) * e_wi.symm (Sp.raw (R := R_i) f w_i) := by
                  apply e_wi.injective
                  rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
                  change Φ_i.mapOs w_i (osEquivOfEq hw_i.symm (s_F w)) = u_w ^ d * Sp.raw (R := R_i) f w_i
                  have h1' : osEquivOfEq hw_i.symm (s_F w) = s_F (Φ_i w_i) := by
                    have aux : ∀ {a b : P2p k} (hab : b = a), osEquivOfEq hab (s_F b) = s_F a := by
                      intro a b hab; subst hab; rfl
                    exact aux hw_i.symm
                  rw [h1']; exact hsu_w
                rw [hsu]
                have hu_rel : IsUnit (e_wi.symm (u_w ^ d)) := (hu_w.pow d).map e_wi.symm.toRingHom
                let u : ((P2p k).Os w)ˣ := hu_rel.unit
                have hu : (u : (P2p k).Os w) = e_wi.symm (u_w ^ d) := hu_rel.unit_spec
                ext z'
                rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← hu]
                constructor
                · rintro ⟨c, rfl⟩; exact ⟨(u : (P2p k).Os w) * c, by rw [mul_comm (u : (P2p k).Os w) (e_wi.symm (Sp.raw f w_i)), mul_assoc]⟩
                · rintro ⟨c, rfl⟩; exact ⟨(u⁻¹ : ((P2p k).Os w)ˣ).val * c, by
                    rw [mul_comm (u : (P2p k).Os w) (e_wi.symm (Sp.raw f w_i)), mul_assoc,
                      ← mul_assoc (u : (P2p k).Os w), u.mul_inv, one_mul]⟩
              have h2 : Ideal.map e_wi.symm.toRingHom (IsLocalRing.maximalIdeal ((Sp R_i).Os w_i)) =
                  IsLocalRing.maximalIdeal ((P2p k).Os w) := by
                ext z'
                rw [Ideal.mem_map_iff_of_surjective e_wi.symm.toRingHom e_wi.symm.surjective]
                constructor
                · rintro ⟨a, ha, rfl⟩
                  rw [IsLocalRing.mem_maximalIdeal] at ha ⊢
                  have ha' : ¬ IsUnit a := ha
                  intro hu
                  have hu' := hu.map e_wi.toRingHom
                  change IsUnit (e_wi (e_wi.symm a)) at hu'
                  rw [e_wi.apply_symm_apply] at hu'
                  exact ha' hu'
                · intro hz'
                  refine ⟨e_wi z', ?_, e_wi.symm_apply_apply z'⟩
                  rw [IsLocalRing.mem_maximalIdeal]
                  have hz'' : ¬ IsUnit z' := (IsLocalRing.mem_maximalIdeal _).mp hz'
                  intro hu
                  have h1 := hu.map e_wi.symm.toRingHom
                  change IsUnit (e_wi.symm (e_wi z')) at h1
                  rw [e_wi.symm_apply_apply] at h1
                  exact hz'' h1
              rw [h1, ← h2, ← hmax_wi, Ideal.map_span, Set.image_singleton]; rfl
            have hmax_w : IsLocalRing.maximalIdeal ((P2p k).Os w) = (incl w).ker.stalk w := by
              have hw_span := hspan_i w_i
              rw [hw_i, ← hcut.stalk w] at hw_span
              exact hs_w_span.symm.trans hw_span
            have hs_w_not_sq : s_F w ∉ IsLocalRing.maximalIdeal ((P2p k).Os w) ^ 2 := by
              intro hmem_sq
              let m := IsLocalRing.maximalIdeal ((P2p k).Os w)
              have hm_eq : m = Ideal.span {s_F w} := hs_w_span.symm
              have hs_in_m : s_F w ∈ m := hm_eq ▸ Ideal.subset_span (Set.mem_singleton _)
              have hm_fg : m.FG := hm_eq ▸ Submodule.fg_span_singleton (s_F w)
              have hm_le : m ≤ (Ideal.span {s_F w}) • m := by
                conv_lhs => rw [hm_eq]
                rw [Ideal.span_singleton_le_iff_mem]
                have hsq : s_F w ∈ m * m := by rw [← sq]; exact hmem_sq
                have hmul_eq : m * m = (Ideal.span {s_F w}) * m := by rw [hm_eq]
                have hx' : s_F w ∈ (Ideal.span {s_F w}) * m := hmul_eq ▸ hsq
                exact hx'
              have hm_bot : m = ⊥ :=
                Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {s_F w}) m hm_fg hm_le
                  (by
                    intro x hx
                    rw [Ideal.mem_jacobson_bot]
                    intro y
                    by_contra hnu
                    have hxm : x ∈ m := hm_eq.symm ▸ hx
                    have hm1' : x * y + 1 ∈ m := (IsLocalRing.mem_maximalIdeal _).mpr hnu
                    have hxy : x * y ∈ m := m.mul_mem_right y hxm
                    have h1m : (1 : (P2p k).Os w) ∈ m := by simpa using m.sub_mem hm1' hxy
                    exact ((IsLocalRing.mem_maximalIdeal _).mp h1m) isUnit_one)
              have hs0 : s_F w = 0 := by
                have : s_F w ∈ (⊥ : Ideal ((P2p k).Os w)) := hm_bot ▸ hs_in_m
                exact Ideal.mem_bot.mp this
              exact (mem_nonZeroDivisors_iff_ne_zero.mp (hs_F_ne0 w)) hs0
            have hgF_mem_sq : Sp.raw (R := MvPolynomial {l : Fin 3 // l ≠ j} k) g_F η_j ∈
                IsLocalRing.maximalIdeal ((Sp (MvPolynomial {l : Fin 3 // l ≠ j} k)).Os η_j) ^ 2 := by
              rw [sq, hgF_sq, map_mul, map_mul, mul_assoc]
              have hg_mem : Sp.raw (R := MvPolynomial {l : Fin 3 // l ≠ j} k) g η_j ∈
                  IsLocalRing.maximalIdeal ((Sp (MvPolynomial {l : Fin 3 // l ≠ j} k)).Os η_j) := by
                rw [IsLocalRing.mem_maximalIdeal]
                have h1 : ¬ IsUnit (Sp.raw (R := MvPolynomial {l : Fin 3 // l ≠ j} k) g η_j) := by
                  rw [Sp.raw_unit_iff]; rw [not_not, hη_eq]
                  exact Ideal.subset_span (Set.mem_singleton g)
                exact h1
              exact Ideal.mul_mem_mul hg_mem (Ideal.mul_mem_right _ _ hg_mem)
            obtain ⟨g_η, hg_η_ch, u_η, hu_η, hsu_η⟩ := planeChartHom_p_poly_eq (k := k) j hF_hom η_j
            have hgη_eq : g_η = g_F := by
              apply (PSpace.relChartSpecEquiv (CommRingCat.of k) j).injective
              rw [← hg_η_ch, hg_F_ch]
            rw [hgη_eq] at hsu_η
            have h1' : osEquivOfEq hη_j.symm (s_F w) = s_F (Φ_j η_j) := by
              have aux : ∀ {a b : P2p k} (hab : b = a), osEquivOfEq hab (s_F b) = s_F a := by
                intro a b hab; subst hab; rfl
              exact aux hη_j.symm
            have hm_eq_e : IsLocalRing.maximalIdeal ((P2p k).Os w) =
                Ideal.map e_η.symm.toRingHom (IsLocalRing.maximalIdeal ((Sp (MvPolynomial {l : Fin 3 // l ≠ j} k)).Os η_j)) := by
              ext z'
              constructor
              · intro hz'
                rw [Ideal.mem_map_iff_of_surjective e_η.symm.toRingHom e_η.symm.surjective]
                refine ⟨e_η z', ?_, e_η.symm_apply_apply z'⟩
                have hz'' : ¬ IsUnit z' := (IsLocalRing.mem_maximalIdeal _).mp hz'
                rw [IsLocalRing.mem_maximalIdeal]
                intro hu
                have hu' := hu.map e_η.symm.toRingHom
                change IsUnit (e_η.symm (e_η z')) at hu'
                rw [e_η.symm_apply_apply] at hu'
                exact hz'' hu'
              · intro hz'
                rw [Ideal.mem_map_iff_of_surjective e_η.symm.toRingHom e_η.symm.surjective] at hz'
                rcases hz' with ⟨a, ha, rfl⟩
                have ha' : ¬ IsUnit a := (IsLocalRing.mem_maximalIdeal _).mp ha
                rw [IsLocalRing.mem_maximalIdeal]
                intro hu
                have hu' := hu.map e_η.toRingHom
                change IsUnit (e_η (e_η.symm a)) at hu'
                rw [e_η.apply_symm_apply] at hu'
                exact ha' hu'
            have hsq_eq_e : IsLocalRing.maximalIdeal ((P2p k).Os w) ^ 2 =
                Ideal.map e_η.symm.toRingHom (IsLocalRing.maximalIdeal ((Sp (MvPolynomial {l : Fin 3 // l ≠ j} k)).Os η_j) ^ 2) := by
              rw [hm_eq_e, Ideal.map_pow]
            have he_sf : e_η (s_F w) = u_η ^ d * Sp.raw (R := MvPolynomial {l : Fin 3 // l ≠ j} k) g_F η_j := by
              change Φ_j.mapOs η_j (osEquivOfEq hη_j.symm (s_F w)) = _
              rw [h1']; exact hsu_η
            have he_mem : e_η (s_F w) ∈ IsLocalRing.maximalIdeal ((Sp (MvPolynomial {l : Fin 3 // l ≠ j} k)).Os η_j) ^ 2 := by
              rw [he_sf]
              exact Ideal.mul_mem_left _ _ hgF_mem_sq
            have he_mem' : s_F w ∈
                Ideal.map e_η.symm.toRingHom (IsLocalRing.maximalIdeal ((Sp (MvPolynomial {l : Fin 3 // l ≠ j} k)).Os η_j) ^ 2) := by
              have h_id : s_F w = e_η.symm.toRingHom (e_η (s_F w)) := (e_η.symm_apply_apply (s_F w)).symm
              rw [h_id]
              exact Ideal.mem_map_of_mem e_η.symm.toRingHom he_mem
            exact hs_w_not_sq (hsq_eq_e ▸ he_mem')
        have hub : IsUnit (Sp.raw b y) := (Sp.raw_unit_iff y b).mpr hb_notMem
        have hu_rel : IsUnit ((PSpace.relX (Sp k) j (Φ_j y)) ^ d) :=
          ((PSpace.isUnit_relX (Sp k) j (Φ_j y)).mpr hj).pow d
        have hspan_sF : Ideal.span {s_F (Φ_j y)} = Ideal.span {e_y.symm (Sp.raw g y)} := by
          have hsu : s_F (Φ_j y) = e_y.symm (u_F ^ d) * (e_y.symm (Sp.raw (R := R_j) b y) * e_y.symm (Sp.raw (R := R_j) g y)) := by
            apply e_y.injective
            rw [map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
            change Φ_j.mapOs y (PSpace.poly F (Φ_j y)) = _
            rw [hg_F_y, hb_eq, map_mul, Pi.mul_apply, mul_comm (Sp.raw (R := R_j) g y) (Sp.raw (R := R_j) b y)]
          have hu_b : IsUnit (e_y.symm (Sp.raw (R := R_j) b y)) := hub.map e_y.symm.toRingHom
          rw [hsu]
          have hu_yb : IsUnit (e_y.symm (u_F ^ d) * e_y.symm (Sp.raw (R := R_j) b y)) :=
            ((hu_F.pow d).map e_y.symm.toRingHom).mul hu_b
          rcases hu_yb with ⟨u, hu⟩
          ext z'
          rw [← mul_assoc, Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← hu]
          constructor
          · rintro ⟨c, rfl⟩; exact ⟨(u : (P2p k).Os (Φ_j y)) * c, by rw [mul_comm (u : (P2p k).Os (Φ_j y)) (e_y.symm (Sp.raw g y)), mul_assoc]⟩
          · rintro ⟨c, rfl⟩; exact ⟨(u⁻¹ : ((P2p k).Os (Φ_j y))ˣ).val * c, by
              rw [mul_comm (u : (P2p k).Os (Φ_j y)) (e_y.symm (Sp.raw g y)), mul_assoc,
                ← mul_assoc (u : (P2p k).Os (Φ_j y)), u.mul_inv, one_mul]⟩
        rw [hspan_sF, ← hspan_cart_j]
      · exfalso
        obtain ⟨y, rfl⟩ : x ∈ (planeChartHom_p (k := k) j).opensRange := by
          rw [planeChartHom_p_opensRange (k := k) j]; exact hj
        have hnu : ¬ IsUnit (s_F (planeChartHom_p (k := k) j y)) := fun hu => by
          have hw_span := hspan_i w_i; rw [hw_i, ← hcut.stalk w] at hw_span
          have hw_mem : s_F w ∈ (incl w).ker.stalk w := by rw [← hw_span]; exact Ideal.subset_span (Set.mem_singleton _)
          have hz₀_van : (incl w).rawMap s_F (genericPoint (locus w)) = 0 := by
            have hmem0 : s_F (incl w (genericPoint (locus w))) ∈ (incl w).ker.stalk (incl w (genericPoint (locus w))) := by
              rw [locus_generic w]; exact hw_mem
            rw [(incl w).stalk_ker (genericPoint (locus w)), RingHom.mem_ker] at hmem0
            exact hmem0
          let z0 : locus w := Classical.choose (show planeChartHom_p (k := k) j y ∈ Set.range (incl w) from (locus_range w).symm ▸ hxL)
          have hz0_eq : incl w z0 = planeChartHom_p (k := k) j y := Classical.choose_spec (show planeChartHom_p (k := k) j y ∈ Set.range (incl w) from (locus_range w).symm ▸ hxL)
          have hz_van : (incl w).rawMap s_F z0 = 0 :=
            raw_eq_zero_of_eq_zero_genericPoint (hs_F_reg.pull (incl w)) hz₀_van z0
          have hmem_z : s_F (planeChartHom_p (k := k) j y) ∈ (incl w).ker.stalk (planeChartHom_p (k := k) j y) := by
            rw [← hz0_eq, (incl w).stalk_ker z0, RingHom.mem_ker]; exact hz_van
          have htop : (incl w).ker.stalk (planeChartHom_p (k := k) j y) = ⊤ :=
            Ideal.eq_top_of_isUnit_mem _ hmem_z hu
          have hsupp : planeChartHom_p (k := k) j y ∈ (incl w).ker.support :=
            (incl w).mem_support_ker _ |>.mpr (locus_range w ▸ hxL)
          exact ((incl w).ker.mem_support_iff_stalk_ne_top.mp hsupp) htop
        exact hnu (hunit_on_Uj_of_w_notMem j (fun heq => hwj (heq ▸ hi)) hwj _ hj)
    · have hnot_supp : x ∉ (incl w).ker.support := fun hmem =>
        hxL (locus_range w ▸ ((incl w).mem_support_ker x).mp hmem)
      have htop1 : (incl w).ker.stalk x = ⊤ := by
        by_contra hne
        exact hnot_supp ((incl w).ker.mem_support_iff_stalk_ne_top.mpr hne)
      have hu_s : IsUnit (s_F x) := not_not.mp (mt (hnot_unit_iff_locus x).mp hxL)
      rw [← hcut.stalk x, htop1, Ideal.span_singleton_eq_top.mpr hu_s]
  exact ⟨d, hd_ge, isomorphic_of_same_span_plane hs_F_reg hcut.reg hs_F_ne0 hspan_all⟩

private lemma finrank_homog_fin3_p (d : ℕ) :
    2 * Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k d) = (d + 1) * (d + 2) := by
  let eval2H : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 2) k :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2), 0]
  let eval2 : MvPolynomial (Fin 3) k →ₗ[k] MvPolynomial (Fin 2) k :=
    { toFun := eval2H
      map_add' := map_add _
      map_smul' := fun c p => by
        simp only [RingHom.id_apply, MvPolynomial.smul_eq_C_mul, map_mul]
        exact congrArg (· * eval2H p) (MvPolynomial.eval₂Hom_C _ _ c) }
  have heval2_X2 : eval2 (MvPolynomial.X (2 : Fin 3)) = 0 := MvPolynomial.eval₂Hom_X' _ _ _
  have heval2_monom : ∀ (e : Fin 3 →₀ ℕ) (c : k),
      eval2 (MvPolynomial.monomial e c) =
        if e 2 = 0 then
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1)) c
        else 0 := fun e c => by
    change eval2H (MvPolynomial.monomial e c) = _
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype e (fun n m => ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2), 0] n ^ m) (fun _ => pow_zero _), Fin.prod_univ_three]
    change MvPolynomial.C c * (MvPolynomial.X (R := k) (0 : Fin 2) ^ e 0 *
        MvPolynomial.X (R := k) (1 : Fin 2) ^ e 1 * (0 : MvPolynomial (Fin 2) k) ^ e 2) = _
    by_cases he2 : e 2 = 0
    · simp only [he2, ↓reduceIte, pow_zero, mul_one, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1))
          (fun n m => MvPolynomial.X (R := k) n ^ m) (fun _ => pow_zero _), Fin.prod_univ_two,
        Finsupp.coe_add, Finsupp.single_apply, Pi.add_apply,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        ite_eq_right (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
    · simp only [he2, ↓reduceIte, zero_pow he2, mul_zero]
  have hV_fin : ∀ m : ℕ,
      Module.finrank k (Submodule.span k (Set.range (fun a : Fin (m + 1) =>
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) (m - a.1)) (1 : k)))) = m + 1 := by
    intro m
    let v : Fin (m + 1) → MvPolynomial (Fin 2) k := fun a =>
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) (m - a.1)) (1 : k)
    have hli : LinearIndependent k v := by
      rw [linearIndependent_iff']
      intro t c hsum a ha
      have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) (m - a.1))) hsum
      simp only [MvPolynomial.coeff_sum] at hcoeff
      have h0 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) (m - a.1))
          (0 : MvPolynomial (Fin 2) k) = 0 := map_zero (MvPolynomial.coeffAddMonoidHom _)
      rw [h0] at hcoeff
      have hterm : ∀ b : Fin (m + 1),
          MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) (m - a.1)) (c b • v b) =
            if b = a then c b else 0 := fun b => by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        have hiff : Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) (m - a.1) =
            Finsupp.single (0 : Fin 2) b.1 + Finsupp.single (1 : Fin 2) (m - b.1) ↔ b = a := by
          constructor
          · intro h
            have h0' := congrFun (congrArg DFunLike.coe h) 0
            simp at h0'
            exact Fin.ext h0'.symm
          · intro h; subst h; rfl
        by_cases hba : b = a
        · simp only [hba, ↓reduceIte, MvPolynomial.coeff_monomial]
        · simp only [hba, ↓reduceIte, MvPolynomial.coeff_monomial]
          split_ifs with hc
          · exact (hba (hiff.mp hc.symm)).elim
          · rfl
      rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_ite_eq'] at hcoeff
      simpa [ha] using hcoeff
    simpa [v] using finrank_span_eq_card hli
  have hstep : ∀ m : ℕ,
      Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k (m + 1)) =
        Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k m) + (m + 2) := by
    intro m
    let mulX2 : MvPolynomial.homogeneousSubmodule (Fin 3) k m →ₗ[k]
        MvPolynomial.homogeneousSubmodule (Fin 3) k (m + 1) :=
      { toFun := fun p => ⟨MvPolynomial.X (R := k) (2 : Fin 3) * p.1, by
          rw [MvPolynomial.mem_homogeneousSubmodule, add_comm]
          exact (MvPolynomial.isHomogeneous_X k (2 : Fin 3)).mul
            ((MvPolynomial.mem_homogeneousSubmodule m p.1).mp p.2)⟩
        map_add' := fun p q => Subtype.ext (mul_add _ _ _)
        map_smul' := fun c p => Subtype.ext (mul_smul_comm _ _ _) }
    let ev : MvPolynomial.homogeneousSubmodule (Fin 3) k (m + 1) →ₗ[k] MvPolynomial (Fin 2) k :=
      eval2.comp (Submodule.subtype _)
    have hmul_inj : Function.Injective mulX2 := fun p q h =>
      Subtype.ext (mul_left_cancel₀ (MvPolynomial.X_ne_zero (2 : Fin 3)) (congrArg Subtype.val h))
    have hker_eq : LinearMap.ker ev = LinearMap.range mulX2 := by
      ext p
      simp only [LinearMap.mem_ker, LinearMap.mem_range, ev, LinearMap.comp_apply, Submodule.subtype_apply]
      constructor
      · intro hp0
        let D : MvPolynomial (Fin 3) k :=
          ∑ e ∈ p.1.support, MvPolynomial.monomial (e - Finsupp.single (2 : Fin 3) 1) (p.1.coeff e)
        have hD_eq : p.1 = MvPolynomial.X (R := k) (2 : Fin 3) * D := by
          have hcoeff_e2 : ∀ e ∈ p.1.support, e 2 ≠ 0 := by
            intro e he he2
            have hsum : eval2 p.1 = ∑ e' ∈ p.1.support, eval2 (MvPolynomial.monomial e' (p.1.coeff e')) := by
              conv_lhs => rw [p.1.as_sum]; rw [map_sum]
            let d0 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1)
            have hc := congrArg (MvPolynomial.coeff d0) (hsum.symm.trans hp0)
            simp only [MvPolynomial.coeff_sum] at hc
            have h0 : MvPolynomial.coeff d0 (0 : MvPolynomial (Fin 2) k) = 0 := map_zero (MvPolynomial.coeffAddMonoidHom d0)
            rw [h0, Finset.sum_eq_single e] at hc
            · simp [heval2_monom e, he2, MvPolynomial.coeff_monomial, d0] at hc
              exact (MvPolynomial.mem_support_iff.mp he) hc
            · intro e' he' hne'
              simp only [heval2_monom e']
              split_ifs with h1
              · simp only [MvPolynomial.coeff_monomial]
                split_ifs with h2
                · exfalso; apply hne'
                  have h0' := congrFun (congrArg DFunLike.coe h2) 0
                  have h1' := congrFun (congrArg DFunLike.coe h2) 1
                  simp [d0] at h0' h1'
                  ext j; fin_cases j <;> simp [he2, h1, h0', h1']
                · rfl
              · exact map_zero (MvPolynomial.coeffAddMonoidHom d0)
            · intro hnot; exact (hnot he).elim
          conv_lhs => rw [p.1.as_sum]
          dsimp only [D]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he => ?_
          have he2 : e 2 ≠ 0 := hcoeff_e2 e he
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          refine congrArg (fun s => MvPolynomial.monomial s (p.1.coeff e)) ?_
          ext j; by_cases hj : j = (2 : Fin 3)
          · subst hj; simp; omega
          · simp [hj]
        have hD_hom : D.IsHomogeneous m := by
          have h1 : (MvPolynomial.X (R := k) (2 : Fin 3) * D).IsHomogeneous (m + 1) :=
            hD_eq ▸ (MvPolynomial.mem_homogeneousSubmodule (m + 1) p.1).mp p.2
          exact isHomogeneous_X_mul_plane (k := k) (2 : Fin 3) h1
        exact ⟨⟨D, (MvPolynomial.mem_homogeneousSubmodule m D).mpr hD_hom⟩, Subtype.ext hD_eq.symm⟩
      · rintro ⟨q, rfl⟩
        change eval2H (MvPolynomial.X (R := k) (2 : Fin 3) * q.1) = 0
        rw [map_mul, show eval2H (MvPolynomial.X (2 : Fin 3)) = 0 from heval2_X2, zero_mul]
    have hrange_le : LinearMap.range ev ≤
        Submodule.span k (Set.range (fun a : Fin (m + 2) =>
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) (m + 1 - a.1)) (1 : k))) := by
      rintro _ ⟨p, rfl⟩
      change eval2 p.1 ∈ _
      have hsum : eval2 p.1 = ∑ e ∈ p.1.support, eval2 (MvPolynomial.monomial e (p.1.coeff e)) := by
        conv_lhs => rw [p.1.as_sum]; rw [map_sum]
      rw [hsum]
      refine Submodule.sum_mem _ fun e he => ?_
      have hdeg : e 0 + e 1 + e 2 = m + 1 := by
        have hne : p.1.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        have hm := (MvPolynomial.mem_homogeneousSubmodule (m + 1) p.1).mp p.2 hne
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hm
      by_cases he2 : e 2 = 0
      · rw [heval2_monom e, ite_eq_left he2]
        have he1 : e 1 = m + 1 - e 0 := by omega
        have hsm : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1)) (p.1.coeff e) =
            p.1.coeff e • MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (m + 1 - e 0)) (1 : k) := by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, he1]
        rw [hsm]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e 0, by omega⟩, rfl⟩)
      · rw [heval2_monom e, ite_eq_right he2]
        exact Submodule.zero_mem _
    let ev' : MvPolynomial.homogeneousSubmodule (Fin 3) k (m + 1) →ₗ[k]
        Submodule.span k (Set.range (fun a : Fin (m + 2) =>
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) (m + 1 - a.1)) (1 : k))) :=
      LinearMap.codRestrict _ ev (fun p => hrange_le ⟨p, rfl⟩)
    have hev'_surj : Function.Surjective ev' := by
      rintro ⟨y, hy⟩
      refine Submodule.span_induction
        (p := fun y hy => ∃ p, ev' p = ⟨y, hy⟩)
        (fun z hz => by
          obtain ⟨a, rfl⟩ := hz
          let e : Fin 3 →₀ ℕ := Finsupp.single (0 : Fin 3) a.1 + Finsupp.single (1 : Fin 3) (m + 1 - a.1)
          have he_hom : (MvPolynomial.monomial e (1 : k)).IsHomogeneous (m + 1) := by
            refine MvPolynomial.isHomogeneous_monomial (1 : k) ?_
            rw [show Finsupp.degree e = e.sum (fun _ n => n) from rfl,
              Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
            simp [e]; omega
          refine ⟨⟨MvPolynomial.monomial e (1 : k),
            (MvPolynomial.mem_homogeneousSubmodule (m + 1) _).mpr he_hom⟩, Subtype.ext ?_⟩
          change eval2 (MvPolynomial.monomial e (1 : k)) = _
          have he2 : e 2 = 0 := by simp [e]
          rw [heval2_monom e, ite_eq_left he2]
          refine congrArg (fun s => MvPolynomial.monomial s (1 : k)) (Finsupp.ext fun j => ?_)
          fin_cases j <;> simp [e])
        ⟨0, Subtype.ext (map_zero _)⟩
        (fun _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ => ⟨p₁ + p₂, Subtype.ext (by simp [map_add, hp₁, hp₂])⟩)
        (fun c _ _ ⟨p, hp⟩ => ⟨c • p, Subtype.ext (by simp [map_smul, hp])⟩) hy
    have hker_fin : Module.finrank k (LinearMap.ker ev') =
        Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k m) := by
      have hker_eq' : LinearMap.ker ev' = LinearMap.ker ev := by ext x; simp [ev']
      rw [hker_eq', hker_eq, LinearMap.finrank_range_of_inj hmul_inj]
    have : Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin 3) k (m + 1)) :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (σ := Fin 3) (R := k) (m + 1))
    have hrn := LinearMap.finrank_range_add_finrank_ker ev'
    rw [LinearMap.range_eq_top.mpr hev'_surj, finrank_top, hV_fin (m + 1), hker_fin] at hrn
    omega
  have h0 : Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k 0) = 1 := by
    have h1 : (1 : MvPolynomial (Fin 3) k) ∈ MvPolynomial.homogeneousSubmodule (Fin 3) k 0 :=
      (MvPolynomial.mem_homogeneousSubmodule 0 (1 : MvPolynomial (Fin 3) k)).mpr
        (MvPolynomial.isHomogeneous_one _ _)
    have hsp : Submodule.span k {(1 : MvPolynomial (Fin 3) k)} =
        MvPolynomial.homogeneousSubmodule (Fin 3) k 0 := by
      apply le_antisymm
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact h1
      · intro p hp
        have hp0 := (MvPolynomial.mem_homogeneousSubmodule 0 p).mp hp
        rw [MvPolynomial.IsHomogeneous] at hp0
        have heq : p = MvPolynomial.coeff 0 p • (1 : MvPolynomial (Fin 3) k) := by
          by_cases hp_zero : p = 0
          · subst hp_zero; simp
          · have h0s : (0 : Fin 3 →₀ ℕ) ∈ p.support := by
              obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hp_zero
              have hd := hp0 (MvPolynomial.mem_support_iff.mp he)
              have hsum : ∑ j : Fin 3, e j = 0 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hd
              have h0e : e = 0 := Finsupp.ext fun i =>
                Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le)
              exact h0e ▸ he
            conv_lhs => rw [p.as_sum]
            rw [Finset.sum_eq_single (0 : Fin 3 →₀ ℕ)]
            · rw [show MvPolynomial.monomial (0 : Fin 3 →₀ ℕ) (p.coeff 0) = p.coeff 0 • (1 : MvPolynomial (Fin 3) k) by
                  rw [MvPolynomial.smul_eq_C_mul, mul_one]; rfl]
            · intro e he hne
              have hd := hp0 (MvPolynomial.mem_support_iff.mp he)
              have hsum : ∑ j : Fin 3, e j = 0 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hd
              have h0e : e = 0 := Finsupp.ext fun i =>
                Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le)
              exact (hne h0e).elim
            · intro hnot; exact (hnot h0s).elim
        exact heq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have : Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin 3) k 0) :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (σ := Fin 3) (R := k) 0)
    rw [← hsp, finrank_span_singleton (one_ne_zero : (1 : MvPolynomial (Fin 3) k) ≠ 0)]
  induction d with
  | zero => rw [h0]
  | succ d ih =>
    rw [hstep d]
    have hmul : 2 * (Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k d) + (d + 2)) =
        2 * Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k d) + 2 * (d + 2) := by ring
    rw [hmul, ih]; ring

/-- On `ℙ²_k`, the self-intersection of `O₂` is `1`. -/
theorem plane_O1_self_intersection_plane [IsAlgClosed k] :
    intersection (π2p k) (plane2p_dim k) (O2p k) (O2p k) = 1 := by
  have hcohom := QC.PSpaceCohom.assemblyStep.twistCohom k (Fin 3)
  have hhd_plane : ∀ d : ℕ, 2 * hd (π2p k) ((O2p k) ^ d) = ((d : ℤ) + 1) * ((d : ℤ) + 2) := by
    intro d
    have hfin1 : Module.Finite k (S (π2p k) (O2p k ^ d).toMod) := finite_S (π2p k) (O2p k ^ d).fp
    have hfin2 : Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin 3) k d) :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (σ := Fin 3) (R := k) d)
    have heq : Module.finrank k (S (π2p k) (O2p k ^ d).toMod) =
        Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k d) := by
      have hbij := hcohom.poly (by simp : 0 < Nat.card (Fin 3)) d
      let := QC.twistSectionsScalar k (Fin 3) (d : ℤ)
      exact (LinearEquiv.ofBijective (QC.twistPoly k (Fin 3) d) hbij).symm.finrank_eq
    change 2 * (Module.finrank k (S (π2p k) (O2p k ^ d).toMod) : ℤ) = _
    rw [heq]
    have hnat := finrank_homog_fin3_p (k := k) d
    exact_mod_cast hnat
  have hsec_ev : ∀ᶠ n : ℤ in atTop,
      (hd (π2p k) ((O2p k) ^ n) - hd (π2p k) ((O2p k) ^ (n - 1))) -
        (hd (π2p k) ((O2p k) ^ (n - 1)) - hd (π2p k) ((O2p k) ^ (n - 2))) =
          intersection (π2p k) (plane2p_dim k) (O2p k) (O2p k) := by
    have ht2 : Tendsto (fun n : ℤ => n - 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-2) tendsto_id
    have hsec := intersection_section_formula (π2p k)
      (PSpace.isVeryAmple_relO1 (Fin 3) (Sp k)) (plane2p_dim k) (O2p k) (O2p k) 1
    filter_upwards [ht2.eventually hsec] with n hn
    have hdiff :
        (hd (π2p k) ((O2p k) ^ n) - hd (π2p k) ((O2p k) ^ (n - 1))) -
          (hd (π2p k) ((O2p k) ^ (n - 1)) - hd (π2p k) ((O2p k) ^ (n - 2))) =
            sectionDifference (π2p k) ((O2p k) ^ (n - 2) * 1) (O2p k) (O2p k) := by
      unfold sectionDifference
      have e1 : (O2p k) ^ n = (O2p k) ^ (n - 2) * 1 * (O2p k) * (O2p k) := by
        calc (O2p k) ^ n = (O2p k) ^ ((n - 2) + 1 + 1) := by congr 1; omega
          _ = (O2p k) ^ (n - 2) * (O2p k) * (O2p k) := by rw [zpow_add, zpow_add, zpow_one]
          _ = (O2p k) ^ (n - 2) * 1 * (O2p k) * (O2p k) := by rw [mul_one]
      have e2 : (O2p k) ^ (n - 1) = (O2p k) ^ (n - 2) * 1 * (O2p k) := by
        calc (O2p k) ^ (n - 1) = (O2p k) ^ ((n - 2) + 1) := by congr 1; omega
          _ = (O2p k) ^ (n - 2) * (O2p k) := by rw [zpow_add, zpow_one]
          _ = (O2p k) ^ (n - 2) * 1 * (O2p k) := by rw [mul_one]
      rw [e1, e2]; simp only [mul_one]
    rw [hdiff, hn]
  obtain ⟨n, hn2, hsec_n⟩ := ((eventually_ge_atTop (2 : ℤ)).and hsec_ev).exists
  let d : ℕ := (n - 2).toNat
  have hd_eq : (d : ℤ) = n - 2 := Int.toNat_of_nonneg (by omega)
  have hn_eq : n = (d : ℤ) + 2 := by omega
  rw [hn_eq,
    show (d : ℤ) + 2 - 1 = (d : ℤ) + 1 by omega,
    show (d : ℤ) + 2 - 2 = (d : ℤ) by omega, zpow_natCast,
    show (O2p k) ^ ((d : ℤ) + 2) = (O2p k) ^ (d + 2) from by
      rw [← zpow_natCast (O2p k) (d + 2)]; rfl,
    show (O2p k) ^ ((d : ℤ) + 1) = (O2p k) ^ (d + 1) from by
      rw [← zpow_natCast (O2p k) (d + 1)]; rfl] at hsec_n
  have h0 := hhd_plane d
  have h1 := hhd_plane (d + 1)
  have h2 := hhd_plane (d + 2)
  push_cast at h1 h2
  linarith

/-- **Bézout bound for plane curves**: any two distinct height-1 points `w₁ ≠ w₂` on `ℙ²_k`
satisfy `intersection (π2p k) (primeLine w₁) (primeLine w₂) ≤ d₁ * d₂` where
`primeLine wᵢ ≅ O₂^{dᵢ}`. -/
theorem plane_bezout_bound_plane [IsAlgClosed k] {w₁ w₂ : P2p k}
    (hw₁ : Order.height w₁ = 1) (hw₂ : Order.height w₂ = 1) (_hne : w₁ ≠ w₂) :
    ∃ d₁ d₂ : ℕ, 1 ≤ d₁ ∧ 1 ≤ d₂ ∧
      ((O2p k) ^ d₁).Isomorphic (primeLine w₁) ∧
      ((O2p k) ^ d₂).Isomorphic (primeLine w₂) ∧
      intersection (π2p k) (plane2p_dim k) (primeLine w₁) (primeLine w₂) ≤ (d₁ : ℤ) * (d₂ : ℤ) := by
  obtain ⟨d₁, hd₁, hL₁⟩ := primeLine_iso_O2_pow (k := k) hw₁
  obtain ⟨d₂, hd₂, hL₂⟩ := primeLine_iso_O2_pow (k := k) hw₂
  refine ⟨d₁, d₂, hd₁, hd₂, hL₁, hL₂, ?_⟩
  have hi1 : intersection (π2p k) (plane2p_dim k) (primeLine w₁) (primeLine w₂) =
      intersection (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) ((O2p k) ^ d₂) := by
    calc intersection (π2p k) (plane2p_dim k) (primeLine w₁) (primeLine w₂)
        = intersection (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) (primeLine w₂) :=
          (intersection_iso_left (π2p k) (plane2p_dim k) hL₁ (primeLine w₂)).symm
      _ = intersection (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) ((O2p k) ^ d₂) := by
          rw [intersection_comm (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) (primeLine w₂),
            intersection_comm (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) ((O2p k) ^ d₂)]
          exact (intersection_iso_left (π2p k) (plane2p_dim k) hL₂ ((O2p k) ^ d₁)).symm
  rw [hi1]
  have h1 : intersection (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) ((O2p k) ^ d₂) =
      (d₁ : ℤ) * (d₂ : ℤ) := by
    have hL1 : intersection (π2p k) (plane2p_dim k) ((O2p k) ^ d₁) ((O2p k) ^ d₂) =
        (d₁ : ℤ) * intersection (π2p k) (plane2p_dim k) (O2p k) ((O2p k) ^ d₂) := by
      rw [← zpow_natCast (O2p k) d₁, intersection_comm (π2p k) (plane2p_dim k),
        intersection_zpow, intersection_comm (π2p k) (plane2p_dim k)]
    have hL2 : intersection (π2p k) (plane2p_dim k) (O2p k) ((O2p k) ^ d₂) =
        (d₂ : ℤ) * intersection (π2p k) (plane2p_dim k) (O2p k) (O2p k) := by
      rw [← zpow_natCast (O2p k) d₂, intersection_zpow]
    rw [hL1, hL2, plane_O1_self_intersection_plane (k := k)]
    ring
  rw [h1]

end PlaneGeometry

/-! ### Section 2b: Plane projections and bounded-degree curve parameter space -/

section PlaneProjection

private theorem infinite_of_charZero_field (k : Type) [Field k] [CharZero k] : Infinite k :=
  Infinite.of_injective (fun n : ℕ => (n : k)) (fun _ _ hab => Nat.cast_injective hab)

private theorem exists_mvPolynomial_eval_ne_zero {k : Type} [Field k] [Infinite k] :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) k), P ≠ 0 → ∃ c : Fin n → k, MvPolynomial.eval c P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    have hC : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
      ext m
      have hm : m = 0 := Subsingleton.elim _ _
      subst hm
      rw [MvPolynomial.coeff_C, MvPolynomial.eval_eq']
      simp only [↓reduceIte]
      have hsupp : P.support ⊆ {0} := fun x _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _)
      trans ∑ d ∈ P.support, P.coeff d
      · by_cases h0m : (0 : Fin 0 →₀ ℕ) ∈ P.support
        · symm
          rw [Finset.sum_eq_single 0
            (fun b hb hb0 => (hb0 (Finset.mem_singleton.mp (hsupp hb))).elim)
            (fun hnot => (hnot h0m).elim)]
        · rw [MvPolynomial.notMem_support_iff.mp h0m]
          exact (Finset.sum_eq_zero fun b hb => by
            have hb0 : b = 0 := Finset.mem_singleton.mp (hsupp hb)
            subst hb0; exact (h0m hb).elim).symm
      · refine Finset.sum_congr rfl fun d _ => ?_
        symm
        trans (P.coeff d * 1)
        · exact congrArg (P.coeff d * ·) (Finset.prod_eq_one fun (i : Fin 0) _ => i.elim0)
        · rw [mul_one]
    intro h0
    rw [h0, map_zero] at hC
    exact hP hC
  | n + 1, P, hP => by
    let e := MvPolynomial.finSuccEquiv k n
    let Q : Polynomial (MvPolynomial (Fin n) k) := e P
    have hQ_ne : Q ≠ 0 := fun h => hP (e.injective (h.trans (map_zero e).symm))
    have hex_d : ∃ d : ℕ, Q.coeff d ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hQ_ne (Polynomial.ext fun d => by simp [hall d])
    obtain ⟨d, hd⟩ := hex_d
    obtain ⟨c', hc'⟩ := exists_mvPolynomial_eval_ne_zero (Q.coeff d) hd
    let Q1 : Polynomial k := Polynomial.map (MvPolynomial.eval c') Q
    have hQ1_ne : Q1 ≠ 0 := by
      intro h0
      have hc0 : Q1.coeff d = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map] at hc0
      exact hc' hc0
    have hfin : {t : k | Polynomial.IsRoot Q1 t}.Finite := Polynomial.finite_setOfPred_isRoot hQ1_ne
    have hne_univ : {t : k | Polynomial.IsRoot Q1 t} ≠ Set.univ := fun huniv =>
      Set.infinite_univ (huniv ▸ hfin)
    obtain ⟨t, ht⟩ : ∃ t : k, ¬ Polynomial.IsRoot Q1 t := by
      by_contra hall
      push Not at hall
      exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
    refine ⟨Fin.cons t c', ?_⟩
    have heval : MvPolynomial.eval (Fin.cons t c') P = Polynomial.eval t Q1 := by
      rw [MvPolynomial.eval_eq_eval_mv_eval']
    rw [heval]
    exact ht

private theorem exists_mvPolynomial_eval_ne_zero' {k : Type} [Field k] [Infinite k]
    {σ : Type} [Fintype σ] (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ c : σ → k, MvPolynomial.eval c P ≠ 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let P' : MvPolynomial (Fin (Fintype.card σ)) k := MvPolynomial.rename e P
  have hP' : P' ≠ 0 := fun h0 => hP ((MvPolynomial.rename_injective e e.injective) (h0.trans (map_zero _).symm))
  obtain ⟨c', hc'⟩ := exists_mvPolynomial_eval_ne_zero P' hP'
  refine ⟨c' ∘ e, ?_⟩
  have hev : MvPolynomial.eval (c' ∘ e) P = MvPolynomial.eval c' P' := by
    simp only [P', MvPolynomial.eval_rename]
  rw [hev]
  exact hc'

/-- A finite family of nonzero linear functionals on `k^σ` (over an infinite field `k`) admits
a vector `c : σ → k` on which none of them vanish. -/
private theorem exists_notMem_finset_hyperplanes {k : Type} [Field k] [Infinite k]
    {σ : Type*} [Fintype σ]
    (T : Finset (σ → k)) (hT : ∀ w ∈ T, ∃ i : σ, w i ≠ 0) :
    ∃ c : σ → k, ∀ w ∈ T, ∑ i : σ, c i * w i ≠ 0 := by
  classical
  let eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let T' : Finset (Fin (Fintype.card σ) → k) := T.image (fun w j => w (eσ.symm j))
  have hT' : ∀ w ∈ T', ∃ j : Fin (Fintype.card σ), w j ≠ 0 := by
    intro w hw
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨i, hi⟩ := hT w₀ hw₀
    exact ⟨eσ i, by simpa using hi⟩
  let L : (Fin (Fintype.card σ) → k) → MvPolynomial (Fin (Fintype.card σ)) k := fun w =>
    ∑ j : Fin (Fintype.card σ), MvPolynomial.C (w j) * MvPolynomial.X j
  let Q : MvPolynomial (Fin (Fintype.card σ)) k := ∏ w ∈ T', L w
  have hL_ne : ∀ w ∈ T', L w ≠ 0 := fun w hw h0 => by
    obtain ⟨j, hj⟩ := hT' w hw
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single j 1)) h0
    dsimp only [L] at hc
    have hmap : MvPolynomial.coeff (Finsupp.single j 1)
        (∑ l : Fin (Fintype.card σ), MvPolynomial.C (w l) * MvPolynomial.X l) =
        ∑ l : Fin (Fintype.card σ),
          MvPolynomial.coeff (Finsupp.single j 1) (MvPolynomial.C (w l) * MvPolynomial.X l) := by
      let hhom : MvPolynomial (Fin (Fintype.card σ)) k →+ k :=
        AddMonoidHom.mk' (MvPolynomial.coeff (Finsupp.single j 1))
          (fun p q => by simp [MvPolynomial.coeff, AddMonoidAlgebra.coeff_add])
      exact map_sum hhom (fun l => MvPolynomial.C (w l) * MvPolynomial.X l) Finset.univ
    have h0c : MvPolynomial.coeff (Finsupp.single j 1) (0 : MvPolynomial (Fin (Fintype.card σ)) k) = 0 := by
      rw [← map_zero (MvPolynomial.C : k →+* MvPolynomial (Fin (Fintype.card σ)) k)]
      simp
    rw [hmap, h0c] at hc
    have hsum : ∑ l : Fin (Fintype.card σ),
        MvPolynomial.coeff (Finsupp.single j 1) (MvPolynomial.C (w l) * MvPolynomial.X l) =
        w j := by
      rw [Finset.sum_eq_single j]
      · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      · intro l _ hlj
        simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hne : Finsupp.single l (1 : ℕ) ≠ Finsupp.single j 1 := fun h =>
          hlj (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) h)
        simp [hne]
      · intro hj'; exact (hj' (Finset.mem_univ j)).elim
    rw [hsum] at hc
    exact hj hc
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr hL_ne
  obtain ⟨c', hc'⟩ := exists_mvPolynomial_eval_ne_zero Q hQ_ne
  refine ⟨fun i => c' (eσ i), fun w hw h0 => hc' ?_⟩
  simp only [Q, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ hw) (by
    simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have h0' : ∑ j : Fin (Fintype.card σ), w (eσ.symm j) * c' j = 0 := by
      rw [← h0]
      calc ∑ j : Fin (Fintype.card σ), w (eσ.symm j) * c' j
          = ∑ i : σ, w i * c' (eσ i) :=
            (Fintype.sum_equiv eσ (fun i : σ => w i * c' (eσ i))
              (fun j : Fin (Fintype.card σ) => w (eσ.symm j) * c' j) (fun i => by simp)).symm
        _ = ∑ i : σ, c' (eσ i) * w i := Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact h0')

/-- A finite family of proper `k`-subspaces of a `k`-module `V` (over an infinite field `k`)
cannot cover `V`. -/
private theorem exists_notMem_finset_submodules {k V : Type} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] {n : ℕ} (H : Fin n → Submodule k V) (hH : ∀ j, H j ≠ ⊤) :
    ∃ c : V, ∀ j : Fin n, c ∉ H j := by
  induction n with
  | zero => exact ⟨0, fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih (fun j : Fin n => H j.castSucc) (fun j => hH j.castSucc)
    have hy_ex : ∃ y : V, y ∉ H (Fin.last n) := by
      by_contra hall; push Not at hall
      exact hH (Fin.last n) (eq_top_iff.mpr fun y _ => hall y)
    obtain ⟨y, hy⟩ := hy_ex
    have hfin_j : ∀ j : Fin (n + 1), ({t : k | x + t • y ∈ H j}).Finite := fun j => by
      by_cases hyj : y ∈ H j
      · have hemp : {t : k | x + t • y ∈ H j} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro ht
          cases j using Fin.lastCases with
          | last => exact hy hyj
          | cast j' =>
            have hty : t • y ∈ H j'.castSucc := (H j'.castSucc).smul_mem t hyj
            have hneg : -(t • y) ∈ H j'.castSucc := (H j'.castSucc).neg_mem hty
            have hadd : x + t • y + -(t • y) ∈ H j'.castSucc := (H j'.castSucc).add_mem ht hneg
            rw [add_neg_cancel_right] at hadd
            exact hx j' hadd
        rw [hemp]; exact Set.finite_empty
      · refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
        change x + t₁ • y ∈ H j at ht₁
        change x + t₂ • y ∈ H j at ht₂
        by_contra hne
        have hsub0 : x + t₁ • y - (x + t₂ • y) ∈ H j := (H j).sub_mem ht₁ ht₂
        have heq : x + t₁ • y - (x + t₂ • y) = (t₁ - t₂) • y := by rw [sub_smul]; abel
        rw [heq] at hsub0
        have hinv : (t₁ - t₂)⁻¹ • ((t₁ - t₂) • y) ∈ H j := (H j).smul_mem (t₁ - t₂)⁻¹ hsub0
        rw [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
        exact hyj hinv
    let bad : Finset k := Finset.univ.biUnion fun j : Fin (n + 1) => (hfin_j j).toFinset
    obtain ⟨t, -, ht⟩ := Set.infinite_univ.exists_notMem_finite bad.finite_toSet
    refine ⟨x + t • y, fun j hj => ht (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ j, (hfin_j j).mem_toFinset.mpr hj⟩))⟩

private theorem exists_avoid_finset_of_generates {k : Type} [Field k] [Infinite k]
    {X : Scheme.{0}} (π : X ⟶ Sp k) {B : X.Line}
    {σ : Type} [Fintype σ] {v : σ → X.Raw} (hv_B : B.Generates v)
    {G : Set X} (hG : G.Finite) :
    ∃ s : X.Raw, B.Reg s ∧ ∀ y ∈ G, IsUnit (s y) := by
  classical
  let eG : Fin (Fintype.card hG.toFinset) ≃ hG.toFinset :=
    (Fintype.equivFin hG.toFinset).symm
  let sOf : (σ → k) → X.Raw := fun c => ∑ i : σ, π.spCoord (c i) * v i
  let Hy : Fin (Fintype.card hG.toFinset) → Submodule k (σ → k) := fun idx =>
    let y := (eG idx).1
    { carrier := {c | X.res y ((sOf c) y) = 0}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        have h0 : (sOf 0) y = 0 := by simp [sOf]
        rw [h0, map_zero]
      add_mem' := fun {c₁ c₂} h₁ h₂ => by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        have hadd : (sOf (c₁ + c₂)) y = (sOf c₁) y + (sOf c₂) y := by
          simp only [sOf, Finset.sum_apply, Pi.add_apply, Pi.mul_apply, map_add, add_mul,
            Finset.sum_add_distrib]
        rw [hadd, map_add, h₁, h₂, add_zero]
      smul_mem' := fun r {c} hc => by
        simp only [Set.mem_ofPred_eq] at hc ⊢
        have hsmul : (sOf (r • c)) y = π.spCoord r y * (sOf c) y := by
          have hmul : ∀ a b : k, π.spCoord (a * b) = π.spCoord a * π.spCoord b := fun a b => by
            funext x; simp [Scheme.Hom.spCoord_apply]
          simp only [sOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hm := congrFun (hmul r (c i)) y
          change π.spCoord (r * c i) y * v i y = π.spCoord r y * (π.spCoord (c i) y * v i y)
          rw [hm, Pi.mul_apply, mul_assoc]
        rw [hsmul, map_mul, hc, mul_zero] }
  have hHy_ne : ∀ idx, Hy idx ≠ ⊤ := fun idx htop => by
    let y := (eG idx).1
    obtain ⟨i, hi⟩ := hv_B.exists_mem_unitOpen y
    have hui : IsUnit (v i y) := Scheme.isUnit_of_mem_unitOpen hi
    have hsi : (sOf (Pi.single i 1)) y = v i y := by
      simp only [sOf, Finset.sum_apply, Pi.mul_apply]
      rw [Finset.sum_eq_single i]
      · have h1 : π.spCoord ((Pi.single i (1 : k) : σ → k) i) y = 1 := by
          simp [Scheme.Hom.spCoord_apply]
        rw [h1, one_mul]
      · intro j _ hj
        have h0 : π.spCoord ((Pi.single i (1 : k) : σ → k) j) y = 0 := by
          simp [Scheme.Hom.spCoord_apply, Pi.single_eq_of_ne hj]
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hres_ne : X.res y ((sOf (Pi.single i 1)) y) ≠ 0 := by
      rw [hsi]; exact (hui.map (X.res y)).ne_zero
    have hmem : Pi.single i (1 : k) ∈ Hy idx := by rw [htop]; trivial
    exact hres_ne hmem
  obtain ⟨c, hc⟩ := exists_notMem_finset_submodules Hy hHy_ne
  refine ⟨sOf c, LineBundle.reg_sum fun i _ x => (hv_B.reg i x).left_mul' (π.regAt_spCoord (c i) x), ?_⟩
  intro y hy
  let idx := eG.symm ⟨y, hG.mem_toFinset.mpr hy⟩
  have he1 : (eG idx).1 = y := congrArg Subtype.val (eG.apply_symm_apply ⟨y, hG.mem_toFinset.mpr hy⟩)
  by_contra hnu
  have hres0 : X.res y ((sOf c) y) = 0 :=
    (IsLocalRing.residue_eq_zero_iff ((sOf c) y)).mpr hnu
  exact hc idx (by change X.res (eG idx).1 ((sOf c) (eG idx).1) = 0; rw [he1]; exact hres0)

private theorem ptRes_toRingHom_eval_raw {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Sp k)
    (u : X.pt k) (hu : π.pt u = Sp.pt (RingHom.id k)) (s : X.Raw) (x : Sp k) :
    ((Sp k).ptRes x).toRingHom (u.eval s) = (Sp k).res x (u.hom.rawMap s x) := by
  let x₀ : Sp k := IsLocalRing.closedPoint k
  have hx : x = x₀ := Subsingleton.elim _ _
  subst hx
  have hu_hom : u.hom ≫ π = 𝟙 (Sp k) := by
    have h1 : (π.pt u).hom = (Sp.pt (RingHom.id k)).hom := congrArg Scheme.pt.hom hu
    have h2 : (Sp.pt (RingHom.id k)).hom = 𝟙 (Sp k) := Sp.map_id
    have h3 : (π.pt u).hom = u.hom ≫ π := rfl
    rw [← h3, h1, h2]
  have hmap : u.hom.pt ((Sp k).ptRes x₀) = u.map ((Sp k).ptRes x₀).toRingHom := by
    apply Scheme.pt.ext
    change ((Sp k).ptRes x₀).hom ≫ u.hom = Sp.map ((Sp k).ptRes x₀).toRingHom ≫ u.hom
    have hhom : ((Sp k).ptRes x₀).hom = Sp.map ((Sp k).ptRes x₀).toRingHom :=
      congrArg Scheme.pt.hom (Sp.pt_toRingHom ((Sp k).ptRes x₀)).symm
    rw [hhom]
  rw [← Scheme.pt.eval_ptRes x₀ (u.hom.rawMap s), ← Scheme.pt.eval_pt u.hom ((Sp k).ptRes x₀) s,
    hmap, Scheme.pt.eval_map]

/-- Step 1 of plane projection: choose a regular section `s₀` of a globally generated line bundle
`B` whose nonvanishing locus is dense and on which a given finite set `S` of `k`-points does not
vanish. -/
private theorem exists_plane_section_s0 {k : Type} [Field k] [Infinite k]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp k) {B : X.Line}
    {σ : Type} [Fintype σ] {v : σ → X.Raw} (hv_B : B.Generates v)
    (S : Finset (X.pt k)) (hS : ∀ u ∈ S, π.pt u = Sp.pt (RingHom.id k)) :
    ∃ s₀ : X.Raw, B.Reg s₀ ∧ Dense (X.unitOpen s₀ : Set X) ∧ ∀ a ∈ S, a.eval s₀ ≠ 0 := by
  have htoRingHom_id : ∀ c : k, (Sp.pt (RingHom.id k)).toRingHom c = c := fun c => by
    simp [Sp.toRingHom_pt]
  have hspCoord_unit : ∀ {c : k}, c ≠ 0 → ∀ x : X, IsUnit (π.spCoord c x) := fun {c} hc x =>
    (Pi.isUnit_iff.mp ((isUnit_iff_ne_zero.mpr hc).map π.spCoord)) x
  obtain ⟨i₀, hi₀_mem⟩ := hv_B.exists_mem_unitOpen (genericPoint X)
  have hi₀ : IsUnit (v i₀ (genericPoint X)) := Scheme.isUnit_of_mem_unitOpen hi₀_mem
  let s₀_gen : X.Raw := v i₀
  have hs₀_gen_reg : B.Reg s₀_gen := hv_B.reg i₀
  let T_S : Finset (σ → k) := S.image (fun a i => a.eval (v i))
  have hT_S : ∀ w ∈ T_S, ∃ i : σ, w i ≠ 0 := by
    intro w hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨i, hi⟩ := hv_B.exists_mem_unitOpen a.support
    refine ⟨i, fun h0 => ?_⟩
    have hu : IsUnit (a.eval (v i)) := (Scheme.isUnit_of_mem_unitOpen hi).map a.evalOs
    exact hu.ne_zero (by simpa [Scheme.pt.eval_def] using h0)
  obtain ⟨c₀, hc₀⟩ := exists_notMem_finset_hyperplanes T_S hT_S
  let s₀_init : X.Raw := ∑ i : σ, π.spCoord (c₀ i) * v i
  have hs₀_init_reg : B.Reg s₀_init :=
    LineBundle.reg_sum fun i _ x => (hv_B.reg i x).left_mul' (π.regAt_spCoord (c₀ i) x)
  have hs₀_init_S : ∀ a ∈ S, a.eval s₀_init ≠ 0 := fun a ha h0 => by
    have hmem : (fun i => a.eval (v i)) ∈ T_S := Finset.mem_image_of_mem _ ha
    have hsum : ∑ i : σ, c₀ i * a.eval (v i) = 0 := by
      have h1 : a.eval s₀_init = 0 := h0
      rw [Scheme.pt.eval_def] at h1
      have h1' : a.evalOs (∑ i : σ, π.spCoord (c₀ i) a.support * v i a.support) = 0 := by
        simpa only [s₀_init, Pi.mul_apply, Finset.sum_apply] using h1
      rw [map_sum] at h1'
      have hterm : ∀ i : σ, a.evalOs (π.spCoord (c₀ i) a.support * v i a.support) =
          c₀ i * a.eval (v i) := fun i => by
        rw [map_mul, ← Scheme.pt.eval_def, Scheme.Hom.eval_spCoord, hS a ha, htoRingHom_id]
        rfl
      simpa only [hterm] using h1'
    exact hc₀ _ hmem hsum
  have hdense_of_unit_gen : ∀ (s : X.Raw), B.Reg s → IsUnit (s (genericPoint X)) →
      Dense (X.unitOpen s : Set X) := fun s hs hsu => by
    rw [dense_iff_inter_open]
    intro U hU hUne
    have hmem : genericPoint X ∈ U := by
      by_contra hnot
      have hsub : (Set.univ : Set X) ⊆ Uᶜ := by
        rw [← genericPoint_spec X]
        exact closure_minimal (Set.singleton_subset_iff.mpr hnot) hU.isClosed_compl
      obtain ⟨x, hx⟩ := hUne
      exact hsub (Set.mem_univ x) hx
    exact ⟨genericPoint X, hmem, hs.mem_unitOpen.mpr hsu⟩
  by_cases hgen : s₀_init (genericPoint X) ≠ 0
  · have hu_gen : IsUnit (s₀_init (genericPoint X)) := by
      let : Field (X.Os (genericPoint X)) := inferInstanceAs (Field X.functionField)
      exact isUnit_iff_ne_zero.mpr hgen
    exact ⟨s₀_init, hs₀_init_reg, hdense_of_unit_gen s₀_init hs₀_init_reg hu_gen, hs₀_init_S⟩
  · push Not at hgen
    let bad : Finset k := insert 0 (S.image (fun a => -(a.eval s₀_init) / (a.eval s₀_gen)))
    have hne_univ : (bad : Set k) ≠ Set.univ := fun huniv =>
      Set.infinite_univ (huniv ▸ bad.finite_toSet)
    obtain ⟨t, ht⟩ : ∃ t : k, t ∉ bad := by
      by_contra hall; push Not at hall
      exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
    have ht0 : t ≠ 0 := fun h => ht (h ▸ Finset.mem_insert_self 0 _)
    have hs₀_new_reg : B.Reg (s₀_init + π.spCoord t * s₀_gen) :=
      hs₀_init_reg.add (hs₀_gen_reg.left_mul' (fun x => π.regAt_spCoord t x))
    refine ⟨s₀_init + π.spCoord t * s₀_gen, hs₀_new_reg, ?_, ?_⟩
    · apply hdense_of_unit_gen _ hs₀_new_reg
      have hval : (s₀_init + π.spCoord t * s₀_gen) (genericPoint X) =
          π.spCoord t (genericPoint X) * s₀_gen (genericPoint X) := by simp [hgen]
      rw [hval]
      exact (hspCoord_unit ht0 (genericPoint X)).mul hi₀
    · intro a ha h0
      have hev : a.eval s₀_init + t * a.eval s₀_gen = 0 := by
        have h1 : a.eval (s₀_init + π.spCoord t * s₀_gen) = 0 := h0
        rw [Scheme.pt.eval_def] at h1
        change a.evalOs (s₀_init a.support + (π.spCoord t * s₀_gen) a.support) = 0 at h1
        rw [Pi.mul_apply, map_add, map_mul, ← Scheme.pt.eval_def, ← Scheme.pt.eval_def,
          Scheme.Hom.eval_spCoord, hS a ha, htoRingHom_id] at h1
        exact h1
      have hgen0 : a.eval s₀_gen ≠ 0 := fun h => by
        rw [h, mul_zero, add_zero] at hev; exact hs₀_init_S a ha hev
      have ht_eq : t = -(a.eval s₀_init) / (a.eval s₀_gen) := by
        apply eq_div_of_mul_eq hgen0
        linear_combination hev
      exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha, ht_eq.symm⟩))

/-- Step 2 of plane projection: given a very ample embedding `g : X ⟶ PSpace σ` with
`v i = g.rawMap (PSpace.X i)`, a section `s₀` nonvanishing on `S`, and a finite set `G₀` of scheme
points of `X`, choose a regular section `s₁` of `B` separating `S` relative to `s₀` and nonvanishing
at every point of `G₀`. -/
private theorem exists_plane_section_s1 {k : Type} [Field k] [Infinite k]
    {X : Scheme.{0}} (π : X ⟶ Sp k) {B : X.Line}
    {σ : Type} [Fintype σ] {v : σ → X.Raw} (hv_B : B.Generates v)
    {g : X ⟶ PSpace σ} (_hg_imm : AlgebraicGeometry.IsImmersion (prod.lift π g))
    {u : X.Rawˣ} (hv_eq : ∀ i : σ, v i = u.val * g.rawMap (PSpace.X i))
    {s₀ : X.Raw} {S : Finset (X.pt k)}
    (hs₀_S : ∀ a ∈ S, a.eval s₀ ≠ 0)
    (hS : ∀ u ∈ S, π.pt u = Sp.pt (RingHom.id k))
    (G₀ : Set X) (hG₀_fin : G₀.Finite) :
    ∃ s₁ : X.Raw, B.Reg s₁ ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.eval s₁ * b.eval s₀ ≠ b.eval s₁ * a.eval s₀) ∧
      (∀ y ∈ G₀, IsUnit (s₁ y)) := by
  classical
  have htoRingHom_id : ∀ c : k, (Sp.pt (RingHom.id k)).toRingHom c = c := fun c => by
    simp [Sp.toRingHom_pt]
  let sOf : (σ → k) → X.Raw := fun c => ∑ i : σ, π.spCoord (c i) * v i
  have hsOf_reg : ∀ c : σ → k, B.Reg (sOf c) := fun c =>
    LineBundle.reg_sum fun i _ x => (hv_B.reg i x).left_mul' (π.regAt_spCoord (c i) x)
  have hsOf_apply : ∀ (c : σ → k) (x : X),
      (sOf c) x = ∑ i : σ, π.spCoord (c i) x * v i x := fun c x => by
    simp [sOf]
  have hspCoord_mul : ∀ a b : k, π.spCoord (a * b) = π.spCoord a * π.spCoord b := fun a b => by
    funext x
    simp [Scheme.Hom.spCoord_apply]
  have hsOf_eval : ∀ (c : σ → k) (u : X.pt k), u ∈ S →
      u.eval (sOf c) = ∑ i : σ, c i * u.eval (v i) := fun c u hu => by
    rw [Scheme.pt.eval_def]
    have hsum : (sOf c) u.support = ∑ i : σ, π.spCoord (c i) u.support * v i u.support := by
      simp only [sOf, Finset.sum_apply, Pi.mul_apply]
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← Scheme.pt.eval_def, Scheme.Hom.eval_spCoord, hS u hu, htoRingHom_id]
    rfl
  have hpair_sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ∃ c : σ → k, a.eval (sOf c) * b.eval s₀ ≠ b.eval (sOf c) * a.eval s₀ := by
    intro a ha b hb hne
    have hg_pt_ne : g.pt a ≠ g.pt b := fun he =>
      hne (Scheme.Hom.pt_injective (prod.lift π g) (by
        apply Scheme.pt.ext
        ext
        · change a.hom ≫ (prod.lift π g ≫ prod.fst) = b.hom ≫ (prod.lift π g ≫ prod.fst)
          rw [prod.lift_fst]
          exact congrArg Scheme.pt.hom ((hS a ha).trans (hS b hb).symm)
        · change a.hom ≫ (prod.lift π g ≫ prod.snd) = b.hom ≫ (prod.lift π g ≫ prod.snd)
          rw [prod.lift_snd]
          exact congrArg Scheme.pt.hom he))
    have hcross_ne : ∃ i j : σ, a.eval (v i) * b.eval (v j) ≠ a.eval (v j) * b.eval (v i) := by
      have h1 : ¬ ∀ i j : σ, a.eval (v i) * b.eval (v j) = a.eval (v j) * b.eval (v i) := by
        intro hall
        have hua : a.eval u.val ≠ 0 :=
          (Scheme.isUnit_of_mem_unitOpen (by
            change a.support ∈ X.unitOpen u.val
            rw [Scheme.unitOpen_eq_top.mpr (Units.isUnit _)]
            trivial)).map a.evalOs |>.ne_zero
        have hub : b.eval u.val ≠ 0 :=
          (Scheme.isUnit_of_mem_unitOpen (by
            change b.support ∈ X.unitOpen u.val
            rw [Scheme.unitOpen_eq_top.mpr (Units.isUnit _)]
            trivial)).map b.evalOs |>.ne_zero
        have hall_g : ∀ i j : σ,
            a.eval (g.rawMap (PSpace.X i)) * b.eval (g.rawMap (PSpace.X j)) =
            a.eval (g.rawMap (PSpace.X j)) * b.eval (g.rawMap (PSpace.X i)) := fun i j => by
          have h0 := hall i j
          rw [hv_eq i, hv_eq j, map_mul, map_mul, map_mul, map_mul] at h0
          have hmul : (a.eval u.val * b.eval u.val) *
              (a.eval (g.rawMap (PSpace.X i)) * b.eval (g.rawMap (PSpace.X j))) =
              (a.eval u.val * b.eval u.val) *
              (a.eval (g.rawMap (PSpace.X j)) * b.eval (g.rawMap (PSpace.X i))) := by
            linear_combination h0
          exact mul_left_cancel₀ (mul_ne_zero hua hub) hmul
        exact hg_pt_ne (((PSpace.hasCoords_pull_X g).rep a).eq_iff_cross
          ((PSpace.hasCoords_pull_X g).rep b) |>.mpr hall_g)
      push Not at h1
      exact h1
    obtain ⟨i, j, hij⟩ := hcross_ne
    by_contra hall; push Not at hall
    have hsingle : ∀ t : σ, a.eval (v t) * b.eval s₀ = b.eval (v t) * a.eval s₀ := fun t => by
      have ht := hall (Pi.single t 1)
      rw [hsOf_eval _ a ha, hsOf_eval _ b hb] at ht
      have hsa : (∑ l : σ, (Pi.single t (1 : k) : σ → k) l * a.eval (v l)) = a.eval (v t) := by
        rw [Finset.sum_eq_single t]; · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact (h (Finset.mem_univ t)).elim
      have hsb : (∑ l : σ, (Pi.single t (1 : k) : σ → k) l * b.eval (v l)) = b.eval (v t) := by
        rw [Finset.sum_eq_single t]; · simp
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro h; exact (h (Finset.mem_univ t)).elim
      rwa [hsa, hsb] at ht
    have hmul0 : (a.eval (v i) * b.eval (v j) - a.eval (v j) * b.eval (v i)) *
        (a.eval s₀ * b.eval s₀) = 0 := by
      linear_combination b.eval (v j) * a.eval s₀ * hsingle i -
        b.eval (v i) * a.eval s₀ * hsingle j
    exact (mul_ne_zero (sub_ne_zero.mpr hij) (mul_ne_zero (hs₀_S a ha) (hs₀_S b hb))) hmul0
  let Spairs : Finset ((X.pt k) × (X.pt k)) := (S ×ˢ S).filter (fun ab => ab.1 ≠ ab.2)
  let eS : Fin (Fintype.card Spairs) ≃ Spairs := (Fintype.equivFin Spairs).symm
  let eG : Fin (Fintype.card hG₀_fin.toFinset) ≃ hG₀_fin.toFinset :=
    (Fintype.equivFin hG₀_fin.toFinset).symm
  have hS_mem : ∀ idx : Fin (Fintype.card Spairs),
      (eS idx).1.1 ∈ S ∧ (eS idx).1.2 ∈ S ∧ (eS idx).1.1 ≠ (eS idx).1.2 := fun idx => by
    have h1 := Finset.mem_filter.mp (eS idx).2
    have h2 := Finset.mem_product.mp h1.1
    exact ⟨h2.1, h2.2, h1.2⟩
  let Hsep : Fin (Fintype.card Spairs) → Submodule k (σ → k) := fun idx =>
    { carrier := {c | (eS idx).1.1.eval (sOf c) * (eS idx).1.2.eval s₀ =
        (eS idx).1.2.eval (sOf c) * (eS idx).1.1.eval s₀}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        have h0 : ∀ u : X.pt k, u ∈ S → u.eval (sOf 0) = 0 := fun u hu => by
          rw [hsOf_eval 0 u hu]; simp
        rw [h0 _ (hS_mem idx).1, h0 _ (hS_mem idx).2.1, zero_mul, zero_mul]
      add_mem' := fun {c₁ c₂} h₁ h₂ => by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        have hadd : ∀ u : X.pt k, u ∈ S →
            u.eval (sOf (c₁ + c₂)) = u.eval (sOf c₁) + u.eval (sOf c₂) := fun u hu => by
          rw [hsOf_eval _ u hu, hsOf_eval _ u hu, hsOf_eval _ u hu, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
        rw [hadd _ (hS_mem idx).1, hadd _ (hS_mem idx).2.1]
        linear_combination h₁ + h₂
      smul_mem' := fun r {c} hc => by
        simp only [Set.mem_ofPred_eq] at hc ⊢
        have hsmul : ∀ u : X.pt k, u ∈ S →
            u.eval (sOf (r • c)) = r * u.eval (sOf c) := fun u hu => by
          rw [hsOf_eval _ u hu, hsOf_eval _ u hu, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by
            simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsmul _ (hS_mem idx).1, hsmul _ (hS_mem idx).2.1]
        linear_combination r * hc }
  let Hy : Fin (Fintype.card hG₀_fin.toFinset) → Submodule k (σ → k) := fun idx =>
    let y := (eG idx).1
    { carrier := {c | X.res y ((sOf c) y) = 0}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        have h0 : (sOf 0) y = 0 := by rw [hsOf_apply]; simp
        rw [h0, map_zero]
      add_mem' := fun {c₁ c₂} h₁ h₂ => by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        have hadd : (sOf (c₁ + c₂)) y = (sOf c₁) y + (sOf c₂) y := by
          rw [hsOf_apply, hsOf_apply, hsOf_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
        rw [hadd, map_add, h₁, h₂, add_zero]
      smul_mem' := fun r {c} hc => by
        simp only [Set.mem_ofPred_eq] at hc ⊢
        have hsmul : (sOf (r • c)) y = π.spCoord r y * (sOf c) y := by
          rw [hsOf_apply, hsOf_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by
            simp only [Pi.smul_apply, smul_eq_mul]
            have hm := congrFun (hspCoord_mul r (c i)) y
            change π.spCoord (r * c i) y * v i y = π.spCoord r y * (π.spCoord (c i) y * v i y)
            rw [hm, Pi.mul_apply, mul_assoc]
        rw [hsmul, map_mul, hc, mul_zero] }
  have hHsep_ne : ∀ idx, Hsep idx ≠ ⊤ := fun idx htop => by
    obtain ⟨ha_mem, hb_mem, hne⟩ := hS_mem idx
    obtain ⟨c, hc⟩ := hpair_sep _ ha_mem _ hb_mem hne
    have hmem : c ∈ Hsep idx := by rw [htop]; trivial
    exact hc hmem
  have hHy_ne : ∀ idx, Hy idx ≠ ⊤ := fun idx htop => by
    let y := (eG idx).1
    obtain ⟨i, hi⟩ := hv_B.exists_mem_unitOpen y
    have hui : IsUnit (v i y) := Scheme.isUnit_of_mem_unitOpen hi
    have hsi : (sOf (Pi.single i 1)) y = v i y := by
      rw [hsOf_apply, Finset.sum_eq_single i]
      · have h1 : π.spCoord ((Pi.single i (1 : k) : σ → k) i) y = 1 := by
          simp [Scheme.Hom.spCoord_apply]
        rw [h1, one_mul]
      · intro j _ hj
        have h0 : π.spCoord ((Pi.single i (1 : k) : σ → k) j) y = 0 := by
          simp [Scheme.Hom.spCoord_apply, Pi.single_eq_of_ne hj]
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hres_ne : X.res y ((sOf (Pi.single i 1)) y) ≠ 0 := by
      rw [hsi]
      exact (hui.map (X.res y)).ne_zero
    have hmem : Pi.single i (1 : k) ∈ Hy idx := by rw [htop]; trivial
    exact hres_ne hmem
  obtain ⟨c, hc⟩ := exists_notMem_finset_submodules (Fin.append Hsep Hy) (by
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i; simpa [Fin.append_left] using hHsep_ne i
    · intro i; simpa [Fin.append_right] using hHy_ne i)
  refine ⟨sOf c, hsOf_reg c, ?_, ?_⟩
  · intro a ha b hb hne
    have hab : (a, b) ∈ Spairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩
    let idx := eS.symm ⟨(a, b), hab⟩
    have hnot : c ∉ Hsep idx := by
      have h := hc (Fin.castAdd _ idx)
      simpa only [Fin.append_left] using h
    intro heq
    have hmem : c ∈ Hsep idx := by
      change (eS idx).1.1.eval (sOf c) * (eS idx).1.2.eval s₀ =
        (eS idx).1.2.eval (sOf c) * (eS idx).1.1.eval s₀
      have he1 : eS idx = ⟨(a, b), hab⟩ := eS.apply_symm_apply _
      rw [he1]
      exact heq
    exact hnot hmem
  · intro y hy
    have hy' : y ∈ hG₀_fin.toFinset := hG₀_fin.mem_toFinset.mpr hy
    let idx := eG.symm ⟨y, hy'⟩
    have hnot : c ∉ Hy idx := by
      have h := hc (Fin.natAdd _ idx)
      simpa only [Fin.append_right] using h
    have he1 : (eG idx).1 = y := by
      have := eG.apply_symm_apply ⟨y, hy'⟩
      exact congrArg Subtype.val this
    by_contra hnu
    have hres0 : X.res y ((sOf c) y) = 0 :=
      (IsLocalRing.residue_eq_zero_iff ((sOf c) y)).mpr hnu
    apply hnot
    change X.res (eG idx).1 ((sOf c) (eG idx).1) = 0
    rw [he1]
    exact hres0

/-- **Plane projection from a very ample line bundle (`main.tex`, §13)**:
for a projective integral surface `X → Spec k` (`dim X = 2`) over an algebraically closed
characteristic-zero field `k`, a very ample line bundle `B`, and a finite set `S` of `k`-points
of `X`, there exists a finite morphism `p : X ⟶ P2p k` over `Sp k` with `p.lineMap (O2p k) ≅ B`
that is injective on `S`. -/
theorem exists_plane_projection {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp k) [IsProjective π] (hdim : topologicalKrullDim X = 2)
    {B : X.Line} (hB : B.IsVeryAmple π)
    (S : Finset (X.pt k)) (hS : ∀ u ∈ S, π.pt u = Sp.pt (RingHom.id k)) :
    ∃ p : X ⟶ P2p k, p ≫ π2p k = π ∧ (p.lineMap (O2p k)).Isomorphic B ∧ IsFinite p ∧
      ∀ a ∈ S, ∀ b ∈ S, (p ≫ prod.snd).pt a = (p ≫ prod.snd).pt b → a = b := by
  classical
  have : IsProper π := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have hB_copy := hB
  obtain ⟨σ₀, hσ₀, g, hg_imm, hg_line⟩ := hB
  have : Fintype σ₀ := Fintype.ofFinite σ₀
  let v : σ₀ → X.Raw := fun i => g.rawMap (PSpace.X i)
  have hv_O1 : (g.lineMap (PSpace.O1 σ₀)).Generates v := PSpace.generates_pull_X g
  obtain ⟨u, hu⟩ := hg_line
  let u_raw : X.Raw := u.val
  let u_raw_unit : X.Rawˣ := ⟨u_raw, u⁻¹.val, by
    change ((u * u⁻¹ : X.𝒪.Rawˣ).val : X.Raw) = ((1 : X.𝒪.Rawˣ).val : X.Raw)
    rw [mul_inv_cancel], by
    change ((u⁻¹ * u : X.𝒪.Rawˣ).val : X.Raw) = ((1 : X.𝒪.Rawˣ).val : X.Raw)
    rw [inv_mul_cancel]⟩
  let v : σ₀ → X.Raw := fun i => u_raw * g.rawMap (PSpace.X i)
  have hv_B : B.Generates v := by
    have hsc := hv_O1.scale u
    rw [hu] at hsc
    exact hsc
  have hB_amp : B.IsAmple := by
    obtain ⟨σ₁, hσ₁, g₁, _, hg₁_line⟩ := hB_copy
    have : Fintype σ₁ := Fintype.ofFinite σ₁
    have : IsProper (prod.lift π g₁) :=
      (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
    have hg₁_cl : IsClosedImmersion (prod.lift π g₁) :=
      ⟨⟨(prod.lift π g₁).isEmbedding, (prod.lift π g₁).isClosedMap.isClosed_range⟩⟩
    have hw₁_gen : (g₁.lineMap (PSpace.O1 σ₁)).Generates (fun j => g₁.rawMap (PSpace.X j)) :=
      PSpace.generates_pull_X g₁
    obtain ⟨u₁, hu₁⟩ := hg₁_line
    let u₁_raw : X.Raw := u₁.val
    let u₁_raw_unit : X.Rawˣ := ⟨u₁_raw, u₁⁻¹.val, by
      change ((u₁ * u₁⁻¹ : X.𝒪.Rawˣ).val : X.Raw) = ((1 : X.𝒪.Rawˣ).val : X.Raw)
      rw [mul_inv_cancel], by
      change ((u₁⁻¹ * u₁ : X.𝒪.Rawˣ).val : X.Raw) = ((1 : X.𝒪.Rawˣ).val : X.Raw)
      rw [inv_mul_cancel]⟩
    let w₁ : σ₁ → X.Raw := fun j => u₁_raw * g₁.rawMap (PSpace.X j)
    have hw₁_B : B.Generates w₁ := by
      have hsc := hw₁_gen.scale u₁
      rw [hu₁] at hsc
      exact hsc
    refine ⟨QuasiCompact.compactSpace_of_compactSpace π, fun x => ?_⟩
    obtain ⟨j, hj⟩ := hw₁_B.exists_isUnit x
    refine ⟨1, zero_lt_one, w₁ j, by rw [pow_one]; exact hw₁_B.reg j, hj, ?_⟩
    have hhom_eq : hw₁_B.hom = g₁ := (hw₁_B.hom_eq_iff g₁).mpr ((PSpace.hasCoords_pull_X g₁).scale u₁_raw_unit)
    have hpre : prod.lift π g₁ ⁻¹ᵁ PSpace.relChart (Sp k) j = X.unitOpen (w₁ j) := by
      rw [← hhom_eq]
      exact hw₁_B.preimage_relChart π j
    rw [← hpre]
    exact (PSpace.isAffineOpen_relChart (Sp k) j).preimage (prod.lift π g₁)
  -- Step 1: choose s₀ regular, dense nonvanishing, nonzero on S.
  obtain ⟨s₀, hs₀_reg, hs₀_dense, hs₀_S⟩ := exists_plane_section_s0 π hv_B S hS
  let Z₀ : Set X := (X.unitOpen s₀ : Set X)ᶜ
  have hZ₀_cl : IsClosed Z₀ := (X.unitOpen s₀).isOpen.isClosed_compl
  have hZ₀_ne : Z₀ ≠ Set.univ := by
    intro huniv
    obtain ⟨x₀, hx₀⟩ := hs₀_dense.nonempty
    have hnot : x₀ ∉ Z₀ := by simpa [Z₀] using hx₀
    rw [huniv] at hnot
    exact hnot (Set.mem_univ x₀)
  -- Extract the finite set G₀ of generic points of irreducible components of Z₀.
  obtain ⟨Comps, hComps_fin, hComps_cl, hComps_irred, hZ₀_eq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ₀_cl
  have : Fintype Comps := hComps_fin.fintype
  let genC : Comps → X := fun C => (hComps_irred C.1 C.2).genericPoint
  have hgenC_mem : ∀ C : Comps, genC C ∈ C.1 := fun C =>
    ((hComps_irred C.1 C.2).isGenericPoint_genericPoint (hComps_cl C.1 C.2)).mem
  let G₀ : Set X := Set.range genC
  have hG₀_fin : G₀.Finite := Set.finite_range genC
  have hG₀_sub : G₀ ⊆ Z₀ := by
    rintro _ ⟨C, rfl⟩
    rw [hZ₀_eq]
    exact ⟨C.1, C.2, hgenC_mem C⟩
  have hG₀_cov : ∀ x ∈ Z₀, ∃ C : Comps, x ≤ genC C := fun x hx => by
    rw [hZ₀_eq] at hx
    obtain ⟨C, hC, hxC⟩ := hx
    refine ⟨⟨C, hC⟩, ((hComps_irred C hC).isGenericPoint_genericPoint (hComps_cl C hC)).specializes hxC⟩
  -- Step 2: choose s₁ regular for B separating S relative to s₀ and nonvanishing on G₀.
  obtain ⟨s₁, hs₁_reg, hs₁_sep, hs₁_G₀⟩ :=
    exists_plane_section_s1 π hv_B hg_imm (u := u_raw_unit) (fun _ => rfl) hs₀_S hS G₀ hG₀_fin
  -- Step 3: choose s₂ regular for B covering Z₁ = Z₀ \ X.unitOpen s₁ (height < 1).
  let Z₁ : Set X := Z₀ \ (X.unitOpen s₁ : Set X)
  have hZ₁_cl : IsClosed Z₁ := hZ₀_cl.sdiff (X.unitOpen s₁).isOpen
  have hgen_s₀ : genericPoint X ∈ X.unitOpen s₀ := by
    by_contra hnot
    apply hZ₀_ne
    have hsub : (Set.univ : Set X) ⊆ Z₀ := by
      rw [← genericPoint_spec X]
      exact closure_minimal (Set.singleton_subset_iff.mpr hnot) hZ₀_cl
    exact Set.Subset.antisymm (Set.subset_univ _) hsub
  have hZ₁_ht : ∀ x ∈ Z₁, Order.height x < 1 := fun x hx => by
    obtain ⟨C, hxC⟩ := hG₀_cov x hx.1
    have hy_mem : genC C ∈ Z₀ := hG₀_sub ⟨C, rfl⟩
    have hy_unit : IsUnit (s₁ (genC C)) := hs₁_G₀ (genC C) ⟨C, rfl⟩
    have hne : x ≠ genC C := fun heq =>
      hx.2 (heq ▸ hs₁_reg.mem_unitOpen.mpr hy_unit)
    have hlt : x < genC C := lt_of_le_not_ge hxC fun hle =>
      hne (Specializes.antisymm hxC hle).eq.symm
    have hgen_lt : genC C < genericPoint X := by
      refine lt_of_le_not_ge (show genericPoint X ⤳ genC C from genericPoint_specializes (genC C)) fun hle => ?_
      have hy_open : genC C ∈ X.unitOpen s₀ :=
        (show genC C ⤳ genericPoint X from hle).mem_open (X.unitOpen s₀).isOpen hgen_s₀
      exact hy_mem hy_open
    have hy_ht : (Order.height (genC C) : ℕ∞) + 1 ≤ 2 := by
      have h1 : (Order.height (genC C) : ℕ∞) + 1 ≤ (Order.height (genericPoint X) : ℕ∞) :=
        Order.height_add_one_le hgen_lt
      have h2 : (Order.height (genericPoint X) : WithBot ℕ∞) ≤ topologicalKrullDim X :=
        Scheme.height_le_dim (genericPoint X)
      rw [hdim] at h2
      exact h1.trans (WithBot.coe_le_coe.mp h2)
    have hx_lt : (Order.height x : ℕ∞) + 1 ≤ (Order.height (genC C) : ℕ∞) :=
      Order.height_add_one_le hlt
    have hsum : (Order.height x : ℕ∞) + 2 ≤ 2 := by
      calc (Order.height x : ℕ∞) + 2
          = ((Order.height x : ℕ∞) + 1) + 1 := by ring
        _ ≤ (Order.height (genC C) : ℕ∞) + 1 := add_le_add hx_lt le_rfl
        _ ≤ 2 := hy_ht
    exact lt_of_not_ge fun hge => by
      have h1 : (1 : ℕ∞) ≤ (Order.height x : ℕ∞) := hge
      have : (3 : ℕ∞) ≤ (Order.height x : ℕ∞) + 2 := by
        calc (3 : ℕ∞) = 1 + 2 := rfl
          _ ≤ (Order.height x : ℕ∞) + 2 := add_le_add h1 le_rfl
      exact absurd (this.trans hsum) (by decide)
  have hcover : ∀ {Z : Set X} (hZ : IsClosed Z) {n : ℕ} (_hd : ∀ x ∈ Z, Order.height x < n),
      ∃ t : Fin n → X.Raw, (∀ i, B.Reg (t i)) ∧ ∀ x ∈ Z, ∃ i, IsUnit (t i x) := by
    intro Z hZ n
    induction n generalizing Z with
    | zero =>
      intro hd
      exact ⟨Fin.elim0, fun i => i.elim0, fun x hx => by simpa using hd x hx⟩
    | succ n ih =>
      intro hd
      obtain ⟨Comps', hCf, hCcl, hCirr, hZeq⟩ :=
        NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
      have : Fintype Comps' := hCf.fintype
      let gen' : Comps' → X := fun C => (hCirr C.1 C.2).genericPoint
      obtain ⟨s', hs'_reg, hs'_G⟩ := exists_avoid_finset_of_generates π hv_B (G := Set.range gen') (Set.finite_range _)
      have h' : ∀ x ∈ Z \ (X.unitOpen s' : Set X), Order.height x < n := fun x hx => by
        have hxZ : x ∈ Z := hx.1
        rw [hZeq] at hxZ
        obtain ⟨C, hC, hxC⟩ := hxZ
        let C' : Comps' := ⟨C, hC⟩
        have hxC' : x ≤ gen' C' := ((hCirr C hC).isGenericPoint_genericPoint (hCcl C hC)).specializes hxC
        have hlt' : x < gen' C' := lt_of_le_not_ge hxC' fun hle =>
          hx.2 ((show x ⤳ gen' C' from hle).mem_open (X.unitOpen s').isOpen
            (hs'_reg.mem_unitOpen.mpr (hs'_G (gen' C') ⟨C', rfl⟩)))
        have hgen'C : gen' C' ∈ C := ((hCirr C hC).isGenericPoint_genericPoint (hCcl C hC)).mem
        have hi := lt_of_le_of_lt (Order.height_add_one_le hlt') (hd (gen' C') (hZeq ▸ ⟨C, hC, hgen'C⟩))
        rw [Nat.cast_succ] at hi
        exact lt_of_not_ge fun hn => hi.not_ge (add_le_add hn le_rfl)
      obtain ⟨t', ht'_reg, ht'_cov⟩ := ih (hZ.sdiff (X.unitOpen s').isOpen) h'
      refine ⟨Fin.cons s' t', Fin.cases hs'_reg ht'_reg, fun x hx => ?_⟩
      by_cases hu : x ∈ X.unitOpen s'
      · exact ⟨0, hs'_reg.mem_unitOpen.mp hu⟩
      · obtain ⟨i, hi⟩ := ht'_cov x ⟨hx, hu⟩
        exact ⟨i.succ, hi⟩
  obtain ⟨t₂, ht₂_reg, ht₂_cov⟩ := hcover hZ₁_cl hZ₁_ht
  let s₂ : X.Raw := t₂ 0
  have hs₂_reg : B.Reg s₂ := ht₂_reg 0
  -- Step 4: ![s₀, s₁, s₂] generates B and gives the finite separating plane projection.
  let s : Fin 3 → X.Raw := ![s₀, s₁, s₂]
  have hs_reg : ∀ i : Fin 3, B.Reg (s i) := fun i => by fin_cases i <;> assumption
  have hs_gen : B.Generates s := by
    refine ⟨hs_reg, fun x => ?_⟩
    by_cases hx0 : x ∈ X.unitOpen s₀
    · exact ⟨0, hs₀_reg.mem_unitOpen.mp hx0⟩
    · by_cases hx1 : x ∈ X.unitOpen s₁
      · exact ⟨1, hs₁_reg.mem_unitOpen.mp hx1⟩
      · obtain ⟨i, hi⟩ := ht₂_cov x ⟨hx0, hx1⟩
        rw [Fin.eq_zero i] at hi
        exact ⟨2, hs₂_reg.mem_unitOpen.mp (hs₂_reg.mem_unitOpen.mpr hi)⟩
  let q : X ⟶ P2p k := prod.lift π hs_gen.hom
  have hq_fin : IsFinite q := hs_gen.isFinite π hB_amp
  have hq_iso : (q.lineMap (O2p k)).Isomorphic B := by
    have hc : q.lineMap (O2p k) = hs_gen.hom.lineMap (PSpace.O1 (Fin 3)) :=
      PSpace.prod_lift_lineMap_relO1 π hs_gen.hom
    rw [hc]
    exact hs_gen.hom_lineMap
  refine ⟨q, prod.lift_fst π hs_gen.hom, hq_iso, hq_fin, ?_⟩
  intro a ha b hb hab
  by_contra hne
  have heq_gen : hs_gen.hom.pt a = hs_gen.hom.pt b := by
    rw [prod.lift_snd] at hab
    exact hab
  let x₀ : Sp k := IsLocalRing.closedPoint k
  let h_s : PSpace.HasCoords hs_gen.hom s := hs_gen.hasCoords
  let u_inv : X.Rawˣ := h_s.unit⁻¹
  have hev_rel : ∀ i : Fin 3,
      a.eval (s i) * a.eval u_inv.val = b.eval (s i) * b.eval u_inv.val := fun i => by
    have hraw_eq : a.hom.rawMap (s i) x₀ * a.hom.rawMap u_inv.val x₀ =
        b.hom.rawMap (s i) x₀ * b.hom.rawMap u_inv.val x₀ := by
      have h1 : (hs_gen.hom.pt a).hom.rawMap (PSpace.X i) =
          (hs_gen.hom.pt b).hom.rawMap (PSpace.X i) :=
        congrArg (fun f => f.rawMap (PSpace.X i)) (congrArg Scheme.pt.hom heq_gen)
      have ha_eq : a.hom.rawMap (s i) * a.hom.rawMap u_inv.val =
          (hs_gen.hom.pt a).hom.rawMap (PSpace.X i) := by
        have h3 : a.hom.rawMap (h_s.unit.val) * a.hom.rawMap (hs_gen.hom.rawMap (PSpace.X i)) =
            a.hom.rawMap (s i) := by
          rw [← map_mul]
          exact congrArg a.hom.rawMap (h_s.unit_mul i)
        have hcomp_a : a.hom.rawMap (hs_gen.hom.rawMap (PSpace.X i)) =
            (hs_gen.hom.pt a).hom.rawMap (PSpace.X i) :=
          congrArg (fun φ => φ (PSpace.X i)) (Scheme.Hom.comp_rawMap a.hom hs_gen.hom).symm
        calc a.hom.rawMap (s i) * a.hom.rawMap u_inv.val
            = a.hom.rawMap (h_s.unit.val) * a.hom.rawMap (hs_gen.hom.rawMap (PSpace.X i)) *
                a.hom.rawMap u_inv.val := by rw [h3]
          _ = (hs_gen.hom.pt a).hom.rawMap (PSpace.X i) *
                (a.hom.rawMap u_inv.val * a.hom.rawMap (h_s.unit.val)) := by
              rw [hcomp_a]; ring
          _ = (hs_gen.hom.pt a).hom.rawMap (PSpace.X i) := by
              have hinv : a.hom.rawMap u_inv.val * a.hom.rawMap (h_s.unit.val) = 1 := by
                rw [← map_mul, ← Units.val_mul, show u_inv * h_s.unit = 1 from inv_mul_cancel h_s.unit,
                  Units.val_one, map_one]
              rw [hinv, mul_one]
      have hb_eq : b.hom.rawMap (s i) * b.hom.rawMap u_inv.val =
          (hs_gen.hom.pt b).hom.rawMap (PSpace.X i) := by
        have h3 : b.hom.rawMap (h_s.unit.val) * b.hom.rawMap (hs_gen.hom.rawMap (PSpace.X i)) =
            b.hom.rawMap (s i) := by
          rw [← map_mul]
          exact congrArg b.hom.rawMap (h_s.unit_mul i)
        have hcomp_b : b.hom.rawMap (hs_gen.hom.rawMap (PSpace.X i)) =
            (hs_gen.hom.pt b).hom.rawMap (PSpace.X i) :=
          congrArg (fun φ => φ (PSpace.X i)) (Scheme.Hom.comp_rawMap b.hom hs_gen.hom).symm
        calc b.hom.rawMap (s i) * b.hom.rawMap u_inv.val
            = b.hom.rawMap (h_s.unit.val) * b.hom.rawMap (hs_gen.hom.rawMap (PSpace.X i)) *
                b.hom.rawMap u_inv.val := by rw [h3]
          _ = (hs_gen.hom.pt b).hom.rawMap (PSpace.X i) *
                (b.hom.rawMap u_inv.val * b.hom.rawMap (h_s.unit.val)) := by
              rw [hcomp_b]; ring
          _ = (hs_gen.hom.pt b).hom.rawMap (PSpace.X i) := by
              have hinv : b.hom.rawMap u_inv.val * b.hom.rawMap (h_s.unit.val) = 1 := by
                rw [← map_mul, ← Units.val_mul, show u_inv * h_s.unit = 1 from inv_mul_cancel h_s.unit,
                  Units.val_one, map_one]
              rw [hinv, mul_one]
      have hrel := congrFun (ha_eq.trans (h1.trans hb_eq.symm)) x₀
      simpa only [Pi.mul_apply] using hrel
    have hres := congrArg ((Sp k).res x₀) hraw_eq
    rw [map_mul, map_mul] at hres
    have h1 : ((Sp k).ptRes x₀).toRingHom (a.eval (s i) * a.eval u_inv.val) =
        ((Sp k).ptRes x₀).toRingHom (b.eval (s i) * b.eval u_inv.val) := by
      rw [map_mul, map_mul, ptRes_toRingHom_eval_raw π a (hS a ha),
        ptRes_toRingHom_eval_raw π a (hS a ha), ptRes_toRingHom_eval_raw π b (hS b hb),
        ptRes_toRingHom_eval_raw π b (hS b hb)]
      exact hres
    exact ((Sp k).ptRes x₀).toRingHom.injective h1
  have hu_a : IsUnit (a.eval (h_s.unit.val)) :=
    (Scheme.isUnit_of_mem_unitOpen (by
      change a.support ∈ X.unitOpen (h_s.unit.val)
      rw [Scheme.unitOpen_eq_top.mpr (Units.isUnit _)]
      trivial)).map a.evalOs
  have hu_b : IsUnit (b.eval (h_s.unit.val)) :=
    (Scheme.isUnit_of_mem_unitOpen (by
      change b.support ∈ X.unitOpen (h_s.unit.val)
      rw [Scheme.unitOpen_eq_top.mpr (Units.isUnit _)]
      trivial)).map b.evalOs
  have hinv_of : ∀ (u_pt : X.pt k), u_pt.eval u_inv.val = (u_pt.eval (h_s.unit.val))⁻¹ := fun u_pt => by
    apply eq_inv_of_mul_eq_one_right
    have h1 : u_pt.eval (h_s.unit.val) * u_pt.eval u_inv.val =
        u_pt.eval ((h_s.unit * u_inv).val) := by
      rw [Units.val_mul, map_mul]
    rw [h1, show h_s.unit * u_inv = 1 from mul_inv_cancel h_s.unit, Units.val_one, map_one]
  have hinv_a : a.eval u_inv.val = (a.eval (h_s.unit.val))⁻¹ := hinv_of a
  have hinv_b : b.eval u_inv.val = (b.eval (h_s.unit.val))⁻¹ := hinv_of b
  have hcross_of : ∀ i : Fin 3,
      a.eval (s i) * b.eval (h_s.unit.val) = b.eval (s i) * a.eval (h_s.unit.val) := fun i => by
    let ua : k := a.eval (h_s.unit.val)
    let ub : k := b.eval (h_s.unit.val)
    have hr := hev_rel i
    rw [hinv_a, hinv_b] at hr
    have h1 := congrArg (· * (ua * ub)) hr
    have h2 : a.eval (s i) * ua⁻¹ * (ua * ub) = a.eval (s i) * ub := by
      calc _ = a.eval (s i) * (ua * ua⁻¹) * ub := by ring
        _ = a.eval (s i) * ub := by rw [mul_inv_cancel₀ hu_a.ne_zero, mul_one]
    have h3 : b.eval (s i) * ub⁻¹ * (ua * ub) = b.eval (s i) * ua := by
      calc _ = b.eval (s i) * (ub * ub⁻¹) * ua := by ring
        _ = b.eval (s i) * ua := by rw [mul_inv_cancel₀ hu_b.ne_zero, mul_one]
    rw [h2, h3] at h1
    exact h1
  have hmul_big : (a.eval (s 1) * b.eval (s 0) - b.eval (s 1) * a.eval (s 0)) *
      (a.eval (s 0) * b.eval (h_s.unit.val)) = 0 := by
    have h0 := hcross_of 0
    have h1 := hcross_of 1
    have hstep : a.eval (s 1) * b.eval (s 0) * (a.eval (s 0) * b.eval (h_s.unit.val)) =
        b.eval (s 1) * a.eval (s 0) * (a.eval (s 0) * b.eval (h_s.unit.val)) := by
      calc a.eval (s 1) * b.eval (s 0) * (a.eval (s 0) * b.eval (h_s.unit.val))
          = (a.eval (s 1) * b.eval (h_s.unit.val)) * (a.eval (s 0) * b.eval (s 0)) := by ring
        _ = (b.eval (s 1) * a.eval (h_s.unit.val)) * (a.eval (s 0) * b.eval (s 0)) := by rw [h1]
        _ = (b.eval (s 1) * a.eval (s 0)) * (a.eval (s 0) * b.eval (h_s.unit.val)) := by rw [h0]; ring
    linear_combination hstep
  have hs0a : a.eval (s 0) ≠ 0 := hs₀_S a ha
  have hne0 : a.eval (s 0) * b.eval (h_s.unit.val) ≠ 0 := mul_ne_zero hs0a hu_b.ne_zero
  exact hs₁_sep a ha b hb hne (sub_eq_zero.mp ((mul_eq_zero.mp hmul_big).resolve_right hne0))

end PlaneProjection

end DML.BoundedFamilyMain
