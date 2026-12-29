import InvariantOpen
import ContractedCurve
import ContractionPicard
import LogObstruction

/-! Noetherian finiteness of each fixed-step contraction stratum on an integral
surface, and extraction of arbitrarily many contracted curves with pairwise
distinct closed images (either from `oneStepContracted` or from a long
contraction chain). -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Function Order
open OAI.NumberTheory.Vojta.Geometry

/-- Points whose curve is contracted in one step to a closed point
with Zariski-dense forward orbit. -/
def oneStepContracted {X : Scheme.{0}} (f : X ⟶ X) : Set X :=
  {z | ¬ IsClosed {z} ∧ IsClosed {f z} ∧ hull f (f z) = univ}

section Topology

/-- On any scheme, a point has height zero iff its singleton is closed. -/
theorem height_eq_zero_iff_isClosed {X : Scheme.{0}} (x : X) :
    Order.height x = 0 ↔ IsClosed {x} := by
  constructor
  · intro h
    apply isClosed_of_closure_subset
    intro y hy
    have hyx : y ≤ x := specializes_iff_mem_closure.mpr hy
    have hxy : x ≤ y := (Order.height_eq_zero.mp h) hyx
    exact mem_singleton_iff.mpr ((show x ⤳ y from hyx).antisymm (show y ⤳ x from hxy)).eq.symm
  · intro h
    apply Order.height_eq_zero.mpr
    intro y hyx
    have hycl : y ∈ closure ({x} : Set X) := specializes_iff_mem_closure.mp (show x ⤳ y from hyx)
    rw [h.closure_eq] at hycl
    exact le_of_eq (mem_singleton_iff.mp hycl).symm

/-- In an integral Noetherian surface of Krull dimension 2, every nonclosed point
other than the generic point has height 1. -/
theorem height_eq_one_of_not_isClosed {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (hd : topologicalKrullDim X = 2)
    {z : X} (hnc : ¬ IsClosed {z}) (hg : z ≠ genericPoint X) :
    Order.height z = 1 := by
  have hgen2 : Order.height (genericPoint X) = 2 := by
    have hpt : (Order.height (genericPoint X) : WithBot ℕ∞) = (2 : ℕ∞) :=
      (Scheme.dim_eq_height (fun w => genericPoint_specializes w)).symm.trans hd
    exact WithBot.coe_injective hpt
  obtain ⟨p, hp, hcp⟩ := (isClosed_closure (s := {z})).exists_closed_singleton
    isIrreducible_singleton.closure.nonempty
  have hne_pz : z ≠ p := fun e => hnc (e ▸ hcp)
  have hlt_pz : p < z := lt_of_le_not_ge (specializes_iff_mem_closure.mpr hp) (fun hrev =>
    hne_pz ((show z ⤳ p from specializes_iff_mem_closure.mpr hp).antisymm hrev).eq)
  have h1 : (1 : ℕ∞) ≤ Order.height z := by
    have h0 : Order.height p = 0 := (height_eq_zero_iff_isClosed p).mpr hcp
    have := Order.height_add_one_le hlt_pz
    rwa [h0, zero_add] at this
  have hlt_top : z < genericPoint X := lt_of_le_not_ge (genericPoint_specializes z) (fun hrev =>
    hg ((show genericPoint X ⤳ z from genericPoint_specializes z).antisymm hrev).eq.symm)
  have hle2 : Order.height z + 1 ≤ 2 := by
    have := Order.height_add_one_le hlt_top
    rwa [hgen2] at this
  have hle1 : Order.height z ≤ 1 := by
    cases h_eq : Order.height z with
    | top =>
      rw [h_eq] at hle2
      exact absurd hle2 (by decide)
    | coe n =>
      have hn : n + 1 ≤ 2 := by
        have : (n : ℕ∞) + 1 ≤ 2 := h_eq ▸ hle2
        exact_mod_cast this
      have : n ≤ 1 := by omega
      exact_mod_cast this
  exact le_antisymm hle1 h1

/-- On an integral Noetherian surface (Krull dimension 2), any proper closed subset contains
only finitely many height-1 points. -/
theorem finite_height_one_in_closed {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (hd : topologicalKrullDim X = 2) {Z : Set X}
    (hZ : IsClosed Z) (hZ_ne : genericPoint X ∉ Z) :
    {z ∈ Z | Order.height z = 1}.Finite := by
  obtain ⟨C, hCfin, hCcl, hCirr, hCcov⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have : Finite C := hCfin.to_subtype
  let ZU (U : C) : IrreducibleCloseds X := ⟨U.1, hCirr U.1 U.2, hCcl U.1 U.2⟩
  have hsub : {z ∈ Z | Order.height z = 1} ⊆
      (fun U : C => (ZU U).isIrreducible.genericPoint) '' univ := by
    intro z ⟨hzZ, hz1⟩
    obtain ⟨U, hUC, hzU⟩ := Set.mem_sUnion.mp (hCcov ▸ hzZ)
    refine ⟨⟨U, hUC⟩, mem_univ _, ?_⟩
    let g := (ZU ⟨U, hUC⟩).isIrreducible.genericPoint
    have hgenU : IsGenericPoint g (ZU ⟨U, hUC⟩ : Set X) :=
      (ZU ⟨U, hUC⟩).isIrreducible.isGenericPoint_genericPoint (ZU ⟨U, hUC⟩).isClosed
    have hsp_gz : g ⤳ z := hgenU.specializes hzU
    have hnc_z : ¬ IsClosed {z} := fun hcl => by
      have h0 := (height_eq_zero_iff_isClosed z).mpr hcl
      exact (by decide : (1 : ℕ∞) ≠ 0) (hz1.symm.trans h0)
    have hg_ne : g ≠ genericPoint X := by
      intro hg
      have hU_ne : genericPoint X ∉ U := fun h => hZ_ne (hCcov ▸ mem_sUnion.mpr ⟨U, hUC, h⟩)
      have hgU : g ∈ (U : Set X) := by
        have h := subset_closure (mem_singleton g)
        rwa [hgenU] at h
      exact hU_ne (hg ▸ hgU)
    have hg_nc : ¬ IsClosed {g} := by
      intro hcl
      have hgeq : z = g := mem_singleton_iff.mp
        (show z ∈ ({g} : Set X) from hsp_gz.mem_closed hcl (mem_singleton g))
      exact hnc_z (hgeq ▸ hcl)
    by_contra hne
    exact hne (surface_specialization hd.le hsp_gz hg_ne hnc_z)
  exact (Set.finite_univ.image (fun U : C => (ZU U).isIrreducible.genericPoint)).subset hsub

end Topology

section Reduction

/-- A point in the isomorphism locus of a birational self-map cannot become closed
after one step if it was not closed. -/
private theorem not_isClosed_image_of_mem_preimage_isoLocus {K : Type} [Field K]
    {X : Scheme.{0}} (ρ : X ⟶ Sp K) [LocallyOfFiniteType ρ] (f : X ⟶ X) (hf : f ≫ ρ = ρ)
    {z : X} (hz : z ∈ f ⁻¹ᵁ isoLocus f) (hnc : ¬ IsClosed {z}) : ¬ IsClosed {f z} := by
  have : LocallyOfFiniteType (f ≫ ρ) := by rw [hf]; infer_instance
  obtain ⟨U, hU, hzU⟩ := mem_isoLocus.mp hz
  have : IsIso (f ∣_ U) := hU
  have : IsOpenImmersion (f ∣_ U) := inferInstance
  let V := f ⁻¹ᵁ U
  let z' : V.toScheme := ⟨z, hzU⟩
  have h1 := (U.ι ≫ ρ).height_eq_of_isOpenImmersion (f ∣_ U) z'
  have h2 := ρ.height_eq_of_isOpenImmersion U.ι ((f ∣_ U) z')
  have h3 := (f ≫ ρ).height_eq_of_isOpenImmersion V.ι z'
  have he : U.ι ((f ∣_ U) z') = f z := morphismRestrict_base_coe f U z'
  rw [he] at h2
  have hfh : Order.height (f z) = Order.height z :=
    h2.trans (h1.trans h3.symm)
  intro hcl
  have h0 : Order.height (f z) = 0 := (height_eq_zero_iff_isClosed (f z)).mpr hcl
  exact hnc ((height_eq_zero_iff_isClosed z).mp (hfh.symm.trans h0))

private theorem iterate_one_apply {α : Type*} (f : α → α) (x : α) : f^[1] x = f x := rfl

private theorem genericPoint_not_isClosed {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (hd : topologicalKrullDim X = 2) :
    ¬ IsClosed {genericPoint X} := by
  intro hcl
  have h0 : Order.height (genericPoint X) = 0 := (height_eq_zero_iff_isClosed _).mpr hcl
  have h2 : Order.height (genericPoint X) = 2 :=
    WithBot.coe_injective ((Scheme.dim_eq_height (fun w => genericPoint_specializes w)).symm.trans hd)
  exact (by decide : (2 : ℕ∞) ≠ 0) (h2.symm.trans h0)

/-- Each fixed-step contraction stratum is finite on an integral Noetherian surface. -/
theorem finite_step_stratum
    {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    [IsSeparated f] (hb : Birat f) (m : ℕ) :
    {z : X | ¬ IsClosed {z} ∧ IsClosed {(⇑f)^[m] z}}.Finite := by
  have := qp_noetherian π
  have := IsQuasiProjective.locallyOfFiniteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation f := Scheme.Hom.fp_iff_forall_fpAt.mpr fun x =>
    Scheme.Hom.FPAt.of_comp (g := π) (by rw [hf]; exact π.fpAt _) (π.fpAt _)
  have := hb.isDominant
  let W := isoLocus f
  let E : Set X := (f ⁻¹ᵁ W : Set X)ᶜ
  have hE_closed : IsClosed E := (f ⁻¹ᵁ W).isOpen.isClosed_compl
  have hE_ne : genericPoint X ∉ E := fun h => by
    have hmem : f (genericPoint X) ∈ W := by
      rw [fixes_generic]
      exact Birat.genericPoint_mem_isoLocus hb
    exact h hmem
  have hE_fin : {z ∈ E | Order.height z = 1}.Finite :=
    finite_height_one_in_closed hd hE_closed hE_ne
  have hgen2 : Order.height (genericPoint X) = 2 :=
    WithBot.coe_injective ((Scheme.dim_eq_height (fun w => genericPoint_specializes w)).symm.trans hd)
  induction m with
  | zero =>
    have h0 : {z : X | ¬ IsClosed {z} ∧ IsClosed {(⇑f)^[0] z}} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, iterate_zero_apply, mem_empty_iff_false, iff_false, not_and]
      intro hnc hcl
      exact hnc hcl
    rw [h0]
    exact Set.finite_empty
  | succ m ih =>
    cases m with
    | zero =>
      have hsub : {z : X | ¬ IsClosed {z} ∧ IsClosed {(⇑f)^[1] z}} ⊆
          {z ∈ E | Order.height z = 1} := by
        intro z ⟨hnc, hcl⟩
        rw [iterate_one] at hcl
        have hzE : z ∈ E := fun hzW => not_isClosed_image_of_mem_preimage_isoLocus π f hf hzW hnc hcl
        have hzg : z ≠ genericPoint X := by
          intro hg
          have hfz : f z = genericPoint X := by rw [hg, fixes_generic f]
          have hcl_gen : IsClosed {genericPoint X} := hfz ▸ hcl
          have h0 : Order.height (genericPoint X) = 0 := (height_eq_zero_iff_isClosed _).mpr hcl_gen
          exact (by decide : (2 : ℕ∞) ≠ 0) (hgen2.symm.trans h0)
        exact ⟨hzE, height_eq_one_of_not_isClosed hd hnc hzg⟩
      exact hE_fin.subset hsub
    | succ k =>
      have hsub : {z : X | ¬ IsClosed {z} ∧ IsClosed {(⇑f)^[k + 2] z}} ⊆
          {z ∈ E | Order.height z = 1} ∪
            ⋃ y ∈ {w : X | ¬ IsClosed {w} ∧ IsClosed {(⇑f)^[k + 1] w}},
              {z ∈ f ⁻¹' closure ({y} : Set X) | Order.height z = 1} := by
        intro z ⟨hnc, hcl⟩
        by_cases hzW : z ∈ f ⁻¹ᵁ W
        · right
          have hnc_fz : ¬ IsClosed {f z} :=
            not_isClosed_image_of_mem_preimage_isoLocus π f hf hzW hnc
          have hfz_mem : f z ∈ {w : X | ¬ IsClosed {w} ∧ IsClosed {(⇑f)^[k + 1] w}} :=
            ⟨hnc_fz, by simpa [iterate_succ_apply] using hcl⟩
          exact mem_biUnion hfz_mem ⟨subset_closure rfl, height_eq_one_of_not_isClosed hd hnc (by
            intro hg
            have hfix : (⇑f)^[k + 2] z = genericPoint X := by
              rw [hg, iterate_fixed (fixes_generic f)]
            have hcl_gen : IsClosed {genericPoint X} := hfix ▸ hcl
            have h0 : Order.height (genericPoint X) = 0 := (height_eq_zero_iff_isClosed _).mpr hcl_gen
            exact (by decide : (2 : ℕ∞) ≠ 0) (hgen2.symm.trans h0))⟩
        · left
          have hzE : z ∈ E := hzW
          have hzg : z ≠ genericPoint X := by
            intro hg
            have hfix : (⇑f)^[k + 2] z = genericPoint X := by
              rw [hg, iterate_fixed (fixes_generic f)]
            have hcl_gen : IsClosed {genericPoint X} := hfix ▸ hcl
            have h0 : Order.height (genericPoint X) = 0 := (height_eq_zero_iff_isClosed _).mpr hcl_gen
            exact (by decide : (2 : ℕ∞) ≠ 0) (hgen2.symm.trans h0)
          exact ⟨hzE, height_eq_one_of_not_isClosed hd hnc hzg⟩
      refine Set.Finite.subset (hE_fin.union (Set.Finite.biUnion ih fun y hy => ?_)) hsub
      refine finite_height_one_in_closed hd (isClosed_closure.preimage f.continuous) ?_
      intro hg
      have hmem : f (genericPoint X) ∈ closure ({y} : Set X) := hg
      rw [fixes_generic] at hmem
      have heq : y = genericPoint X :=
        ((genericPoint_specializes y).antisymm (specializes_iff_mem_closure.mpr hmem)).eq.symm
      have hfix : (⇑f)^[k + 1] y = genericPoint X := by
        rw [heq, iterate_fixed (fixes_generic f)]
      have hy_h : IsClosed {genericPoint X} := by
        have h1 := hy.2.1
        rw [hfix] at h1
        simpa using h1.isClosed_compl
      exact genericPoint_not_isClosed hd hy_h

/-- Extract `n` curves contracted in one step to pairwise distinct closed points
from an infinite set of one-step contractions. -/
theorem exists_distinct_oneStep_contracted (t : ArithmeticCandidate)
    (hb : Birat t.r.c.f) (hinf : (oneStepContracted t.r.c.f).Infinite) (n : ℕ) :
    ∃ c : Fin n → t.r.c.X,
      (∀ i, c i ∈ oneStepContracted t.r.c.f) ∧
      (∀ i, Order.height (c i) = 1) ∧
      (∀ i, t.r.c.f '' closure {c i} = {t.r.c.f (c i)}) ∧
      (∀ i, IsClosed {t.r.c.f (c i)}) ∧
      (∀ i j, i ≠ j → t.r.c.f (c i) ≠ t.r.c.f (c j)) := by
  have := qp_noetherian t.r.c.π
  have := hb.isDominant
  have hnt : Nontrivial t.r.c.X :=
    ⟨t.r.c.x, t.r.c.f t.r.c.x, fun e => Nat.zero_ne_one
      (t.r.c.distinct (show (⇑t.r.c.f)^[0] t.r.c.x = (⇑t.r.c.f)^[1] t.r.c.x from e))⟩
  have hgen_ne (z : t.r.c.X) (hz : z ∈ oneStepContracted t.r.c.f) :
      Order.height z = 1 := by
    refine height_eq_one_of_not_isClosed t.r.c.dim hz.1 ?_
    intro hg
    have hfz : t.r.c.f z = genericPoint t.r.c.X := by
      rw [hg, fixes_generic t.r.c.f]
    have hcl : IsClosed {genericPoint t.r.c.X} := hfz ▸ hz.2.1
    have h0 : Order.height (genericPoint t.r.c.X) = 0 :=
      (height_eq_zero_iff_isClosed _).mpr hcl
    have h2 : Order.height (genericPoint t.r.c.X) = 2 :=
      WithBot.coe_injective ((Scheme.dim_eq_height (fun w => genericPoint_specializes w)).symm.trans t.r.c.dim)
    exact (by decide : (2 : ℕ∞) ≠ 0) (h2.symm.trans h0)
  have hstep : ∀ m : ℕ, ∀ S : Set t.r.c.X, S ⊆ oneStepContracted t.r.c.f → S.Infinite →
      ∃ c : Fin m → t.r.c.X, (∀ i, c i ∈ S) ∧ ∀ i j, i ≠ j → t.r.c.f (c i) ≠ t.r.c.f (c j) := by
    intro m
    induction m with
    | zero =>
      intro _ _ _
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro S hS hSinf
      obtain ⟨z₀, hz₀⟩ := hSinf.nonempty
      have hcl_fib : IsClosed (t.r.c.f ⁻¹' {t.r.c.f z₀}) :=
        ((hS hz₀).2.1).preimage t.r.c.f.continuous
      have hfin_inter : (S ∩ t.r.c.f ⁻¹' {t.r.c.f z₀}).Finite := by
        refine (finite_height_one_in_closed t.r.c.dim hcl_fib fun hg => ?_).subset ?_
        · have hfz : t.r.c.f (genericPoint t.r.c.X) = t.r.c.f z₀ := hg
          rw [fixes_generic] at hfz
          have h0 : Order.height (t.r.c.f z₀) = 0 :=
            (height_eq_zero_iff_isClosed _).mpr (hfz ▸ (hS hz₀).2.1)
          have h2 : Order.height (genericPoint t.r.c.X) = 2 :=
            WithBot.coe_injective ((Scheme.dim_eq_height (fun w => genericPoint_specializes w)).symm.trans t.r.c.dim)
          have hfz0 : Order.height (genericPoint t.r.c.X) = 0 := hfz ▸ h0
          exact (by decide : (2 : ℕ∞) ≠ 0) (h2.symm.trans hfz0)
        · intro z ⟨hzS, hfz⟩
          exact ⟨hfz, hgen_ne z (hS hzS)⟩
      have hS'inf : (S \ t.r.c.f ⁻¹' {t.r.c.f z₀}).Infinite := by
        have hsdiff : S \ t.r.c.f ⁻¹' {t.r.c.f z₀} = S \ (S ∩ t.r.c.f ⁻¹' {t.r.c.f z₀}) := by
          ext z; simp
        rw [hsdiff]
        exact hSinf.sdiff hfin_inter
      have hS'sub : S \ t.r.c.f ⁻¹' {t.r.c.f z₀} ⊆ oneStepContracted t.r.c.f :=
        fun z hz => hS hz.1
      obtain ⟨c', hc'S', hne'⟩ := ih _ hS'sub hS'inf
      refine ⟨Fin.cons z₀ c', ?_, ?_⟩
      · intro i
        refine Fin.cases hz₀ (fun j => (hc'S' j).1) i
      · intro i j hij
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
        · exact (hij rfl).elim
        · intro heq
          exact (hc'S' b).2 (mem_preimage.mpr heq.symm)
        · intro heq
          exact (hc'S' a).2 (mem_preimage.mpr heq)
        · exact hne' a b (fun h => hij (congrArg Fin.succ h))
  obtain ⟨c, hc, hne⟩ := hstep n (oneStepContracted t.r.c.f) Subset.rfl hinf
  refine ⟨c, hc, fun i => hgen_ne (c i) (hc i), fun i => ?_, fun i => (hc i).2.1, hne⟩
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hsub : closure ({c i} : Set t.r.c.X) ⊆ t.r.c.f ⁻¹' {t.r.c.f (c i)} :=
      ((hc i).2.1.preimage t.r.c.f.continuous).closure_subset_iff.mpr (singleton_subset_iff.mpr rfl)
    exact mem_singleton_iff.mpr (hsub hx)
  · rintro _ rfl
    exact ⟨c i, subset_closure rfl, rfl⟩

/-- For any arithmetic candidate with a birational self-map and any `n : ℕ`,
there exist `n` irreducible curves contracted in one step by `f^[n]` to `n`
pairwise distinct closed points (taking the last `n` steps before the minimal
contraction time of a curve with contraction time at least `n`). -/
theorem exists_distinct_contracted_curves (t : ArithmeticCandidate)
    (hb : Birat t.r.c.f) (n : ℕ) :
    ∃ c : Fin n → t.r.c.X,
      (∀ i, Order.height (c i) = 1) ∧
      (∀ i, morphismIterate t.r.c.f n '' closure {c i} =
        {morphismIterate t.r.c.f n (c i)}) ∧
      (∀ i, IsClosed {morphismIterate t.r.c.f n (c i)}) ∧
      (∀ i j, i ≠ j →
        morphismIterate t.r.c.f n (c i) ≠ morphismIterate t.r.c.f n (c j)) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  classical
  have := qp_noetherian t.r.c.π
  have := IsQuasiProjective.isSeparated t.r.c.π
  have : IsSeparated (t.r.c.f ≫ t.r.c.π) := by rw [t.r.c.over]; infer_instance
  have := IsSeparated.of_comp t.r.c.f t.r.c.π
  have := IsQuasiProjective.locallyOfFiniteType t.r.c.π
  have := LocallyOfFiniteType.jacobsonSpace t.r.c.π
  have : LocallyOfFinitePresentation t.r.c.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation t.r.c.f := Scheme.Hom.fp_iff_forall_fpAt.mpr fun x =>
    Scheme.Hom.FPAt.of_comp (g := t.r.c.π) (by rw [t.r.c.over]; exact t.r.c.π.fpAt _) (t.r.c.π.fpAt _)
  have := hb.isDominant
  have hnt : Nontrivial t.r.c.X :=
    ⟨t.r.c.x, t.r.c.f t.r.c.x, fun e => Nat.zero_ne_one
      (t.r.c.distinct (show (⇑t.r.c.f)^[0] t.r.c.x = (⇑t.r.c.f)^[1] t.r.c.x from e))⟩
  have hgen2 : Order.height (genericPoint t.r.c.X) = 2 :=
    WithBot.coe_injective ((Scheme.dim_eq_height (fun w => genericPoint_specializes w)).symm.trans t.r.c.dim)
  let P (k : ℕ) : Set t.r.c.X :=
    {z | ¬ IsClosed {z} ∧ IsClosed {(⇑t.r.c.f)^[k] z} ∧ hull t.r.c.f ((⇑t.r.c.f)^[k] z) = univ}
  have hP_fin (k : ℕ) : (P k).Finite :=
    (finite_step_stratum t.r.c.π t.r.c.dim t.r.c.f t.r.c.over hb k).subset fun _ h => ⟨h.1, h.2.1⟩
  have hhull_sub_gen : ∀ (w : t.r.c.X) (a b : ℕ),
      hull t.r.c.f ((⇑t.r.c.f)^[b + a] w) ⊆ hull t.r.c.f ((⇑t.r.c.f)^[a] w) := by
    intro w a b
    apply hull_subset isClosed_closure
    intro j
    rw [← iterate_add_apply, show j + (b + a) = (j + b) + a by omega, iterate_add_apply]
    exact in_hull t.r.c.f ((⇑t.r.c.f)^[a] w) (j + b)
  have hpre_fin (d : ℕ) : ∀ k : ℕ, ((⇑t.r.c.f)^[k] ⁻¹' P d).Finite := by
    intro k
    induction k with
    | zero => exact hP_fin d
    | succ k ih =>
      have hsub : (⇑t.r.c.f)^[k + 1] ⁻¹' P d ⊆
          ⋃ y ∈ (⇑t.r.c.f)^[k] ⁻¹' P d,
            {z ∈ t.r.c.f ⁻¹' closure ({y} : Set t.r.c.X) | Order.height z = 1} := by
        intro z hz
        rw [mem_preimage, iterate_succ_apply] at hz
        have hclosed_iter : ∀ (m : ℕ) (w : t.r.c.X), IsClosed {w} → IsClosed {(⇑t.r.c.f)^[m] w} := by
          intro m; induction m with
          | zero => intro w hw; exact hw
          | succ m ihm =>
            intro w hw
            rw [iterate_succ_apply]
            exact ihm (t.r.c.f w) (t.r.c.f.closePoints_subset_preimage_closedPoints (a := w) hw)
        have hnc_fz : ¬ IsClosed {t.r.c.f z} := fun hcl =>
          hz.1 (hclosed_iter k (t.r.c.f z) hcl)
        have hnc_z : ¬ IsClosed {z} := fun hcz =>
          hnc_fz (t.r.c.f.closePoints_subset_preimage_closedPoints (a := z) hcz)
        have hyP : t.r.c.f z ∈ (⇑t.r.c.f)^[k] ⁻¹' P d := mem_preimage.mpr hz
        exact mem_biUnion hyP ⟨subset_closure (mem_singleton (t.r.c.f z)),
          height_eq_one_of_not_isClosed t.r.c.dim hnc_z (by
            intro hg
            have hfix : (⇑t.r.c.f)^[k] (t.r.c.f z) = genericPoint t.r.c.X := by
              rw [hg, fixes_generic, iterate_fixed (fixes_generic t.r.c.f)]
            have hy_h : IsClosed {genericPoint t.r.c.X} := by
              have h1 := hz.2.1
              rw [hfix, iterate_fixed (fixes_generic t.r.c.f)] at h1
              exact h1
            exact genericPoint_not_isClosed t.r.c.dim hy_h)⟩
      refine Set.Finite.subset (Set.Finite.biUnion ih fun y hy =>
        finite_height_one_in_closed t.r.c.dim (isClosed_closure.preimage t.r.c.f.continuous) (fun hg => by
          have hmem : t.r.c.f (genericPoint t.r.c.X) ∈ closure ({y} : Set t.r.c.X) := hg
          rw [fixes_generic] at hmem
          have heq : y = genericPoint t.r.c.X :=
            ((genericPoint_specializes y).antisymm (specializes_iff_mem_closure.mpr hmem)).eq.symm
          have hfix : (⇑t.r.c.f)^[k] y = genericPoint t.r.c.X := by
            rw [heq, iterate_fixed (fixes_generic t.r.c.f)]
          have hy_h : IsClosed {genericPoint t.r.c.X} := by
            have h1 := hy.2.1
            rw [hfix, iterate_fixed (fixes_generic t.r.c.f)] at h1
            exact h1
          exact genericPoint_not_isClosed t.r.c.dim hy_h)) hsub
  have hP_con : contractedToDense t.r.c.f = ⋃ m : ℕ, P m := by
    ext z
    simp only [contractedToDense, P, mem_ofPred_eq, mem_iUnion, exists_and_left]
  have hfin_n : ((⋃ m : Fin n, P m.1) ∪ ⋃ k : Fin n, (⇑t.r.c.f)^[k.1] ⁻¹' P n).Finite :=
    (Set.finite_iUnion fun m : Fin n => hP_fin m.1).union
      (Set.finite_iUnion fun k : Fin n => hpre_fin n k.1)
  have hnot_sub : ¬ contractedToDense t.r.c.f ⊆
      (⋃ m : Fin n, P m.1) ∪ ⋃ k : Fin n, (⇑t.r.c.f)^[k.1] ⁻¹' P n :=
    fun hsub => t.infinite_contractions hb (hfin_n.subset hsub)
  obtain ⟨z, hz_con, hz_not⟩ := Set.not_subset.mp hnot_sub
  rw [hP_con] at hz_con
  obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp hz_con
  have hex_cl : ∃ k : ℕ, IsClosed {(⇑t.r.c.f)^[k] z} := ⟨m, hzm.2.1⟩
  let r := Nat.find hex_cl
  have hr_cl : IsClosed {(⇑t.r.c.f)^[r] z} := Nat.find_spec hex_cl
  have hr_min : ∀ k < r, ¬ IsClosed {(⇑t.r.c.f)^[k] z} := fun k hk => Nat.find_min hex_cl hk
  have hrm : r ≤ m := Nat.find_le hzm.2.1
  have hden : hull t.r.c.f ((⇑t.r.c.f)^[r] z) = univ := by
    have heq_m : (⇑t.r.c.f)^[m] z = (⇑t.r.c.f)^[(m - r) + r] z := by congr 1; omega
    exact eq_univ_of_univ_subset (hzm.2.2 ▸ heq_m ▸ hhull_sub_gen z r (m - r))
  have hrn : n ≤ r := by
    by_contra hlt
    exact hz_not (Or.inl (mem_iUnion.mpr ⟨⟨r, not_le.mp hlt⟩, ⟨hzm.1, hr_cl, hden⟩⟩))
  have hzr : z ∈ P r := ⟨hzm.1, hr_cl, hden⟩
  let q := (⇑t.r.c.f)^[r] z
  have hq_cl : IsClosed {q} := hzr.2.1
  have hq_den : hull t.r.c.f q = univ := hzr.2.2
  have hinj := dense_closed_wanders t.r.c.π t.r.c.f t.r.c.over q hq_cl hq_den hnt
  let c : Fin n → t.r.c.X := fun i => (⇑t.r.c.f)^[r - 1 - i.1] z
  let F : t.r.c.X ⟶ t.r.c.X := morphismIterate t.r.c.f n
  have hiter_apply : ∀ (k : ℕ) (x : t.r.c.X), (morphismIterate t.r.c.f k) x = (⇑t.r.c.f)^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [morphismIterate, Scheme.Hom.comp_apply, ih, iterate_succ_apply']
  have hF_eq : ∀ i : Fin n, F (c i) = (⇑t.r.c.f)^[n - 1 - i.1] q := by
    intro i
    dsimp [F, c, q]
    have hi : i.1 < n := i.2
    rw [hiter_apply, ← iterate_add_apply, ← iterate_add_apply]
    have heq : n + (r - 1 - i.1) = (n - 1 - i.1) + r := by omega
    rw [heq]
  have hclosed_iter : ∀ (k : ℕ) (x : t.r.c.X), IsClosed {x} → IsClosed {(⇑t.r.c.f)^[k] x} := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih =>
      intro x hx
      rw [iterate_succ_apply]
      exact ih (t.r.c.f x) (t.r.c.f.closePoints_subset_preimage_closedPoints (a := x) hx)
  have hcl_F : ∀ i : Fin n, IsClosed {F (c i)} := by
    intro i
    rw [hF_eq i]
    exact hclosed_iter (n - 1 - i.1) q hq_cl
  have hF_gen : ∀ k : ℕ, (morphismIterate t.r.c.f k) (genericPoint t.r.c.X) = genericPoint t.r.c.X := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hiter_apply, iterate_succ_apply, fixes_generic, ← hiter_apply, ih]
  have hheight : ∀ i : Fin n, Order.height (c i) = 1 := by
    intro i
    have hi : i.1 < n := i.2
    refine height_eq_one_of_not_isClosed t.r.c.dim (hr_min (r - 1 - i.1) (by omega)) ?_
    intro hg
    have hFz : F (c i) = genericPoint t.r.c.X := by rw [hg, hF_gen n]
    have hcl_gen : IsClosed {genericPoint t.r.c.X} := hFz ▸ hcl_F i
    have h0 : Order.height (genericPoint t.r.c.X) = 0 := (height_eq_zero_iff_isClosed _).mpr hcl_gen
    exact (by decide : (2 : ℕ∞) ≠ 0) (hgen2.symm.trans h0)
  refine ⟨c, hheight, fun i => ?_, hcl_F, fun i j hij => ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hsub : closure ({c i} : Set t.r.c.X) ⊆ F ⁻¹' {F (c i)} :=
        ((hcl_F i).preimage F.continuous).closure_subset_iff.mpr
          (singleton_subset_iff.mpr (mem_preimage.mpr (rfl : F (c i) = F (c i))))
      exact mem_singleton_iff.mpr (hsub hx)
    · rintro _ rfl
      exact ⟨c i, subset_closure rfl, rfl⟩
  · rw [hF_eq i, hF_eq j]
    intro heq
    have hsub : n - 1 - i.1 = n - 1 - j.1 := hinj heq
    have hi : i.1 < n := i.2
    have hj : j.1 < n := j.2
    exact hij (Fin.ext (by omega))

end Reduction
end DML
