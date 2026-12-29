import FieldDescent
import SurfaceStatement
import BiratReduction
import BackwardGraph
import DenseReturn
import Collision
import LocalObstruction
import NormalizedChain
import BiratMorphismDML

/-! # Section 3 & Section 11: Open Surface Reductions and Local Criterion -/

@[expose] public noncomputable section

namespace DML.OpenSurface

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry

/-! ## Part 1: Section 3 Elementary Reductions (`§3.1`) -/

section ElementaryReductions

variable {X : Type*} (f : X → X) (x : X)

/-- In a sober Noetherian `T₀` space, any closed subset with antisymmetric specialization is finite. -/
theorem finite_of_specialization_eq {X : Type*} [TopologicalSpace X] [T0Space X]
    [QuasiSober X] [NoetherianSpace X] {S : Set X} (hS : IsClosed S)
    (hns : ∀ p ∈ S, ∀ q ∈ S, p ⤳ q → q = p) : S.Finite := by
  obtain ⟨T, hTfin, hTcl, hTirr, hTeq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  have hT_sing : ∀ C ∈ T, ∃ z : X, C = {z} := fun C hCT => by
    have hCS : C ⊆ S := hTeq.symm ▸ Set.subset_sUnion_of_mem hCT
    have : PreirreducibleSpace C := ⟨fun U V hU hV ⟨u, _, huU⟩ ⟨v, _, hvV⟩ => by
      obtain ⟨U', hU', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hU
      obtain ⟨V', hV', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hV
      obtain ⟨z, hzC, hz⟩ := (hTirr C hCT).2 U' V' hU' hV' ⟨u, u.2, huU⟩ ⟨v, v.2, hvV⟩
      exact ⟨⟨z, hzC⟩, Set.mem_univ _, hz⟩⟩
    have : IrreducibleSpace C := ⟨(hTirr C hCT).1.to_subtype⟩
    have : QuasiSober C := (IsClosed.isClosedEmbedding_subtypeVal (hTcl C hCT)).quasiSober
    let η : X := (genericPoint C).val
    have hηC : η ∈ C := (genericPoint C).property
    refine ⟨η, Subset.antisymm (fun w hw => Set.mem_singleton_iff.mpr ?_) (Set.singleton_subset_iff.mpr hηC)⟩
    have h1 : (⟨w, hw⟩ : C) ∈ closure ({genericPoint C} : Set C) :=
      specializes_iff_mem_closure.mp (genericPoint_specializes _)
    have h2 := Topology.IsInducing.closure_eq_preimage_closure_image
      (f := (Subtype.val : C → X)) Topology.IsInducing.subtypeVal ({genericPoint C} : Set C)
    have h3 : w ∈ closure ({η} : Set X) := by
      have h := h2.symm ▸ h1; rwa [Set.image_singleton] at h
    exact hns η (hCS hηC) w (hCS hw) (specializes_iff_mem_closure.mpr h3)
  choose z hz using hT_sing
  have : Finite T := hTfin.to_subtype
  exact (Set.finite_range (fun t : T => z t.val t.property)).subset fun w hw => by
    obtain ⟨C, hCT, hwC⟩ := Set.mem_sUnion.mp (hTeq ▸ hw)
    exact ⟨⟨C, hCT⟩, (Set.mem_singleton_iff.mp (hz C hCT ▸ hwC)).symm⟩

/-- Any proper closed subset of a height-1 irreducible closed set in a sober Noetherian `T₀` space is finite. -/
theorem finite_of_ssubset_height_one {X : Type*} [TopologicalSpace X] [T0Space X]
    [QuasiSober X] [NoetherianSpace X] {C : IrreducibleCloseds X} (hC : Order.height C = 1)
    {B : Set X} (hB : IsClosed B) (hBC : B ⊆ (C : Set X)) (hne : B ≠ (C : Set X)) :
    B.Finite := by
  obtain ⟨y₀, hy₀C, hy₀not⟩ := Set.sdiff_nonempty.mpr fun hsub => hne (Subset.antisymm hBC hsub)
  refine finite_of_specialization_eq hB fun p hp q hq hpq => ?_
  by_contra hqp
  have hq_clp : q ∈ closure ({p} : Set X) := specializes_iff_mem_closure.mp hpq
  have hp_not_clq : p ∉ closure ({q} : Set X) := fun hmem =>
    hqp ((Specializes.antisymm hpq (specializes_iff_mem_closure.mpr hmem)).eq).symm
  let A : IrreducibleCloseds X := ⟨closure ({q} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩
  let D : IrreducibleCloseds X := ⟨closure ({p} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩
  have hAD : A < D := lt_of_le_of_ne
    (closure_minimal (Set.singleton_subset_iff.mpr hq_clp) isClosed_closure)
    (fun h => hp_not_clq (by change p ∈ (A : Set X); rw [congrArg SetLike.coe h]; exact subset_closure (Set.mem_singleton p)))
  have hDC : D < C := lt_of_le_of_ne
    ((closure_minimal (Set.singleton_subset_iff.mpr hp) hB).trans hBC)
    (fun h => hy₀not ((specializes_iff_mem_closure.mpr (by
      change y₀ ∈ (D : Set X); rw [congrArg SetLike.coe h]; exact hy₀C)).mem_closed hB hp))
  have h0 : (1 : ℕ∞) ≤ Order.height A + 1 := le_add_of_nonneg_left (zero_le : (0 : ℕ∞) ≤ Order.height A)
  have h12 : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add h0 le_rfl).trans ((add_le_add (Order.height_add_one_le hAD) le_rfl).trans
    (by have h2 := Order.height_add_one_le hDC; rwa [hC] at h2))
  exact (by decide : ¬ ((1 : ℕ∞) + 1 ≤ 1)) h12

/-- The intersection of two distinct height-1 irreducible closed sets in a sober Noetherian `T₀` space is finite. -/
theorem finite_inter_of_height_one {X : Type*} [TopologicalSpace X] [T0Space X]
    [QuasiSober X] [NoetherianSpace X] {C D : IrreducibleCloseds X}
    (hC : Order.height C = 1) (hD : Order.height D = 1) (hDC : D ≠ C) :
    ((C : Set X) ∩ (D : Set X)).Finite :=
  finite_of_ssubset_height_one hC (C.isClosed.inter D.isClosed) Set.inter_subset_left fun heq => by
    have hsub : (C : Set X) ⊆ (D : Set X) := fun z hz => (heq.symm ▸ hz : z ∈ (C : Set X) ∩ (D : Set X)).2
    rcases (show C ≤ D from hsub).eq_or_lt with hDC' | hlt
    · exact hDC hDC'.symm
    · have h1 := Order.height_add_one_le hlt; rw [hC, hD] at h1; exact (by decide : ¬ (1 + 1 ≤ (1 : ℕ∞))) h1

/-- Any height-1 irreducible closed curve visited infinitely often by an injective orbit is a `MinimalTarget`. -/
theorem minimalTarget_of_height_one {X : Type*} [TopologicalSpace X] [T0Space X]
    [QuasiSober X] [NoetherianSpace X] (f : X → X) (x : X) (hinj : Injective (fun n : ℕ => f^[n] x))
    (C : IrreducibleCloseds X) (hC : Order.height C = 1) (hoft : DML.Often f x (C : Set X)) :
    DML.MinimalTarget f x (C : Set X) := by
  refine ⟨C.isClosed, hoft, fun B hBcl hBC hBoft => ?_⟩; by_contra hne
  have hfin_n : Set.Finite {n : ℕ | f^[n] x ∈ B} :=
    ((finite_of_ssubset_height_one hC hBcl hBC (fun heq => hne (heq ▸ Subset.rfl))).preimage hinj.injOn).subset fun _ h => h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (by rw [← Nat.cofinite_eq_atTop]; exact hfin_n.eventually_cofinite_notMem)
  obtain ⟨n, hnN, hnB⟩ := frequently_atTop.mp hBoft N; exact hN n hnN hnB

/-- An injective orbit visits any finite target only finitely often, hence satisfies DML. -/
theorem visits_finite_target {Y : Set X} (hY : Y.Finite) (hinj : Injective (fun n : ℕ => f^[n] x)) :
    Set.Finite {n : ℕ | f^[n] x ∈ Y} ∧ DML.Visits f x Y := by
  have hfin : Set.Finite {n : ℕ | f^[n] x ∈ Y} := (hY.preimage hinj.injOn).subset fun _ hn => hn
  exact ⟨hfin, DML.PeriodicTail.of_eventually_not (by rw [← Nat.cofinite_eq_atTop]; exact hfin.eventually_cofinite_notMem)⟩

/-- Eventual monotonicity of a predicate on `ℕ` implies `PeriodicTail`. -/
theorem periodicTail_of_eventually_monotone {A : ℕ → Prop}
    (hmono : ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n ≤ m → A n → A m) : DML.PeriodicTail A := by
  by_cases hfreq : ∃ᶠ n in atTop, A n
  · obtain ⟨N, hN⟩ := hmono; obtain ⟨k₀, hk₀N, hk₀A⟩ := frequently_atTop.mp hfreq N
    exact ⟨1, Nat.zero_lt_one, eventually_atTop.mpr
      ⟨k₀, fun n hn => ⟨fun _ => hN n k₀ hk₀N (by omega) hk₀A, fun _ => hN (n + 1) k₀ hk₀N (by omega) hk₀A⟩⟩⟩
  · exact DML.PeriodicTail.of_eventually_not (not_frequently.mp hfreq)

/-- Any periodic subset (`f^[a] '' Y ⊆ Y` for some `a > 0`) satisfies DML for every orbit. -/
theorem visits_periodic_target {Y : Set X} {a : ℕ} (ha : 0 < a)
    (hper : ∀ y ∈ Y, f^[a] y ∈ Y) : DML.Visits f x Y := by
  refine DML.PeriodicTail.of_classes ha fun r => periodicTail_of_eventually_monotone ⟨0, fun m n _ hle h => ?_⟩
  have hstep : ∀ d : ℕ, f^[a * n + r.val] x ∈ Y → f^[a * (d + n) + r.val] x ∈ Y := fun d => by
    induction d with
    | zero => intro h0; simpa using h0
    | succ d ih =>
      intro h0; have heq : a * (d + 1 + n) + r.val = a + (a * (d + n) + r.val) := by ring
      rw [heq, Function.iterate_add_apply]; exact hper _ (ih h0)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [Nat.add_comm n d]; exact hstep d h

/-- Any strictly preperiodic height-1 irreducible closed curve `C` mapping under `f^[a]` into a distinct
`f^[a]`-periodic curve `D` is visited only finitely often by an injective orbit, hence satisfies DML. -/
theorem visits_strictly_preperiodic_curve {X : Type*} [TopologicalSpace X] [T0Space X]
    [QuasiSober X] [NoetherianSpace X] (f : X → X) (x : X) (hinj : Injective (fun n : ℕ => f^[n] x))
    (C D : IrreducibleCloseds X) (hC : Order.height C = 1) (hD : Order.height D = 1) (hDC : D ≠ C)
    {a : ℕ} (ha : 0 < a)
    (hCD : f^[a] '' (C : Set X) ⊆ (D : Set X)) (hDD : f^[a] '' (D : Set X) ⊆ (D : Set X)) :
    Set.Finite {n : ℕ | f^[n] x ∈ (C : Set X)} ∧ DML.Visits f x (C : Set X) := by
  have hfin_inter : ((C : Set X) ∩ (D : Set X)).Finite := finite_inter_of_height_one hC hD hDC
  have hD_iter : ∀ k : ℕ, ∀ y ∈ (C : Set X), f^[(k + 1) * a] y ∈ (D : Set X) := fun k => by
    induction k with
    | zero => intro y hy; simpa using hCD ⟨y, hy, rfl⟩
    | succ k ih =>
      intro y hy; rw [show (k + 1 + 1) * a = a + (k + 1) * a by ring, Function.iterate_add_apply]
      exact hDD ⟨f^[(k + 1) * a] y, ih y hy, rfl⟩
  have hclass_fin : ∀ r : Fin a, Set.Finite {m : ℕ | f^[a * m + r.val] x ∈ (C : Set X)} := fun r => by
    by_cases hne : ∃ m : ℕ, f^[a * m + r.val] x ∈ (C : Set X)
    · classical
      let m₀ := Nat.find hne; have hm₀ : f^[a * m₀ + r.val] x ∈ (C : Set X) := Nat.find_spec hne
      have htail_sub : {m : ℕ | m₀ < m ∧ f^[a * m + r.val] x ∈ (C : Set X)} ⊆
          (fun m => f^[a * m + r.val] x) ⁻¹' ((C : Set X) ∩ (D : Set X)) := fun m ⟨hm_gt, hmem⟩ => by
        refine ⟨hmem, ?_⟩; change f^[a * m + r.val] x ∈ (D : Set X)
        have heq : a * m + r.val = ((m - m₀ - 1) + 1) * a + (a * m₀ + r.val) := by
          conv_lhs => rw [show m = ((m - m₀ - 1) + 1) + m₀ by omega]
          ring
        rw [heq, Function.iterate_add_apply]; exact hD_iter (m - m₀ - 1) _ hm₀
      have hinj_m : Injective (fun m => f^[a * m + r.val] x) :=
        hinj.comp fun m₁ m₂ h => Nat.eq_of_mul_eq_mul_left ha (add_right_cancel h)
      exact ((Set.finite_le_nat m₀).union ((hfin_inter.preimage hinj_m.injOn).subset htail_sub)).subset fun m hm =>
        by by_cases hle : m ≤ m₀; exact Or.inl hle; exact Or.inr ⟨by omega, hm⟩
    · push Not at hne
      have : {m : ℕ | f^[a * m + r.val] x ∈ (C : Set X)} = ∅ := by
        ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hne m
      rw [this]; exact Set.finite_empty
  have hall_fin : Set.Finite {n : ℕ | f^[n] x ∈ (C : Set X)} :=
    (Set.finite_iUnion fun r : Fin a => (hclass_fin r).image (fun m => a * m + r.val)).subset fun n hn =>
      Set.mem_iUnion.mpr ⟨⟨n % a, Nat.mod_lt n ha⟩, n / a,
        by simp only [Set.mem_ofPred_eq]; rw [Nat.div_add_mod]; exact hn,
        by dsimp only; rw [Nat.add_comm, Nat.mod_add_div]⟩
  exact ⟨hall_fin, DML.PeriodicTail.of_eventually_not
    (by rw [← Nat.cofinite_eq_atTop]; exact hall_fin.eventually_cofinite_notMem)⟩

/-- DML for all time classes of a positive iterate `f^[a]` implies DML for `f`. -/
theorem visits_of_iterate {Y : Set X} {a : ℕ} (ha : 0 < a)
    (h : ∀ r : Fin a, DML.Visits (f^[a]) (f^[r.val] x) Y) : DML.Visits f x Y :=
  DML.Visits.of_classes ha h

/-- DML descends along any finite surjective semiconjugacy `f' ≫ τ = τ ≫ f`. -/
theorem schemeDML_of_finite_surjective_cover {X' X : Scheme.{0}}
    (τ : X' ⟶ X) [IsFinite τ] [AlgebraicGeometry.Surjective τ]
    (f' : X' ⟶ X') (f : X ⟶ X) (hcomm : f' ≫ τ = τ ≫ f)
    (hf' : DML.SchemeDML f') : DML.SchemeDML f := by
  intro x Y hY; obtain ⟨x', rfl⟩ := τ.surjective x
  have hsc : Semiconj (⇑τ) (⇑f') (⇑f) := fun y => by rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  have hpre : DML.PeriodicTail (fun n => (⇑f')^[n] x' ∈ (⇑τ ⁻¹' Y)) :=
    hf' x' (⇑τ ⁻¹' Y) (hY.preimage τ.continuous)
  have heq : (fun n => (⇑f')^[n] x' ∈ (⇑τ ⁻¹' Y)) = (fun n => (⇑f)^[n] (τ x') ∈ Y) := by
    funext n; exact propext (by change (⇑τ) ((⇑f')^[n] x') ∈ Y ↔ _; rw [hsc.iterate_right])
  rwa [heq] at hpre

/-- Open-immersion restriction equivalence for visits when the entire forward orbit stays in `U`. -/
theorem visits_of_open_immersion_restriction {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (fU : U ⟶ U) (f : X ⟶ X) (hcomm : fU ≫ j = j ≫ f)
    (x : X) (u₀ : U) (hu₀ : j u₀ = x) (Y : Set X) :
    DML.Visits (⇑f) x Y ↔ DML.Visits (⇑fU) u₀ (j ⁻¹' Y) := by
  have hsc : Semiconj (⇑j) (⇑fU) (⇑f) := fun y => by rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  have hpt : ∀ n : ℕ, j ((⇑fU)^[n] u₀) = (⇑f)^[n] x := fun n => by rw [hsc.iterate_right n u₀, hu₀]
  change DML.PeriodicTail (fun n => (⇑f)^[n] x ∈ Y) ↔ DML.PeriodicTail (fun n => (⇑fU)^[n] u₀ ∈ (j ⁻¹' Y))
  simp only [Set.mem_preimage, hpt]

end ElementaryReductions

/-! ## Part 2: Section 3.3 — `lem:graph` and `lem:visits` -/

section BackwardVisitsAndGraph

/-- Backward ancestors of a set `S` inside `R` under a relation `pred : α → α → Prop`. -/
def relAncestors {α : Type*} (pred : α → α → Prop) (R S : Set α) : Set α :=
  {u ∈ R | ∃ v ∈ S, Relation.ReflTransGen (fun x y => x ∈ R ∧ y ∈ R ∧ pred y x) v u}

private inductive RelValid {α : Type*} (pred : α → α → Prop) (R S : Set α) : List α → Prop
  | sing {v} : v ∈ S → RelValid pred R S [v]
  | snoc {l : List α} {u v : α} :
      RelValid pred R S l → l.getLast? = some v → u ∈ R → v ∈ R → pred u v → u ∉ l →
      RelValid pred R S (l ++ [u])

/-- Abstract König-style finite-ancestor lemma for a finitely branching relation (`lem:graph`). -/
theorem finite_relAncestors_of_no_infinite_path {α : Type*}
    (pred : α → α → Prop) (R S : Set α) (hSR : S ⊆ R) (hS : S.Finite)
    (hfin_pred : ∀ v : α, {u ∈ R | pred u v}.Finite)
    (hno_path : ∀ a : ℕ → α, (∀ i, a i ∈ R) → (∀ i, pred (a (i + 1)) (a i)) → ¬ Injective a) :
    (relAncestors pred R S).Finite := by
  classical
  have hvalid_take : ∀ {l : List α}, RelValid pred R S l → ∀ k, 1 ≤ k → k ≤ l.length → RelValid pred R S (l.take k) := by
    intro l hl k hk1 hk2; induction hl with
    | @sing v hv => have hk_eq : k = 1 := by simp at hk2; omega
                    subst hk_eq; simpa using RelValid.sing hv
    | @snoc l u v hl hlast hu hv hpred hnot ih =>
      by_cases hle : k ≤ l.length
      · rw [List.take_append_of_le_length hle]; exact ih hle
      · rw [show k = (l ++ [u]).length by simp at hk2 ⊢; omega, List.take_length]
        exact RelValid.snoc hl hlast hu hv hpred hnot
  have hvalid_nodup : ∀ {l : List α}, RelValid pred R S l → l.Nodup := by
    intro l hl; induction hl with
    | sing _ => exact List.nodup_singleton _
    | @snoc l u _ hl _ _ _ _ hnot ih =>
      rw [List.nodup_append]; exact ⟨ih, List.nodup_singleton u, fun a ha b hb hab => by
        have hbu : b = u := List.mem_singleton.mp hb; subst hbu; subst hab; exact hnot ha⟩
  have hvalid_ne : ∀ {l : List α}, RelValid pred R S l → l ≠ [] := by intro l hl; cases hl <;> simp
  have hvalid_last_mem : ∀ {l : List α}, RelValid pred R S l →
      ∃ hne : l ≠ [], l.getLast hne ∈ R ∧
        ∃ v ∈ S, Relation.ReflTransGen (fun x y => x ∈ R ∧ y ∈ R ∧ pred y x) v (l.getLast hne) := by
    intro l hl; induction hl with
    | @sing v hv => exact ⟨List.cons_ne_nil _ _, hSR hv, v, hv, Relation.ReflTransGen.refl⟩
    | @snoc l u v hl hlast hu hv hpred _ ih =>
      obtain ⟨hne, hvR, v₀, hv₀, hrt⟩ := ih
      have hlast_eq : l.getLast hne = v := by rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
      refine ⟨by simp, ?_, v₀, hv₀, ?_⟩
      · rwa [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hrt.tail ⟨hvR, hu, hlast_eq.symm ▸ hpred⟩
  have hsnoc_inv : ∀ {M : List α} {u v : α}, RelValid pred R S M →
      ∀ l : List α, M = l ++ [u] → l.getLast? = some v → u ∈ R ∧ pred u v := by
    intro M u v hM; induction hM with
    | sing _ => intro l hl; cases l with
                | nil => simp at hl; intro hlast; simp at hlast
                | cons _ _ => have := congrArg List.length hl; simp at this
    | @snoc l₀ u₀ v₀ hl₀ hlast₀ hu₀ hv₀ hpred₀ _ ih =>
      intro l hl hlast
      have hl_eq : l = l₀ := (List.append_inj hl (by have := congrArg List.length hl; simp at this; omega)).1.symm
      subst hl_eq
      have hu_eq : u₀ = u := (List.cons.inj (List.append_inj hl (by simp : l.length = l.length)).2).1
      subst hu_eq; exact ⟨hu₀, Option.some.inj (hlast₀.symm.trans hlast) ▸ hpred₀⟩
  let A (n : ℕ) : Type _ := {l : List α // RelValid pred R S l ∧ l.length = n + 1}
  let pProj {i j : ℕ} (h : i ≤ j) (p : A j) : A i :=
    ⟨p.val.take (i + 1), hvalid_take p.property.1 (i + 1) (by omega) (by have := p.property.2; omega),
      by have := p.property.2; rw [List.length_take]; omega⟩
  have hfin_step : ∀ (n : ℕ) (q : A n), {p : A (n + 1) | pProj (Nat.le_add_right n 1) p = q}.Finite := by
    intro n q
    have hq_ne : q.val ≠ [] := by intro h; have := q.property.2; simp [h] at this
    let lastQ := q.val.getLast hq_ne
    refine Set.Finite.of_finite_image
      (f := fun p : A (n + 1) => p.val.getLast (by intro h; have := p.property.2; simp [h] at this)) ?_ ?_
    · refine (hfin_pred lastQ).subset ?_; rintro u ⟨⟨val, hv, hlen⟩, hpq, hu⟩
      have htake : val.take (n + 1) = q.val := congrArg Subtype.val hpq
      have hne_val : val ≠ [] := by intro h; simp [h] at hlen
      have hval_eq : val = q.val ++ [u] := by
        have hlen_t : (val.take (n + 1)).length = n + 1 := by rw [List.length_take]; omega
        have hlast_u : val[n + 1]'(by omega) = u := by
          simpa [List.getLast_eq_getElem hne_val, show val.length - 1 = n + 1 by omega] using hu
        rw [← hlast_u, ← htake]
        exact (List.ext_getElem (by rw [List.length_append, hlen_t, List.length_singleton]; omega) fun i hi₁ hi₂ => by
          by_cases hi : i < n + 1 <;> simp [List.getElem_take]).symm
      rw [hval_eq] at hv
      obtain ⟨huR, hpred⟩ := hsnoc_inv hv q.val rfl (List.getLast?_eq_some_getLast hq_ne)
      change u ∈ {w ∈ R | pred w lastQ}; rw [Set.mem_ofPred_eq]; exact ⟨huR, hpred⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.val.take (n + 1) = p₂.val.take (n + 1) := congrArg Subtype.val (hp₁.trans hp₂.symm)
      have hlen1 := p₁.property.2; have hlen2 := p₂.property.2
      have hlast : p₁.val[n + 1]'(by omega) = p₂.val[n + 1]'(by omega) := by
        have hl1 : p₁.val.getLast (by intro h; simp [h] at hlen1) = p₁.val[n + 1]'(by omega) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hl2 : p₂.val.getLast (by intro h; simp [h] at hlen2) = p₂.val[n + 1]'(by omega) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        exact hl1.symm.trans (heq.trans hl2)
      apply Subtype.ext; refine List.ext_getElem (by rw [hlen1, hlen2]) fun i hi₁ hi₂ => ?_
      by_cases hi : i < n + 1
      · have h1' := congrArg (fun l => l[i]?) h1; simp only [List.getElem?_take_of_lt hi] at h1'
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1'; exact Option.some.inj h1'
      · have hi' : i = n + 1 := by omega
        subst hi'; exact hlast
  have hfinA : ∀ n : ℕ, Finite (A n) := by
    intro n; induction n with
    | zero =>
      exact ((hS.image (fun v => [v])).subset fun l hmem => by
        obtain ⟨hv, hlen⟩ := hmem; cases hv with
        | @sing v hvS => exact ⟨v, hvS, rfl⟩
        | @snoc l₀ _ _ hl₀ _ _ _ _ _ => simp at hlen; subst hlen; exact (hvalid_ne hl₀ rfl).elim).to_subtype
    | succ n ih =>
      have : Finite (A n) := ih
      have hsub : {l : List α | RelValid pred R S l ∧ l.length = n + 2} ⊆
          ⋃ q : A n, {l : List α | RelValid pred R S l ∧ l.length = n + 2 ∧ l.take (n + 1) = q.val} := fun l ⟨hl, hlen⟩ =>
        Set.mem_iUnion.mpr ⟨⟨l.take (n + 1), hvalid_take hl (n + 1) (by omega) (by omega),
          by rw [List.length_take]; omega⟩, hl, hlen, rfl⟩
      exact ((Set.finite_iUnion fun q : A n =>
        ((hfin_step n q).image (Subtype.val : A (n + 1) → List α)).subset fun l hmem => by
          obtain ⟨hl, hlen, htake⟩ := hmem; exact ⟨⟨l, hl, hlen⟩, Subtype.ext htake, rfl⟩).subset hsub).to_subtype
  by_contra hinf
  have hnon : ∀ n : ℕ, Nonempty (A n) := fun n => by
    by_contra hne
    have hsub : relAncestors pred R S ⊆ ⋃ k : Fin (n + 1),
        (fun p : A k.val => p.val.getLast (by intro h; have := p.property.2; simp [h] at this)) '' univ := by
      intro u ⟨_, v, hvS, hrt⟩
      have hreach : ∀ w, Relation.ReflTransGen (fun x y => x ∈ R ∧ y ∈ R ∧ pred y x) v w →
          ∃ l : List α, RelValid pred R S l ∧ l.getLast? = some w := by
        intro w hrtw; induction hrtw with
        | refl => exact ⟨[v], RelValid.sing hvS, rfl⟩
        | @tail a b _ hab ih =>
          obtain ⟨l, hl, hhl⟩ := ih; by_cases hmem : b ∈ l
          · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem; revert hl hhl; cases l₂ using List.reverseRecOn with
            | nil => intro hl hhl; have hba : b = a := Option.some.inj (by simpa using hhl)
                     subst hba; exact ⟨l₁ ++ [b], hl, by simp⟩
            | append_singleton l₂' d =>
              intro hl _
              have hpref : l₁ ++ [b] = (l₁ ++ b :: (l₂' ++ [d])).take (l₁.length + 1) := by rw [List.take_append]; simp
              exact ⟨l₁ ++ [b], hpref ▸ hvalid_take hl (l₁.length + 1) (by omega) (by simp), by simp⟩
          · revert hl hhl hmem; cases l using List.reverseRecOn with
            | nil => intro hl; exact (hvalid_ne hl rfl).elim
            | append_singleton l' a' =>
              intro hl hhl hmem; have ha' : a' = a := Option.some.inj (by simpa using hhl); subst ha'
              exact ⟨l' ++ [a'] ++ [b], RelValid.snoc hl (by simp) hab.2.1 hab.1 hab.2.2 hmem, by simp⟩
      obtain ⟨l, hl, hlast⟩ := hreach u hrt
      have hlen_pos : 0 < l.length := by
        by_contra h0; push Not at h0; exact hvalid_ne hl (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0))
      have hlen_le : l.length ≤ n + 1 := by
        by_contra hgt; push Not at hgt
        exact hne ⟨⟨l.take (n + 1), hvalid_take hl (n + 1) (by omega) (by omega), by rw [List.length_take]; omega⟩⟩
      rw [Set.mem_iUnion]
      refine ⟨(⟨l.length - 1, by omega⟩ : Fin (n + 1)), ⟨⟨l, hl, by dsimp; omega⟩, trivial, ?_⟩⟩
      rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hlen_pos)] at hlast; exact Option.some.inj hlast
    exact hinf ((Set.finite_iUnion fun k : Fin (n + 1) =>
      Set.finite_univ.image (fun p : A k.val =>
        p.val.getLast (by intro h; have := p.property.2; simp [h] at this))).subset hsub)
  obtain ⟨seq, hseq⟩ := @exists_seq_forall_proj_of_forall_finite A (hfinA 0) hnon pProj
    (fun i x => Subtype.ext (by have h := x.property.2; simp [pProj, h]))
    (fun i j k h₁ h₂ x => Subtype.ext (by
      change (x.val.take (j + 1)).take (i + 1) = x.val.take (i + 1); rw [List.take_take, Nat.min_eq_left (by omega)]))
    (fun _ _ => Set.toFinite _)
  let a : ℕ → α := fun k => (seq (k + 1)).val.getLast (by intro h; have := (seq (k + 1)).property.2; simp [h] at this)
  have hsnoc : ∀ k, (seq (k + 1)).val = (seq k).val ++ [a k] := fun k => by
    have htake : (seq (k + 1)).val.take (k + 1) = (seq k).val := congrArg Subtype.val (hseq (Nat.le_succ k))
    have hlen := (seq (k + 1)).property.2
    have h2 : (seq (k + 1)).val[k + 1]'(by omega) = a k := by dsimp [a]; rw [List.getLast_eq_getElem]; congr 1; omega
    rw [← htake, ← h2]
    exact (List.ext_getElem (by simp [List.length_take]; omega) fun i hi₁ hi₂ => by
      by_cases hi : i < k + 1 <;> simp [List.getElem_take]).symm
  refine hno_path a
    (fun k => (hsnoc_inv (seq (k + 1)).property.1 (seq k).val (hsnoc k)
      (List.getLast?_eq_some_getLast (by intro h; have := (seq k).property.2; simp [h] at this))).1)
    (fun k => (hsnoc_inv (seq (k + 2)).property.1 (seq (k + 1)).val (hsnoc (k + 1))
      (List.getLast?_eq_some_getLast (by intro h; have := (seq (k + 1)).property.2; simp [h] at this))).2)
    (fun i j hij => by
      by_contra hne
      have hidx_contra : ∀ {p q : ℕ}, p < q → a p = a q → False := fun {p q} hpq heq => by
        let m := q + 1
        have htake_p : (seq m).val.take (p + 2) = (seq (p + 1)).val := congrArg Subtype.val (hseq (show p + 1 ≤ m by omega))
        have hlen_m := (seq m).property.2; have hlen_p := (seq (p + 1)).property.2
        have hget_p : (seq m).val[p + 1]'(by omega) = a p := by
          have h1 : (seq (p + 1)).val[p + 1]'(by omega) = a p := by dsimp [a]; rw [List.getLast_eq_getElem]; congr 1; omega
          rw [← h1]; simp [← htake_p, List.getElem_take]
        have hget_q : (seq m).val[q + 1]'(by omega) = a q := by
          have h1 : (seq m).val.length - 1 = q + 1 := by dsimp [m] at hlen_m ⊢; omega
          dsimp [a]; rw [List.getLast_eq_getElem]; congr 1; exact h1.symm
        exact Nat.ne_of_lt hpq (Nat.succ.inj
          ((List.Nodup.getElem_inj_iff (hvalid_nodup (seq m).property.1)).mp (hget_p.trans (heq.trans hget_q.symm))))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hidx_contra hlt hij
      · exact hidx_contra hgt hij.symm)

/-- Wrapper around `DML.Graph.finite_ancestors` and `DML.Graph.graph_criterion` (`lem:graph`). -/
theorem lem_graph_ancestors_finite {X : Type*} (f : X → X) (S B : Set X)
    (hS : MapsTo f S S) (hb : B.Finite) (hf : ∀ U : Set X, U.Finite → (f ⁻¹' U).Finite)
    (stop : ∀ a : ℕ → X, (∀ i, a i ∈ S) → (∀ i, f (a (i + 1)) = a i) → ¬ Function.Injective a) :
    (DML.Graph.ancestors f S B).Finite :=
  DML.Graph.finite_ancestors f S B hS hb hf stop

theorem lem_graph_uniform {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (R : Set X) (hr : MapsTo (⇑f) R R) (hdim : topologicalKrullDim X ≤ 2)
    (points : ∀ x ∈ R, (DML.Graph.ancestors (⇑f) R {x}).Finite)
    (curves : ∀ a : ℕ → X, (∀ i, a i ∈ DML.Graph.vertices R) →
      (∀ i, (⇑f) (a (i + 1)) = a i) → ¬ Function.Injective a)
    (Y : Set X) (hy : IsClosed Y) : DML.Graph.Uniform (⇑f) R Y :=
  DML.Graph.graph_criterion f R hr hdim points curves Y hy

/-- A continuous self-map with dense range and dense orbit on an irreducible space has totally dense orbit. -/
theorem totallyDense_of_hull_eq_univ {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    (f : X → X) (hf : Continuous f) (hd : DenseRange f) (x : X) (hfull : DML.hull f x = univ) :
    DML.TotallyDense f x := by
  have hdr_iter : ∀ n : ℕ, DenseRange (f^[n]) := fun n => by
    induction n with | zero => exact denseRange_id | succ n ih => rw [Function.iterate_succ]; exact ih.comp hd (hf.iterate n)
  have hmul_iter : ∀ (a q : ℕ) (y : X), f^[a * q] y = (f^[a])^[q] y := fun a q => by
    induction q with
    | zero => intro y; simp
    | succ q ih =>
      intro y; rw [Function.iterate_succ_apply', ← ih, Nat.mul_succ, Function.iterate_add_apply,
        ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
  have ht : ∀ b : ℕ, DML.hull f (f^[b] x) = DML.hull f x := fun b => by
    apply Subset.antisymm (DML.sub_hull f x 1 b); rw [hfull]
    have hcl : closure (f^[b] '' range (fun n => f^[n] x)) ⊆ DML.hull f (f^[b] x) := by
      apply closure_minimal _ isClosed_closure; rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      rw [show f^[b] (f^[n] x) = f^[n] (f^[b] x) by rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]]
      exact DML.in_hull f (f^[b] x) n
    have hcl_pre : closure (range (fun n => f^[n] x)) ⊆ (f^[b]) ⁻¹' closure (f^[b] '' range (fun n => f^[n] x)) :=
      closure_minimal (fun y hy => subset_closure ⟨y, hy, rfl⟩) (isClosed_closure.preimage (hf.iterate b))
    have hsub : range (f^[b]) ⊆ closure (f^[b] '' range (fun n => f^[n] x)) := fun z hz => by
      rcases hz with ⟨w, hw⟩; exact hw ▸ hcl_pre (show w ∈ DML.hull f x by rw [hfull]; trivial)
    exact (hdr_iter b).closure_eq.symm ▸ (closure_minimal hsub isClosed_closure).trans hcl
  intro k m hk; apply Subset.antisymm (DML.sub_hull f x k m)
  have hcover : (univ : Set X) ⊆ ⋃ r : Fin k, DML.hull (f^[k]) (f^[m + r.val] x) := by
    rw [← hfull, ← ht m]; apply DML.hull_subset (isClosed_iUnion_of_finite fun _ => isClosed_closure); intro j
    refine Set.mem_iUnion.mpr ⟨⟨j % k, Nat.mod_lt j hk⟩, ?_⟩
    have hj : j + m = k * (j / k) + (m + j % k) := by have := Nat.mod_add_div j k; omega
    rw [← Function.iterate_add_apply, hj, Function.iterate_add_apply f (k * (j / k)) (m + j % k) x, hmul_iter]
    exact DML.in_hull (f^[k]) (f^[m + j % k] x) (j / k)
  have hex : ∃ r : Fin k, DML.hull (f^[k]) (f^[m + r.val] x) = univ := by
    by_contra hnot; push Not at hnot
    have hall : ∀ s : Finset (Fin k), (⋂ r ∈ s, (DML.hull (f^[k]) (f^[m + r.val] x))ᶜ).Nonempty := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨x, by simp⟩
      | @insert a s ha ih =>
        have h1 : (univ ∩ (DML.hull (f^[k]) (f^[m + a.val] x))ᶜ).Nonempty := by
          rw [Set.univ_inter]; exact Set.nonempty_compl.mpr (hnot a)
        have hsub : (⋂ r ∈ s, (DML.hull (f^[k]) (f^[m + r.val] x))ᶜ) =
            (⋃ r ∈ (s : Set (Fin k)), DML.hull (f^[k]) (f^[m + r.val] x))ᶜ := by ext z; simp
        have hUcl : IsClosed (⋃ r ∈ (s : Set (Fin k)), DML.hull (f^[k]) (f^[m + r.val] x)) :=
          s.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
        obtain ⟨z, _, hz1, hz2⟩ := (IrreducibleSpace.isIrreducible_univ X).isPreirreducible _ _
          isClosed_closure.isOpen_compl hUcl.isOpen_compl h1 (by rw [Set.univ_inter, ← hsub]; exact ih)
        refine ⟨z, Set.mem_iInter₂.mpr fun r hr => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hrs
        · exact hz1
        · by_contra hmem; exact hz2 (Set.mem_iUnion₂.mpr ⟨r, hrs, not_not.mp hmem⟩)
    have hempty : (⋂ r ∈ (Finset.univ : Finset (Fin k)), (DML.hull (f^[k]) (f^[m + r.val] x))ᶜ) = ∅ := by
      ext z; simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_compl_iff,
        Set.mem_empty_iff_false, iff_false, not_forall, not_not]; exact Set.mem_iUnion.mp (hcover (Set.mem_univ z))
    exact (hall Finset.univ).ne_empty hempty
  obtain ⟨r, hr⟩ := hex; let d := k - r.val
  have hsub : MapsTo (f^[d]) (DML.hull (f^[k]) (f^[m + r.val] x)) (DML.hull (f^[k]) (f^[m] x)) := by
    apply MapsTo.closure _ (hf.iterate d); rintro _ ⟨n, rfl⟩; refine ⟨n + 1, ?_⟩
    dsimp only; rw [DML.ap_apply, DML.ap_apply, ← Function.iterate_add_apply]; congr 1; dsimp [d]; have := r.isLt; ring_nf; omega
  rw [hfull]; exact (hdr_iter d).closure_range.ge.trans
    (closure_minimal (fun z hz => by rcases hz with ⟨y, rfl⟩; exact hsub (by rw [hr]; exact Set.mem_univ y)) isClosed_closure)

/-- **Lemma 3.2 (`lem:visits`, endomorphism form)**. -/
theorem lem_visits_of_often {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) [IsDominant f] (x : X)
    (hfull : DML.hull (⇑f) x = univ) (hinj : Function.Injective (fun n : ℕ => (⇑f)^[n] x))
    (C₀ : IrreducibleCloseds X) (hC₀ : Order.height C₀ = 1) (hC₀_proper : (C₀ : Set X) ≠ univ)
    (hoften : DML.Often (⇑f) x (C₀ : Set X)) :
    ∃ (C : ℕ → IrreducibleCloseds X) (τ : ℕ → ℕ),
      C 0 = C₀ ∧ Function.Injective C ∧ (∀ i, Order.height (C i) = 1) ∧
      (∀ i, closure ((⇑f) '' (C (i + 1) : Set X)) = (C i : Set X)) ∧
      StrictMono τ ∧ (∀ j, j ≤ τ j) ∧ ∀ i j, i ≤ j → (⇑f)^[τ j - i] x ∈ (C i : Set X) := by
  have htot : DML.TotallyDense (⇑f) x := totallyDense_of_hull_eq_univ (⇑f) f.continuous f.denseRange x hfull
  let A₀ : DML.Layer (⇑f) x := ⟨C₀, minimalTarget_of_height_one (⇑f) x hinj C₀ hC₀ hoften,
    by rw [hfull]; exact ssubset_iff_subset_ne.mpr ⟨subset_univ _, hC₀_proper⟩⟩
  obtain ⟨D, hD0⟩ := A₀.chain f.continuous htot; obtain ⟨τ, hτ_mono, hτ_all⟩ := D.diagonal
  refine ⟨fun i => (D.layer i).closed, τ, congrArg (fun L : DML.Layer (⇑f) x => L.closed) hD0, ?_, ?_, ?_,
    hτ_mono, fun j => (hτ_all j).1, fun i j hij => (hτ_all j).2 i hij⟩
  · intro i j heq; have h1 : (D.layer i).carrier = (D.layer j).carrier := congrArg SetLike.coe heq
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := D.maps i (j - i); rw [Nat.add_sub_of_le hlt.le] at hm
      exact (D.layer j).not_periodic htot (show 0 < j - i by omega) (h1 ▸ hm)
    · have hm := D.maps j (i - j); rw [Nat.add_sub_of_le hgt.le] at hm
      exact (D.layer i).not_periodic htot (show 0 < i - j by omega) (h1.symm ▸ hm)
  · intro i; exact (D.layer i).height_one hdim f.continuous htot hinj
  · intro i; exact D.link i

/-- **Lemma 3.2 (`lem:visits`, candidate form)**. -/
theorem lem_visits_candidate (t : ArithmeticCandidate) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ (∀ j, j ≤ τ j) ∧
      ∀ i j, i ≤ j → (⇑t.r.c.f)^[τ j - i] t.r.c.x ∈ (t.r.c.chain.layer i).carrier := by
  obtain ⟨τ, hmono, hall⟩ := t.r.c.chain.diagonal
  exact ⟨τ, hmono, fun j => (hall j).1, fun i j hij => (hall j).2 i hij⟩

end BackwardVisitsAndGraph

/-! ## Part 3: Section 11.1 — Reduction to a Dense Orbit and Upper Banach Density -/

section DenseOrbitAndBanachDensity

/-- **Positive upper Banach density difference lemma** (`main.tex` lines 2259–2267). -/
theorem exists_pos_diff_of_not_sparse {A : ℕ → Prop} (hA : ¬ DML.Sparse A) :
    ∃ d : ℕ, 0 < d ∧ ¬ DML.Sparse (fun n => A n ∧ A (n + d)) := by
  classical
  unfold DML.Sparse at hA; push Not at hA; obtain ⟨k₀, h₀_raw⟩ := hA
  let k : ℕ := max k₀ 2; have hk_ge2 : 2 ≤ k := le_max_right k₀ 2
  let b : ℕ := 4 * k; have hb_pos : 0 < b := by omega
  let D : Finset ℕ := Finset.Ico 1 b
  by_contra hnone; push Not at hnone
  have hsp_all : ∀ d ∈ D, DML.Sparse (fun m => A m ∧ A (m + d)) := fun d hd => hnone d (Finset.mem_Ico.mp hd).1
  have hsp_union : DML.Sparse (fun m => ∃ d ∈ D, A m ∧ A (m + d)) := by
    have : ∀ s : Finset ℕ, (∀ d ∈ s, DML.Sparse (fun m => A m ∧ A (m + d))) →
        DML.Sparse (fun m => ∃ d ∈ s, A m ∧ A (m + d)) := by
      intro s hs; induction s using Finset.induction_on with
      | empty => intro k'; exact ⟨0, fun n _ a => by simp [DML.count]⟩
      | @insert d s _ ih =>
        rw [Finset.forall_mem_insert] at hs; intro k'; obtain ⟨N, hN⟩ := (hs.1.union (ih hs.2)) k'
        refine ⟨N, fun n hn a => (Nat.mul_le_mul_left k' ?_).trans (hN n hn a)⟩
        unfold DML.count; refine Finset.card_le_card fun m hm => ?_
        have hm' : a ≤ m ∧ m < a + n ∧ ∃ d' ∈ insert d s, A m ∧ A (m + d') := by
          simpa only [Finset.mem_filter, Finset.mem_Ico, and_assoc] using hm
        have hmR : a ≤ m ∧ m < a + n ∧ ((A m ∧ A (m + d)) ∨ ∃ d' ∈ s, A m ∧ A (m + d')) := by
          refine ⟨hm'.1, hm'.2.1, ?_⟩; rcases hm'.2.2 with ⟨d', hd', hAm, hAmd⟩
          rcases Finset.mem_insert.mp hd' with rfl | hds
          · exact Or.inl ⟨hAm, hAmd⟩
          · exact Or.inr ⟨d', hds, hAm, hAmd⟩
        simpa only [Finset.mem_filter, Finset.mem_Ico, and_assoc] using hmR
    exact this D hsp_all
  let K₁ : ℕ := 8 * k * b; obtain ⟨N₁, hN₁⟩ := hsp_union K₁
  let u : ℕ := k * k * k
  let t : ℕ := max (8 * u) (N₁ + 2 * K₁ + 1)
  obtain ⟨n, htn, a, hcnt⟩ := h₀_raw (max (2 * k) (t * b))
  have htb : t * b ≤ n := (le_max_right _ _).trans htn
  have hn8 : 8 * u ≤ n := (le_max_left _ _).trans ((Nat.le_mul_of_pos_right t hb_pos).trans htb)
  have hnN₁ : N₁ ≤ n := ((by omega : N₁ ≤ t)).trans ((Nat.le_mul_of_pos_right t hb_pos).trans htb)
  let S : Finset ℕ := (Finset.Ico a (a + n)).filter A
  have hS_gt : n < 2 * k * S.card := by
    change n < 2 * k * DML.count A a n
    have h1 : k * DML.count A a n ≤ (2 * k) * DML.count A a n := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * (k₀ * DML.count A a n) ≤ (2 * k) * DML.count A a n := by
      have := Nat.mul_le_mul_right (DML.count A a n) (show 2 * k₀ ≤ 2 * k by omega); linarith
    omega
  let q := n / b; let blk (r : ℕ) : Finset ℕ := (Finset.Ico a (a + n)).filter (fun m => (m - a) / b = r)
  have hblk_disj : ∀ {r₁ r₂}, r₁ ≠ r₂ → Disjoint (blk r₁) (blk r₂) := fun hne => by
    rw [Finset.disjoint_left]; intro m hm₁ hm₂; simp only [blk, Finset.mem_filter] at hm₁ hm₂; exact hne (hm₁.2.symm.trans hm₂.2)
  let Q := Finset.range q; let Ar (r : ℕ) : Finset ℕ := (blk r).filter A; let U : Finset ℕ := Q.biUnion Ar
  have hU_sub : U ⊆ S := fun m hm => by
    obtain ⟨r, _, hmr⟩ := Finset.mem_biUnion.mp hm
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hmr).1).1, (Finset.mem_filter.mp hmr).2⟩
  have hrem_card : (S \ U).card ≤ b := by
    have hsub : S \ U ⊆ Finset.Ico (a + q * b) (a + n) := by
      intro m hm; simp only [Finset.mem_sdiff, S, U, Ar, blk, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_biUnion, Q, Finset.mem_range, not_exists, not_and] at hm ⊢
      refine ⟨?_, hm.1.1.2⟩; by_contra hge; push Not at hge
      exact hm.2 ((m - a) / b) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)) ⟨hm.1.1, rfl⟩ hm.1.2
    have hle := Finset.card_le_card hsub; rw [Nat.card_Ico] at hle
    have hdiv : q * b + n % b = n := by dsimp [q]; rw [Nat.mul_comm, Nat.add_comm]; exact Nat.mod_add_div n b
    have hqb_le : q * b ≤ n := Nat.div_mul_le_self n b
    have hsub_eq : a + n - (a + q * b) = n % b := by have h1 := Nat.add_sub_add_left a n (q * b); omega
    rw [hsub_eq] at hle; exact hle.trans (Nat.le_of_lt (Nat.mod_lt n hb_pos))
  have hAr_sub : ∀ r, Ar r ⊆ Finset.Ico (a + r * b) (a + r * b + b) := fun r m hm => by
    simp only [Ar, blk, Finset.mem_filter, Finset.mem_Ico] at hm ⊢
    have hmul : b * r ≤ m - a := by rw [← hm.1.2]; exact Nat.mul_div_le (m - a) b
    have hmod : m - a < b * (r + 1) := by
      by_contra hge; push Not at hge
      have : r + 1 ≤ (m - a) / b := (Nat.le_div_iff_mul_le hb_pos).mpr (by rw [Nat.mul_comm]; exact hge); omega
    rw [show a + r * b + b = a + b * (r + 1) by ring, show a + r * b = a + b * r by ring]; omega
  let nxt (r m : ℕ) : ℕ := if h : ((Ar r).filter (fun w => m < w)).Nonempty then
    Finset.min' ((Ar r).filter (fun w => m < w)) h else m
  have hnxt_mem : ∀ r m, m ∈ Ar r → ((Ar r).filter (fun w => m < w)).Nonempty →
      nxt r m ∈ Ar r ∧ m < nxt r m ∧ A (nxt r m) := fun r m _ hne => by
    simp only [nxt, hne, ↓reduceDIte]
    have hm := Finset.mem_filter.mp (Finset.min'_mem ((Ar r).filter (fun w => m < w)) hne)
    exact ⟨hm.1, hm.2, (Finset.mem_filter.mp hm.1).2⟩
  let GoodM (r : ℕ) : Finset ℕ := (Ar r).filter (fun m => ((Ar r).filter (fun w => m < w)).Nonempty)
  have hGoodM_card : ∀ r, (Ar r).card ≤ (GoodM r).card + 1 := fun r => by
    by_cases hne : (Ar r).Nonempty
    · let mx := Finset.max' (Ar r) hne
      have hsub : (Ar r).erase mx ⊆ GoodM r := fun m hm =>
        Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hm, ⟨mx, Finset.mem_filter.mpr ⟨Finset.max'_mem (Ar r) hne,
          lt_of_le_of_ne (Finset.le_max' (Ar r) m (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)⟩⟩⟩
      have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem (Finset.max'_mem (Ar r) hne)] at h1
      have hpos : 0 < (Ar r).card := Finset.card_pos.mpr hne; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hdiff_range : ∀ r, ∀ m ∈ GoodM r, 1 ≤ nxt r m - m ∧ nxt r m - m < b := fun r m hm => by
    have hm' := Finset.mem_filter.mp hm; obtain ⟨hn1, hlt, _⟩ := hnxt_mem r m hm'.1 hm'.2
    have h1 := Finset.mem_Ico.mp (hAr_sub r hm'.1); have h2 := Finset.mem_Ico.mp (hAr_sub r hn1); omega
  let I := Q.sigma GoodM
  have hI_ge : S.card - b - q ≤ I.card := by
    have h1 : I.card = ∑ r ∈ Q, (GoodM r).card := Finset.card_sigma Q GoodM
    have h2 : ∑ r ∈ Q, (Ar r).card ≤ ∑ r ∈ Q, ((GoodM r).card + 1) := Finset.sum_le_sum fun r _ => hGoodM_card r
    have hAr_sum : ∑ r ∈ Q, (Ar r).card = (U.filter A).card := by
      have hdisj : (Q : Set ℕ).PairwiseDisjoint Ar := fun r₁ _ r₂ _ hne =>
        (hblk_disj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hU_filt : U.filter A = U := by
        ext m; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact fun hm => by obtain ⟨_, _, hmr⟩ := Finset.mem_biUnion.mp hm; exact (Finset.mem_filter.mp hmr).2
      rw [← Finset.card_biUnion hdisj]; change U.card = (U.filter A).card; rw [hU_filt]
    have hS_le_U : S.card - b ≤ (U.filter A).card := by
      have hsplit : (U.filter A).card + (S \ U).card = S.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          refine ⟨fun h => h.elim (fun h1 => hU_sub h1.1) And.left, fun h => ?_⟩
          by_cases hu : m ∈ U; exact Or.inl ⟨hu, (Finset.mem_filter.mp h).2⟩; exact Or.inr ⟨h, hu⟩
        · rw [Finset.disjoint_left]; intro m h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mp h1).1
      generalize hSc : S.card = sc at hrem_card ⊢; generalize hUc : (U.filter A).card = uc at hsplit ⊢
      generalize hRc : (S \ U).card = rc at hrem_card hsplit; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2; rw [h1]
    generalize hSc : S.card = sc at hS_le_U hrem_card; generalize hUc : (U.filter A).card = uc at hS_le_U hAr_sum
    generalize hAc : ∑ r ∈ Q, (Ar r).card = ac at hAr_sum h2; generalize hGc : ∑ r ∈ Q, (GoodM r).card = gc at h2
    generalize hIc : I.card = ic at h1; generalize hRc : (S \ U).card = rc at hrem_card; omega
  have hI_le_union : I.card ≤ DML.count (fun m => ∃ d' ∈ D, A m ∧ A (m + d')) a n := by
    have hmem_iff : ∀ m, m ∈ (Finset.Ico a (a + n)).filter (fun m => ∃ d' ∈ D, A m ∧ A (m + d')) ↔
        a ≤ m ∧ m < a + n ∧ ∃ d' ∈ D, A m ∧ A (m + d') := fun m => by simp [Finset.mem_filter, Finset.mem_Ico, and_assoc]
    have hcard : I.card ≤ ((Finset.Ico a (a + n)).filter (fun m => ∃ d' ∈ D, A m ∧ A (m + d'))).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.2) ?_ ?_
      · intro p hp; obtain ⟨_, hpG⟩ := Finset.mem_sigma.mp hp
        have hmA := (Finset.mem_filter.mp hpG).1; have hmblk := (Finset.mem_filter.mp hmA).1
        have hmIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hmblk).1
        obtain ⟨_, _, hAnxt⟩ := hnxt_mem p.1 p.2 hmA (Finset.mem_filter.mp hpG).2
        have hdr := hdiff_range p.1 p.2 hpG; have heqd : nxt p.1 p.2 = p.2 + (nxt p.1 p.2 - p.2) := by omega
        rw [Finset.mem_coe, hmem_iff]
        exact ⟨hmIco.1, hmIco.2, nxt p.1 p.2 - p.2, Finset.mem_Ico.mpr hdr, (Finset.mem_filter.mp hmA).2, by rw [← heqd]; exact hAnxt⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hsr_of : ∀ p ∈ I, p.2 ∈ blk p.1 := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1).1
        have hsr : p₁.1 = p₂.1 := by
          have h1 := (Finset.mem_filter.mp (hsr_of p₁ hp₁)).2; have h2 := (Finset.mem_filter.mp (hsr_of p₂ hp₂)).2
          dsimp only at heq; rw [heq] at h1; exact h1.symm.trans h2
        cases p₁; cases p₂; simp only at hsr heq; subst hsr; subst heq; rfl
    convert hcard using 1; unfold DML.count; congr 1; ext m; simp
  have hqb_le : b * q ≤ n := by dsimp [q]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self n b
  have hK1_I : K₁ * I.card ≤ n := (Nat.mul_le_mul_left K₁ hI_le_union).trans (hN₁ n hnN₁ a)
  have h2kbI : 2 * k * b * I.card ≤ n :=
    (Nat.mul_le_mul_right I.card (show 2 * k * b ≤ K₁ by dsimp [K₁]; nlinarith)).trans hK1_I
  have hSI : S.card ≤ I.card + b + q := by
    generalize hSc : S.card = sc at hI_ge ⊢; generalize hIc : I.card = ic at hI_ge ⊢; omega
  have h2b_lt : 8 * (k * n) < 2 * k * b * S.card := by
    have h1 : n < k * S.card := by
      have hle : k₀ * S.card ≤ k * S.card := Nat.mul_le_mul_right S.card (le_max_left k₀ 2)
      exact hcnt.trans_le hle
    have h2 := Nat.mul_lt_mul_of_pos_left h1 (show 0 < 2 * b by omega)
    have h3 : 2 * b * n = 8 * (k * n) := by dsimp [b]; ring
    have h4 : 2 * b * (k * S.card) = 2 * k * b * S.card := by ring
    rw [h3, h4] at h2; exact h2
  have h2kbS : 2 * k * b * S.card ≤ 2 * k * b * I.card + 32 * u + 2 * (k * n) := by
    have hmul := Nat.mul_le_mul_left (2 * k * b) hSI
    have hq := Nat.mul_le_mul_left (2 * k) hqb_le
    nlinarith [show 2 * k * b * b = 32 * u by dsimp [b, u]; ring]
  have h2n_le : n ≤ k * n := Nat.le_mul_of_pos_left n (show 0 < k by omega)
  have hu_pos : 0 < u := by
    have hk_pos : 0 < k := by omega
    dsimp [u]; positivity
  have h8kn_ge : 32 * u ≤ 8 * (k * n) := by
    have h1 := Nat.mul_le_mul_left (8 * k) hn8
    have h2 : 2 * u ≤ k * u := by simpa using Nat.mul_le_mul_right u hk_ge2
    rw [show 8 * k * (8 * u) = 64 * (k * u) by ring] at h1; omega
  generalize hkn_eq : k * n = v at h2b_lt h2kbS h2n_le h8kn_ge
  omega

/-- Upper Banach density zero (`DML.Sparse`) for any proper closed subset along a totally dense
non-repeating orbit on a Noetherian integral surface. -/
theorem sparse_proper_closed {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) [IsDominant f] (x : X) (hfull : DML.hull (⇑f) x = univ)
    (hinj : Function.Injective (fun n : ℕ => (⇑f)^[n] x))
    (E : Set X) (hE : IsClosed E) (hE_ne : E ≠ univ) :
    DML.Sparse (fun n => (⇑f)^[n] x ∈ E) := by
  have htot : DML.TotallyDense (⇑f) x := totallyDense_of_hull_eq_univ (⇑f) f.continuous f.denseRange x hfull
  exact DML.sparse_proper hdim f.continuous htot hinj hE
    (by rw [hfull]; exact ssubset_iff_subset_ne.mpr ⟨subset_univ _, hE_ne⟩)

/-- Every arithmetic suborbit of a totally dense orbit is dense on an irreducible surface. -/
theorem dense_orbit_arith_dense {X : Scheme.{0}} [IrreducibleSpace X]
    (f : X ⟶ X) (x : X) (htot : DML.TotallyDense (⇑f) x)
    {a : ℕ} (ha : 0 < a) (b : ℕ) :
    DML.hull ((⇑f)^[a]) ((⇑f)^[b] x) = DML.hull (⇑f) x :=
  htot a b ha

end DenseOrbitAndBanachDensity

/-! ## Part 4: Section 11.2 — Changing Models and Birational Invariance -/

section ChangingModels

/-- A step-by-step defined orbit of a dominant rational self-map `(dom, fDom)` on a scheme `X`
starting at `x₀`. -/
structure RationalOrbitData {X : Scheme.{0}} (dom : X.Opens) (fDom : dom.toScheme ⟶ X) (x₀ : X) where
  pts : ℕ → X
  start : pts 0 = x₀
  inDom : ∀ n : ℕ, pts n ∈ dom
  step : ∀ n : ℕ, fDom ⟨pts n, inDom n⟩ = pts (n + 1)

/-- Lifting a step-by-step orbit across a birational morphism `b : S ⟶ X` (`main.tex` lines
2276–2278). -/
theorem stepByStepOrbit_birat_morphism_transfer {S X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsIntegral X] (b : S ⟶ X)
    {domX : X.Opens} {fX : domX.toScheme ⟶ X} {domS : S.Opens} {fS : domS.toScheme ⟶ S}
    (hcompat : ∀ s : S, (hs : s ∈ domS) → (hx : b s ∈ domX) → b s ∈ isoLocus b → b (fS ⟨s, hs⟩) = fX ⟨b s, hx⟩)
    (hpres : ∀ s : S, (hs : s ∈ domS) → b s ∈ isoLocus b → b (fS ⟨s, hs⟩) ∈ isoLocus b)
    (x₀ : X) (orb : RationalOrbitData domX fX x₀)
    (hiso : ∀ n : ℕ, ∃ s : S, b s ∈ isoLocus b ∧ b s = orb.pts n)
    (hdom : ∀ n : ℕ, Classical.choose (hiso n) ∈ domS) :
    ∃ orbS : RationalOrbitData domS fS (Classical.choose (hiso 0)),
      (∀ n : ℕ, b (orbS.pts n) = orb.pts n) ∧
      ∀ (Y : Set X), (DML.PeriodicTail (fun n => orbS.pts n ∈ b ⁻¹' Y) ↔
        DML.PeriodicTail (fun n => orb.pts n ∈ Y)) := by
  let s : ℕ → S := fun n => Classical.choose (hiso n)
  have hs_iso : ∀ n, b (s n) ∈ isoLocus b := fun n => (Classical.choose_spec (hiso n)).1
  have hs_proj : ∀ n, b (s n) = orb.pts n := fun n => (Classical.choose_spec (hiso n)).2
  have hb_inj : ∀ p q : S, b p ∈ isoLocus b → b p = b q → p = q := fun p q hp heq => by
    have hmem : q ∈ (⇑b) ⁻¹' {b p} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr heq.symm)
    rw [DML.Extension.fibre_singleton_of_isoLocus b p hp] at hmem; exact (Set.mem_singleton_iff.mp hmem).symm
  have hs_step : ∀ n, fS ⟨s n, hdom n⟩ = s (n + 1) := fun n => by
    apply hb_inj _ _ (hpres (s n) (hdom n) (hs_iso n))
    have hx : b (s n) ∈ domX := by rw [hs_proj n]; exact orb.inDom n
    have h2 : fX ⟨b (s n), hx⟩ = fX ⟨orb.pts n, orb.inDom n⟩ := by congr 1; exact Subtype.ext (hs_proj n)
    rw [hcompat (s n) (hdom n) hx (hs_iso n), h2, orb.step n, hs_proj (n + 1)]
  refine ⟨⟨s, rfl, hdom, hs_step⟩, hs_proj, fun Y => ?_⟩; simp only [Set.mem_preimage, hs_proj]

/-- Shifted birational-morphism orbit transfer (`main.tex` lines 2276–2278). -/
theorem periodicTail_of_eventual_birat_lift {S X : Scheme.{0}}
    (b : S ⟶ X) (orbX : ℕ → X) (Y : Set X)
    (hper : ∃ (N : ℕ) (orbS : ℕ → S), (∀ n, b (orbS n) = orbX (n + N)) ∧
      DML.PeriodicTail (fun n => orbS n ∈ b ⁻¹' Y)) :
    DML.PeriodicTail (fun n => orbX n ∈ Y) := by
  obtain ⟨N, orbS, hproj, htail⟩ := hper
  exact DML.PeriodicTail.of_shift N (by simpa only [Set.mem_preimage, hproj] using htail)

/-- Semiconjugacy transfer on a forward-invariant open (`main.tex` lines 2280–2288). -/
theorem semiconj_open_dml {U V : Scheme.{0}} (j : U ⟶ V) [IsOpenImmersion j]
    (f : U ⟶ U) (g : V ⟶ V) (U₀ : U.Opens)
    (hcomm : ∀ u : U, u ∈ U₀ → ∃ _ : (⇑f) u ∈ U₀, (⇑g) (j u) = j ((⇑f) u))
    (hg : DML.SchemeDML g) (x : U) (Y : Set U) (hY : IsClosed Y)
    (htail : ∃ N : ℕ, ∀ n ≥ N, (⇑f)^[n] x ∈ U₀) : DML.Visits (⇑f) x Y := by
  obtain ⟨N, hN⟩ := htail
  have hy : ∀ m : ℕ, (⇑f)^[m] ((⇑f)^[N] x) ∈ U₀ := fun m => by rw [← iterate_add_apply]; exact hN (m + N) (Nat.le_add_left N m)
  have hsc : ∀ m : ℕ, (⇑g) (j ((⇑f)^[m] ((⇑f)^[N] x))) = j ((⇑f)^[m + 1] ((⇑f)^[N] x)) := fun m => by
    rw [Function.iterate_succ_apply']; exact (hcomm _ (hy m)).choose_spec
  have hiter : ∀ m : ℕ, (⇑g)^[m] (j ((⇑f)^[N] x)) = j ((⇑f)^[m] ((⇑f)^[N] x)) := fun m => by
    induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, hsc m, Function.iterate_succ_apply']
  let Z : Set V := closure (j '' Y)
  have hmem_Z : ∀ m : ℕ, j ((⇑f)^[m] ((⇑f)^[N] x)) ∈ Z ↔ (⇑f)^[m] ((⇑f)^[N] x) ∈ Y := fun m => by
    have hpre : j ⁻¹' Z = Y := by
      have h1 := j.isEmbedding.isInducing.closure_eq_preimage_closure_image (s := Y); rw [hY.closure_eq] at h1; exact h1.symm
    rw [← Set.mem_preimage, hpre]
  have hvis_y : DML.Visits (⇑f) ((⇑f)^[N] x) Y := by
    have heq : (fun m => (⇑g)^[m] (j ((⇑f)^[N] x)) ∈ Z) = (fun m => (⇑f)^[m] ((⇑f)^[N] x) ∈ Y) := by
      funext m; rw [hiter m, hmem_Z m]
    have h1 : DML.PeriodicTail (fun m => (⇑g)^[m] (j ((⇑f)^[N] x)) ∈ Z) := hg (j ((⇑f)^[N] x)) Z isClosed_closure
    rwa [heq] at h1
  exact DML.Visits.of_shift N hvis_y

end ChangingModels

/-! ## Part 5: Section 11.3 — Integral Points, Deletion of Contracted Curves, and Reduction Collisions -/

section IntegralPointsAndReduction

/-- **Lemma 11.1 (`lem:integral`, scheme finiteness form)**. -/
theorem lem_integral_curve_finiteness {K L A : Type} [Field K] [CharZero K] [Field L]
    [Algebra K L] [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A L] [IsFractionRing A L]
    {C M : Scheme.{0}} (π : C ⟶ Sp K) [GeometricallyIntegral π] [IsProjective π]
    {D : Set C} (hD : IsClosed D) (m : M ⟶ Sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m]
    (hK : (⊤ : IntermediateField ℚ K).FG) (hL : (⊤ : IntermediateField K L).FG)
    (hc : topologicalKrullDim C = 1) (hne : D ≠ univ) (hg : GeomLogGeneral π D)
    (e : pullback m (Sp.map (algebraMap A L)) ≅ pullback ((DML.complement hD).ι ≫ π) (Sp.map (algebraMap K L)))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) (z : Sp L) :
    (range (DML.sectionValue π hD m e z)).Finite :=
  DML.finite_section_values π hD m hK hL hc hne hg e he z

/-- **Lemma 11.1 (`lem:integral`, visit-time finiteness form)**. -/
theorem lem_integral_visit_finiteness {K L A : Type} [Field K] [CharZero K] [Field L]
    [Algebra K L] [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A L] [IsFractionRing A L]
    {C M : Scheme.{0}} (π : C ⟶ Sp K) [GeometricallyIntegral π] [IsProjective π]
    {D : Set C} (hD : IsClosed D) (m : M ⟶ Sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m]
    (c : Candidate K) (hK : (⊤ : IntermediateField ℚ K).FG) (hL : (⊤ : IntermediateField K L).FG)
    (hc : topologicalKrullDim C = 1) (hne : D ≠ univ) (hg : GeomLogGeneral π D)
    (e : pullback m (Sp.map (algebraMap A L)) ≅ pullback ((DML.complement hD).ι ≫ π) (Sp.map (algebraMap K L)))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) (z : Sp L) (down : C → c.X) :
    {n : ℕ | ∃ s, down (DML.sectionValue π hD m e z s) = (⇑c.f)^[n] c.x}.Finite :=
  c.finite_integral_times π hD m hK hL hc hne hg e he z down

/-- **Lemma 11.2 (`lem:delete`, invariant closed avoidance)** (`main.tex` lines 2398–2400). -/
theorem lem_delete_open_avoidance {X : Type*} [TopologicalSpace X]
    (f : X → X) (x : X) (hfull : DML.hull f x = univ)
    (D : Set X) (hD : IsClosed D) (hD_proper : D ≠ univ) (hinv : f ⁻¹' D ⊆ D) :
    ∃ N : ℕ, ∀ n ≥ N, f^[n] x ∉ D := by
  have hex : ∃ n₀ : ℕ, f^[n₀] x ∉ D := by
    by_contra hall; push Not at hall
    exact hD_proper (eq_univ_of_univ_subset (by rw [← hfull]; exact DML.hull_subset hD hall))
  obtain ⟨n₀, hn₀⟩ := hex; refine ⟨n₀, fun n hn hmem => hn₀ ?_⟩
  have hback : ∀ m : ℕ, ∀ y : X, f^[m] y ∈ D → y ∈ D := fun m => by
    induction m with | zero => intro y hy; exact hy | succ m ih => intro y hy; rw [Function.iterate_succ_apply'] at hy; exact ih y (hinv hy)
  exact hback (n - n₀) (f^[n₀] x) ((by rw [← iterate_add_apply, Nat.sub_add_cancel hn] : f^[n - n₀] (f^[n₀] x) = f^[n] x).symm ▸ hmem)

/-- **Lemma 11.2 (`lem:delete`, birational contraction finiteness)**. -/
theorem lem_delete_birat_oneStep_finite (t : ArithmeticCandidate) (hb : Birat t.r.c.f) :
    (oneStepContracted t.r.c.f).Finite := birat_oneStep_contracted_finite t hb

/-- **Lemma 11.2 (`lem:delete`, smooth Picard-rank form)**. -/
theorem lem_delete_birat_contractedToDense_of_smoothPicard
    (hpic : SmoothPicardCompactificationProperty) (t : ArithmeticCandidate) (hb : Birat t.r.c.f) :
    (contractedToDense t.r.c.f).Finite :=
  oneStep_reduction_of_smoothPicard hpic t hb (birat_oneStep_contracted_finite t hb)

/-- **Lemma 11.3 (`lem:collision`, orbit model collisions)**. -/
theorem lem_collision_orbit_model (t : ArithmeticCandidate) (M : OrbitModel t) (l : ℕ) (P : ℕ → Prop)
    (hP : ∃ᶠ n in atTop, P n ∧ (⇑t.r.c.f)^[n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier) :
    ∃ (τ : ℕ → ℕ) (N : ℕ), StrictMono τ ∧
      (∀ n, P (τ n) ∧ (⇑t.r.c.f)^[τ n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier) ∧
      ∀ B : M.V.toScheme.Opens, (B : Set M.V.toScheme).Nonempty →
      ∀ᶠ n in atTop, ∃ y ∈ closedPoints M.V.toScheme, y ∈ B ∧
        ∃ j < N, τ j < τ n ∧ M.point (τ j) y = M.point (τ n) y :=
  M.collisions l P hP

/-- **Lemma 11.3 (`lem:collision`, avoiding cycle extraction)**. -/
theorem lem_collision_avoiding_cycle {K L A : Type} [Field K] [CharZero K] [Field L]
    [Algebra K L] [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A L] [IsFractionRing A L]
    {C M V : Scheme.{0}} (π : C ⟶ Sp K) [GeometricallyIntegral π] [IsProjective π]
    {D : Set C} (hD : IsClosed D) (m : M ⟶ Sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m]
    (c : Candidate K) (hK : (⊤ : IntermediateField ℚ K).FG) (hL : (⊤ : IntermediateField K L).FG)
    (hc : topologicalKrullDim C = 1) (hne : D ≠ univ) (hg : GeomLogGeneral π D)
    (e : pullback m (Sp.map (algebraMap A L)) ≅ pullback ((DML.complement hD).ι ≫ π) (Sp.map (algebraMap K L)))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) (z : Sp L) (down : C → c.X)
    (q : V ⟶ Sp A) (j : M ⟶ V) [IsOpenImmersion j] (hj : j ≫ q = m) {I : Type*} [Finite I]
    (early : I → sectionsOf q) (cover : ∀ w : V, w ∉ range j → ∃ i, (early i).val (q w) = w) (F : V → c.X)
    (compat : ∀ s : sectionsOf m, F (j (s.val (Sp.map (algebraMap A L) z))) = down (DML.sectionValue π hD m e z s))
    (times : I → ℕ) {B : Type*} (proj : Sp A → V → B) (r : Sp A → ℕ → B) (g : Sp A → B → B) (T : Sp A → Set B)
    (step : ∀ y ∈ closedPoints (Sp A), ∀ i, r y (i + 1) = g y (r y i))
    (inv : ∀ y ∈ closedPoints (Sp A), MapsTo (g y) (T y) (T y))
    (init : ∀ y ∈ closedPoints (Sp A), ∀ i, proj y ((early i).val y) = r y (times i) ∧ r y (times i) ∉ T y)
    (later : ∃ᶠ n in atTop, ∃ s : sectionsOf q,
      F (s.val (Sp.map (algebraMap A L) z)) = (⇑c.f)^[n] c.x ∧ ∀ y ∈ closedPoints (Sp A), proj y (s.val y) = r y n) :
    ∃ y ∈ closedPoints (Sp A), ∃ i, ∃ a : ℕ, 0 < a ∧ ∀ t ≥ times i, r y (t + a) = r y t ∧ r y t ∉ T y :=
  c.avoiding_cycle π hD m hK hL hc hne hg e he z down q j hj early cover F compat times proj r g T step inv init later

end IntegralPointsAndReduction

/-! ## Part 6: Section 11.4 — A Local Criterion (`lem:localback` & `lem:finitebranch`) -/

section LocalCriterion

/-- **Lemma 11.4 (`lem:localback`, linear-chart form)**. -/
theorem lem_localback_chart {K R S ι : Type*} [NormedField K] [CommRing R] {v : ι → S → K}
    [Fintype ι] [DecidableEq ι] {d : R} {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] [CharZero K] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (hp : 2 < p) (hv : ∀ i x, ‖v i x‖ ≤ 1) (φ : R →+* K) (hφ : ∀ c, ‖φ c‖ ≤ 1)
    {res : Type*} [CommRing res] [Finite res] (red : R →+* res) (hker : ∀ b, red b = 0 → d ∣ b)
    (A : Matrix ι ι R) (hne : φ d ≠ 0) (hlt : ‖φ d‖ < 1) (G : S → S) (cont : Continuous G)
    (H : ι → S → K) (hH : ∀ i, DML.Local.Expr v (H i)) (hG : ∀ i x, v i (G x) = (∑ j, φ (A i j) * v j x) + φ d * H i x)
    (x : S) (hx : ∀ n : ℕ, ∃ y, G^[n] y = x) {Y : Set S} {α : Type*} (T : α → S → K)
    (hT : ∀ a, DML.Local.Expr v (T a)) (hy : ∀ n : ℕ, G^[n] x ∈ Y ↔ ∀ a, T a (G^[n] x) = 0) : DML.Visits G x Y :=
  DML.Local.backward_dml hp hv φ hφ red hker A hne hlt G cont H hH hG x hx T hT hy

/-- **Lemma 11.4 (`lem:localback`, affine-chart form)**. -/
theorem lem_localback_affine {K R S ι : Type*} [NormedField K] [CommRing R] {v : ι → S → K}
    [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] [CharZero K] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (hp : 2 < p) (hv : ∀ i x, ‖v i x‖ ≤ 1) (φ : R →+* K) (hφ : ∀ c, ‖φ c‖ ≤ 1)
    {resT : Type*} [CommRing resT] [Finite resT] (red : R →+* resT) (hker : ∀ b, red b = 0 → (p : R) ∣ b)
    (A : Matrix ι ι R) (b : ι → R) (G : S → S) (cont : Continuous G) (H : ι → S → K)
    (hH : ∀ i, DML.Local.Expr v (H i)) (hG : ∀ i x, v i (G x) = φ (b i) + (∑ j, φ (A i j) * v j x) + (p : K) * H i x)
    (x : S) (hx : ∀ n : ℕ, ∃ y, G^[n] y = x) {Y : Set S} {α : Type*} (T : α → S → K)
    (hT : ∀ a, DML.Local.Expr v (T a)) (hy : ∀ n : ℕ, G^[n] x ∈ Y ↔ ∀ a, T a (G^[n] x) = 0) : DML.Visits G x Y :=
  DML.Local.affine_backward hp hv φ hφ red hker A b G cont H hH hG x hx T hT hy

/-- **Lemma 11.4 (`lem:localback`, candidate predecessor-depth bound)**. -/
theorem lem_localback_candidate {K : Type} [Field K] [CharZero K] (c : Candidate K) {a : ℕ} (ha : 0 < a) (b i : ℕ)
    (hit : ∃ᶠ n in atTop, (⇑c.f)^[a * n + b] c.x ∈ (c.chain.layer i).carrier) {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {L S R res ι α : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L] [CharZero L]
    [CommRing R] [CommRing res] [Finite res] [Fintype ι] [DecidableEq ι] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (v : ι → S → L) (hv : ∀ l z, ‖v l z‖ ≤ 1) (φ : R →+* L) (hφ : ∀ d, ‖φ d‖ ≤ 1) (red : R →+* res) (u : R)
    (hker : ∀ d, red d = 0 → u ∣ d) (hne : φ u ≠ 0) (hlt : ‖φ u‖ < 1) (A : Matrix ι ι R) (G : S → S) (cont : Continuous G)
    (H : ι → S → L) (hH : ∀ l, DML.Local.Expr v (H l)) (hG : ∀ l z, v l (G z) = (∑ j, φ (A l j) * v j z) + φ u * H l z)
    (z : S) (T : α → S → L) (hT : ∀ t, DML.Local.Expr v (T t))
    (rep : ∀ n : ℕ, (⇑c.f)^[a * n + b] c.x ∈ (c.chain.layer i).carrier ↔ ∀ t, T t (G^[n] z) = 0) :
    ∀ j : ℕ, ∃ m : ℕ, ∀ y, G^[m] y ≠ G^[j] z :=
  c.bounded_predecessors ha b i hit hp v hv φ hφ red u hker hne hlt A G cont H hH hG z T hT rep

/-- **Lemma 11.5 (`lem:finitebranch`, local disc obstruction)**. -/
theorem lem_finitebranch_obstruction {K : Type} [Field K] [CharZero K] (c : Candidate K) {a : ℕ} (ha : 0 < a) (b i : ℕ)
    (hit : ∃ᶠ n in atTop, (⇑c.f)^[a * n + b] c.x ∈ (c.chain.layer i).carrier) {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {L S R res ι α V : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L] [CharZero L]
    [CommRing R] [CommRing res] [Finite res] [Fintype ι] [DecidableEq ι] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TopologicalSpace V] (v_coord : ι → S → L) (hv : ∀ l z, ‖v_coord l z‖ ≤ 1) (φ : R →+* L) (hφ : ∀ d, ‖φ d‖ ≤ 1)
    (red : R →+* res) (u : R) (hker : ∀ d, red d = 0 → u ∣ d) (hne : φ u ≠ 0) (hlt : ‖φ u‖ < 1) (A : Matrix ι ι R)
    (G : S → S) (cont : Continuous G) (H : ι → S → L) (hH : ∀ l, DML.Local.Expr v_coord (H l))
    (hG : ∀ l z, v_coord l (G z) = (∑ j, φ (A l j) * v_coord j z) + φ u * H l z) (z : S) (T : α → S → L)
    (hT : ∀ t, DML.Local.Expr v_coord (T t))
    (rep : ∀ n : ℕ, (⇑c.f)^[a * n + b] c.x ∈ (c.chain.layer i).carrier ↔ ∀ t, T t (G^[n] z) = 0) (η : V → S)
    (τ : ℕ → ℕ) (vis : ℕ → V) (he : ∀ j, η (vis j) = G^[τ j] z) (v₀ : V) (hv₀ : Tendsto vis atTop (nhds v₀))
    (B : Set V) (hB : B ∈ nhds v₀) : ∃ m : ℕ, ∀ d ≥ m, ¬ ∃ s : V → S, ∀ w ∈ B, G^[d] (s w) = η w :=
  DML.obstruct_disc
    (c.bounded_predecessors ha b i hit hp v_coord hv φ hφ red u hker hne hlt A G cont H hH hG z T hT rep)
    η τ vis he v₀ hv₀ B hB

end LocalCriterion

end DML.OpenSurface
