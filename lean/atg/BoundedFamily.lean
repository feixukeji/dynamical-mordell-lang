import DML.Sparse
import NormalizedChain
import IntersectionProjection
import IntersectionProjectionFormula
import CompleteIntersection
import IntersectionSectionFormula
import NumericCurvePull
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
import OAI.NumberTheory.Vojta.Geometry.Numerical.MorseEstimate
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import PrimeIntersectionSign
import CartierCurve
import PrimeEquation
import CanonicalEtale
import EffectivePrimePresentation
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Shrink
import OAI.NumberTheory.Transcendence.Geo.Proj.LinePull
import GeometricLayer
import FieldDescent
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
import OAI.NumberTheory.Transcendence.Geo.QC.PSpaceProof
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Transcendence.Shared.Serre
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import OAI.NumberTheory.Transcendence.Geo.Cx.Actions

/-!
# Bounded-degree curve families have zero upper Banach density (`lem:boundedfamily`, §13)

Formalizes Lemma `lem:boundedfamily` from `main.tex` §13:
Let `X` be a smooth projective geometrically integral surface over a field of
characteristic zero, and `f : X ⟶ X` a polarized endomorphism of weight `δ > 1`.
For any sequence of distinct integral curves visited infinitely often by a dense
orbit, ordered either by successive forward images or as a backward chain
(`lem:chain` / `eq:visits`), the indices of degree at most `M` have zero upper
Banach density (`DML.Sparse`) for every fixed `M`.
-/

noncomputable section

namespace DML.BoundedFamily

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open TopologicalSpace Order
open scoped Classical nonZeroDivisors
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

/-! ### Section 1: Elementary `DML.Sparse` combinatorics -/

theorem sparse_of_finite_union {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ s, DML.Sparse (P i)) :
    DML.Sparse (fun n => ∃ i ∈ s, P i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    exact ⟨0, fun n _ a => by simp [DML.count]⟩
  | @insert i s hi ih =>
    have hEq : (fun n => ∃ j ∈ insert i s, P j n) =
        (fun n => P i n ∨ ∃ j ∈ s, P j n) := by
      funext n
      simp only [Finset.mem_insert, exists_eq_or_imp]
    rw [hEq]
    exact (h i (Finset.mem_insert_self i s)).union
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem not_sparse_exists_of_finite {ι : Type*} [Fintype ι] (P : ι → ℕ → Prop)
    (h : ¬ DML.Sparse (fun n => ∃ i : ι, P i n)) :
    ∃ i : ι, ¬ DML.Sparse (P i) := by
  by_contra hall
  push Not at hall
  have hsp : DML.Sparse (fun n => ∃ i ∈ (Finset.univ : Finset ι), P i n) :=
    sparse_of_finite_union Finset.univ P (fun i _ => hall i)
  have heq : (fun n => ∃ i ∈ (Finset.univ : Finset ι), P i n) = (fun n => ∃ i : ι, P i n) := by
    funext n; simp
  rw [heq] at hsp
  exact h hsp

theorem sparse_finite {A : ℕ → Prop} (hfin : {n | A n}.Finite) : DML.Sparse A := by
  classical
  intro k
  let N := hfin.toFinset.card
  refine ⟨k * N + 1, fun n hn a => ?_⟩
  have hle : DML.count A a n ≤ N := by
    unfold DML.count
    calc ((Finset.Ico a (a + n)).filter A).card
        ≤ hfin.toFinset.card := by
          refine Finset.card_le_card (fun m hm => ?_)
          simp only [Finset.mem_filter] at hm
          exact hfin.mem_toFinset.mpr hm.2
      _ = N := rfl
  calc k * DML.count A a n
      ≤ k * N := Nat.mul_le_mul_left k hle
    _ ≤ n := by omega

private lemma count_mono {A B : ℕ → Prop} (h : ∀ n, A n → B n) (a n : ℕ) :
    DML.count A a n ≤ DML.count B a n := by
  unfold DML.count
  refine Finset.card_le_card (fun m hm => ?_)
  simp only [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, h m hm.2⟩

theorem sparse_mono {A B : ℕ → Prop} (h : ∀ n, A n → B n) (hB : DML.Sparse B) :
    DML.Sparse A := by
  intro k
  obtain ⟨N, hN⟩ := hB k
  exact ⟨N, fun n hn a => (Nat.mul_le_mul_left k (count_mono h a n)).trans (hN n hn a)⟩

private lemma card_sep_ge {a n P : ℕ} {G : Finset ℕ}
    (hG_sub : ∀ x ∈ G, a ≤ x ∧ x < a + n)
    (hG_sep : ∀ x ∈ G, ∀ y ∈ G, x < y → x + P + 1 ≤ y) :
    (G.card - 1) * (P + 1) ≤ n := by
  by_cases hGne : G.Nonempty
  · let L := G.sort (· ≤ ·)
    have hlen : L.length = G.card := Finset.length_sort _
    have hpos : 0 < L.length := by
      rw [hlen]; exact Finset.Nonempty.card_pos hGne
    have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort G (· ≤ ·)
    have hnd : L.Nodup := Finset.sort_nodup G (· ≤ ·)
    have haux : ∀ (i : ℕ) (hi : i < L.length), a + i * (P + 1) ≤ L[i] := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hmem : L[0] ∈ G := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
        simpa using (hG_sub _ hmem).1
      | succ i ih =>
        intro hi
        have hi' : i < L.length := Nat.lt_of_succ_lt hi
        have hlt : L[i] ≤ L[i + 1] := List.pairwise_iff_getElem.mp hsorted i (i + 1) hi' hi (by omega)
        have hne : L[i] ≠ L[i + 1] := by
          have hinj := List.nodup_iff_injective_getElem.mp hnd
          intro he
          have heq : (⟨i, hi'⟩ : Fin L.length) = ⟨i + 1, hi⟩ := hinj he
          have : i = i + 1 := congrArg Fin.val heq
          omega
        have hmem_i : L[i] ∈ G := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi')
        have hmem_s : L[i + 1] ∈ G := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
        have hstep : L[i] + (P + 1) ≤ L[i + 1] :=
          hG_sep _ hmem_i _ hmem_s (lt_of_le_of_ne hlt hne)
        have ih' := ih hi'
        calc a + (i + 1) * (P + 1)
            = a + i * (P + 1) + (P + 1) := by ring
          _ ≤ L[i] + (P + 1) := Nat.add_le_add_right ih' _
          _ ≤ L[i + 1] := hstep
    have hlast := haux (L.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one)
    have hmem_last : L[L.length - 1] ∈ G :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (Nat.sub_lt hpos Nat.zero_lt_one))
    have hlt_last : L[L.length - 1] < a + n := (hG_sub _ hmem_last).2
    have hlast' : a + (G.card - 1) * (P + 1) < a + n := by
      have h2 : a + (G.card - 1) * (P + 1) ≤ L[L.length - 1] := by
        have h1 : L.length - 1 = G.card - 1 := congrArg (· - 1) hlen
        calc a + (G.card - 1) * (P + 1) = a + (L.length - 1) * (P + 1) := by rw [h1]
          _ ≤ L[L.length - 1] := hlast
      exact lt_of_le_of_lt h2 hlt_last
    exact (Nat.lt_of_add_lt_add_left hlast').le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hGne]; simp

/-- Fixed-difference lemma for positive upper Banach density:
if `A` is not `DML.Sparse`, then for some `a ≥ 1`, `{i | A i ∧ A (i + a)}` is not `DML.Sparse`. -/
theorem not_sparse_exists_diff {A : ℕ → Prop} (h : ¬ DML.Sparse A) :
    ∃ a : ℕ, 0 < a ∧ ¬ DML.Sparse (fun i => A i ∧ A (i + a)) := by
  by_contra hall
  push Not at hall
  apply h
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun _ _ _ => by simp⟩
  let P : ℕ := 2 * k
  have hP_ge : 2 ≤ P := by dsimp only [P]; omega
  let B : ℕ → Prop := fun m => ∃ p ∈ Finset.Icc 1 P, A m ∧ A (m + p)
  have hpair : DML.Sparse B :=
    sparse_of_finite_union (Finset.Icc 1 P) (fun p m => A m ∧ A (m + p))
      (fun p hp => hall p (Finset.mem_Icc.mp hp).1)
  obtain ⟨N₀, hN₀⟩ := hpair (2 * k * P)
  let N := max (N₀ + 1) (2 * k * (P + 1) + 2)
  refine ⟨N, fun n hn a => ?_⟩
  have hnN₀ : N₀ ≤ n := by omega
  have hn_big : 2 * k * (P + 1) ≤ n := by omega
  let S := (Finset.Ico a (a + n)).filter A
  let G := S.filter (fun x => ∀ y ∈ S, ¬ (x < y ∧ y ≤ x + P))
  have hS_eq : S.card = DML.count A a n := rfl
  have hS_le : S.card ≤ G.card + DML.count B a n := by
    have hcover : S ⊆ G ∪ (Finset.Ico a (a + n)).filter B := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      by_cases hxG : x ∈ G
      · exact Finset.mem_union_left _ hxG
      · refine Finset.mem_union_right _ ?_
        simp only [G, Finset.mem_filter, hx, true_and, not_forall] at hxG
        push Not at hxG
        obtain ⟨y, hyS, hxy, hyx⟩ := hxG
        refine Finset.mem_filter.mpr ⟨hx'.1, y - x, ?_, hx'.2, ?_⟩
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rw [Nat.add_sub_of_le hxy.le]; exact (Finset.mem_filter.mp hyS).2
    calc S.card
        ≤ (G ∪ (Finset.Ico a (a + n)).filter B).card := Finset.card_le_card hcover
      _ ≤ G.card + ((Finset.Ico a (a + n)).filter B).card := Finset.card_union_le _ _
      _ = G.card + DML.count B a n := by congr 1; unfold DML.count; congr 1; ext m; simp
  have hG_lin : (P + 1) * G.card ≤ n + (P + 1) := by
    rcases Nat.eq_zero_or_pos G.card with h0 | hpos
    · simp [h0]
    · have h1 : (P + 1) * (G.card - 1) ≤ n := by
        have hsep : (G.card - 1) * (P + 1) ≤ n := by
          refine card_sep_ge (a := a) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
          · exact Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          · by_contra hlt
            exact (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).1 ⟨hxy, by omega⟩
        linarith
      have h2 : (P + 1) * G.card = (P + 1) * (G.card - 1) + (P + 1) := by
        conv_lhs => rw [show G.card = (G.card - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
  have hsum : (2 * k * P) * DML.count B a n ≤ n := hN₀ n hnN₀ a
  have hsum_k : (2 * k) * DML.count B a n ≤ n := by
    have hmul : P * ((2 * k) * DML.count B a n) ≤ P * n := by
      calc P * ((2 * k) * DML.count B a n)
          = (2 * k * P) * DML.count B a n := by ring
        _ ≤ n := hsum
        _ ≤ P * n := Nat.le_mul_of_pos_left n (by omega)
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hkS : k * S.card ≤ k * G.card + k * DML.count B a n := by
    calc k * S.card
        ≤ k * (G.card + DML.count B a n) := Nat.mul_le_mul_left k hS_le
      _ = k * G.card + k * DML.count B a n := Nat.mul_add _ _ _
  have hbig : (2 * (P + 1)) * (k * S.card) ≤ (2 * (P + 1)) * n := by
    have h1 : (2 * (P + 1)) * (k * S.card) ≤ (2 * k + P + 1) * n + 2 * k * (P + 1) := by
      calc (2 * (P + 1)) * (k * S.card)
          ≤ (2 * (P + 1)) * (k * G.card + k * DML.count B a n) :=
            Nat.mul_le_mul_left _ hkS
        _ = (2 * k) * ((P + 1) * G.card) + (P + 1) * ((2 * k) * DML.count B a n) := by ring
        _ ≤ (2 * k) * (n + (P + 1)) + (P + 1) * n :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hG_lin) (Nat.mul_le_mul_left _ hsum_k)
        _ = (2 * k + P + 1) * n + 2 * k * (P + 1) := by ring
    have hcoeff : 2 * k + P + 1 + 1 = 2 * (P + 1) := by
      dsimp only [P]; ring
    have h2 : (2 * k + P + 1) * n + 2 * k * (P + 1) ≤ (2 * (P + 1)) * n := by
      have h3 : (2 * k + P + 1) * n + 2 * k * (P + 1) ≤ (2 * k + P + 1 + 1) * n := by
        calc (2 * k + P + 1) * n + 2 * k * (P + 1)
            ≤ (2 * k + P + 1) * n + n := Nat.add_le_add_left hn_big _
          _ = (2 * k + P + 1 + 1) * n := by ring
      rw [hcoeff] at h3
      exact h3
    exact h1.trans h2
  have h2P_pos : 0 < 2 * (P + 1) := by omega
  exact Nat.le_of_mul_le_mul_left hbig h2P_pos

private lemma exists_max_finset_chain {α : Type*} {c : Set (Set α)} (hch : IsChain (· ⊆ ·) c)
    (s : Finset c) (hs : s.Nonempty) : ∃ m ∈ s, ∀ v ∈ s, v.1 ⊆ m.1 := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · obtain ⟨m, hm, hsub⟩ := ih hs'
      rcases hch.total a.2 m.2 with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact ham
        · exact hsub v hvs
      · refine ⟨a, Finset.mem_insert_self a s, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact Subset.rfl
        · exact (hsub v hvs).trans hma
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      exact ⟨a, Finset.mem_singleton_self a, fun v hv => by rw [Finset.mem_singleton.mp hv]⟩

/-- Every nonempty family of closed sets in a Noetherian topological space has a minimal
element under inclusion. -/
theorem exists_minimal_closed {T : Type} [TopologicalSpace T] [NoetherianSpace T]
    {ι : Type*} (P : ι → Prop) (Z : ι → Closeds T) (hne : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → ¬ (Z j < Z i) := by
  classical
  let F : Set (Set T) := {U : Set T | IsOpen U ∧ ∃ i, P i ∧ (Z i : Set T)ᶜ = U}
  have hF_ne : F.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨(Z i : Set T)ᶜ, (Z i).isClosed.isOpen_compl, i, hi, rfl⟩
  have hF_ub : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ F, ∀ V ∈ c, V ⊆ ub := by
    intro c hc hch ⟨U₀, hU₀⟩
    let Uunion : Set T := ⋃₀ c
    have hcomp : IsCompact Uunion := NoetherianSpace.isCompact Uunion
    obtain ⟨s, hs_cov⟩ := hcomp.elim_finite_subcover (fun V : c => (V.1 : Set T))
      (fun V => (hc V.2).1) (fun x hx => by
        obtain ⟨V, hVc, hxV⟩ := Set.mem_sUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨⟨V, hVc⟩, hxV⟩)
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm_s, hm_ub⟩ := exists_max_finset_chain hch s hs
      refine ⟨m.1, hc m.2, fun V hVc => ?_⟩
      rcases hch.total hVc m.2 with hVm | _hmV
      · exact hVm
      · intro x hxV
        have hxU : x ∈ Uunion := Set.mem_sUnion.mpr ⟨V, hVc, hxV⟩
        have hcovx := hs_cov hxU
        rw [Set.mem_iUnion₂] at hcovx
        obtain ⟨W, hWs, hxW⟩ := hcovx
        exact hm_ub W hWs hxW
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      have hempty : Uunion = ∅ := Set.subset_empty_iff.mp (by simpa using hs_cov)
      refine ⟨U₀, hc hU₀, fun V hVc => ?_⟩
      have hVU : V ⊆ ∅ := hempty ▸ Set.subset_sUnion_of_mem hVc
      intro x hxV
      exact (hVU hxV).elim
  obtain ⟨U₀, hU₀⟩ := hF_ne
  obtain ⟨Umax, _, hUmax_max⟩ := zorn_subset_nonempty F hF_ub U₀ hU₀
  obtain ⟨i, hi, hUi⟩ := hUmax_max.prop.2
  refine ⟨i, hi, fun j hj hlt => ?_⟩
  have hmem_j : (Z j : Set T)ᶜ ∈ F := ⟨(Z j).isClosed.isOpen_compl, j, hj, rfl⟩
  have hsub_ij : Umax ⊆ (Z j : Set T)ᶜ := by
    rw [← hUi]
    exact compl_subset_compl.mpr hlt.le
  have hsub_ji : (Z j : Set T)ᶜ ⊆ Umax := hUmax_max.eq_of_subset hmem_j hsub_ij ▸ Subset.rfl
  have hle_ji : (Z i : Set T) ≤ (Z j : Set T) := by
    rw [← hUi] at hsub_ji
    exact compl_subset_compl.mp hsub_ji
  exact hlt.ne (Closeds.ext (Set.Subset.antisymm hlt.le hle_ji))


/-! ### Section 2: Polarized surface dynamics and Plane-Projection Bézout -/

section IterHom

variable {X : Scheme.{0}}

/-- `n`-fold iterate of a scheme endomorphism. -/
def iterHom (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => iterHom f n ≫ f

@[simp] lemma iterHom_zero (f : X ⟶ X) : iterHom f 0 = 𝟙 X := rfl
@[simp] lemma iterHom_succ (f : X ⟶ X) (n : ℕ) : iterHom f (n + 1) = iterHom f n ≫ f := rfl

lemma iterHom_apply (f : X ⟶ X) (n : ℕ) (x : X) :
    iterHom f n x = (⇑f)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterHom_succ, Scheme.Hom.comp_apply, Function.iterate_succ_apply']
    exact congrArg f ih

variable {k : Type} [Field k] {π : X ⟶ Sp k}

lemma iterHom_over {f : X ⟶ X} (hf : f ≫ π = π) (n : ℕ) :
    iterHom f n ≫ π = π := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterHom_succ, Category.assoc, hf, ih]

lemma iterHom_lineMap_iso [AlgebraicGeometry.IsIntegral X] (f : X ⟶ X) (H : X.Line) (δ : ℕ)
    (hpol : (f.lineMap H).Isomorphic (H ^ (δ : ℤ))) (n : ℕ) :
    ((iterHom f n).lineMap H).Isomorphic (H ^ ((δ ^ n : ℕ) : ℤ)) := by
  induction n with
  | zero =>
    change ((𝟙 X : X ⟶ X).lineMap H).Isomorphic (H ^ (1 : ℤ))
    rw [Scheme.Hom.id_lineMap, zpow_one]
    exact .refl H
  | succ n ih =>
    have hpow : H ^ ((δ ^ (n + 1) : ℕ) : ℤ) = (H ^ ((δ ^ n : ℕ) : ℤ)) ^ (δ : ℤ) := by
      rw [← zpow_mul]
      exact congrArg (H ^ ·) (by push_cast; ring)
    change ((iterHom f n ≫ f).lineMap H).Isomorphic (H ^ ((δ ^ (n + 1) : ℕ) : ℤ))
    rw [hpow, Scheme.Hom.comp_lineMap]
    change ((iterHom f n).lineMap (f.lineMap H)).Isomorphic _
    have h1 : ((iterHom f n).lineMap (f.lineMap H)).Isomorphic ((iterHom f n).lineMap (H ^ (δ : ℤ))) :=
      RingSh.Map.isomorphic_lineMap (iterHom f n).map𝒪 hpol
    have h2 : ((iterHom f n).lineMap (H ^ (δ : ℤ))).Isomorphic (((iterHom f n).lineMap H) ^ (δ : ℤ)) :=
      ⟨1, by rw [map_zpow, show LineBundle.principal X.𝒪 1 = 1 from map_one _, one_mul]⟩
    exact h1.trans (h2.trans (ih.pow δ))

end IterHom

section HodgeBezout

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
variable (π : X ⟶ Sp k) [IsProjective π] [Smooth π]
variable (dim : topologicalKrullDim X = 2)

attribute [local instance] IsProjective.of_isClosedImmersion

omit [CharZero k] in
private lemma intersection_zpow_left_bf (L M : X.Line) (n : ℤ) :
    intersection π dim (L ^ n) M = (n : ℤ) * intersection π dim L M := by
  rw [intersection_comm, intersection_zpow, intersection_comm]

omit [CharZero k] in
private lemma hd_one_eq_one_bf {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (ρ : Y ⟶ Sp k) [IsProjective ρ] [Smooth ρ] : hd ρ 1 = 1 := by
  have := IsProjective.isProper ρ
  have : Module.Finite k (S ρ (1 : Y.Line).toMod) := finite_S ρ (1 : Y.Line).fp
  let : Algebra k Y.Fn := ρ.spFn.toAlgebra
  let ev : S ρ (1 : Y.Line).toMod →ₗ[k] Y.Fn :=
    { toFun := fun s => s.app (genericPoint Y) ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro s₁ s₂ h
    have hs₁ := (1 : Y.Line).reg_sections s₁
    have hs₂ := (1 : Y.Line).reg_sections s₂
    have hext : ∀ (a b : (1 : Y.Line).toMod.Sections), (∀ x, a.app x () = b.app x ()) → a = b := by
      intro a b hab
      exact Sheets.Hom.ext (funext fun x => funext fun _ => hab x)
    refine hext s₁ s₂ fun x => ?_
    have hgen : s₁.app (genericPoint Y) () = s₂.app (genericPoint Y) () := by
      apply Y.toFn_injective (genericPoint Y)
      rw [Scheme.toFn_genericPoint, Scheme.toFn_genericPoint]
      exact h
    have h1 : Y.toFn x (s₁.app x ()) = Y.toFn x (s₂.app x ()) := by
      rw [(hs₁ x).toFn, (hs₂ x).toFn]
      change (1 : Y.Line).coeff x * Y.atGen (fun y => s₁.app y ()) =
        (1 : Y.Line).coeff x * Y.atGen (fun y => s₂.app y ())
      rw [show Y.atGen (fun y => s₁.app y ()) = Y.atGen (fun y => s₂.app y ()) from hgen]
    exact Y.toFn_injective x h1
  have hrange : LinearMap.range ev = LinearMap.range (Algebra.linearMap k Y.Fn) := by
    apply le_antisymm
    · rintro _ ⟨s, rfl⟩
      let f : Y.Raw := fun x => s.app x ()
      have hf : (1 : Y.Line).Reg f := (1 : Y.Line).reg_sections s
      have hfn : ∀ n : ℕ, (1 : Y.Line).Reg (f ^ n) := by
        intro n
        induction n with
        | zero => rw [pow_zero]; exact LineBundle.reg_one _
        | succ n ih =>
          rw [pow_succ]
          have hmul : (1 * 1 : Y.Line).Reg (f ^ n * f) := ih.mul hf
          rwa [mul_one] at hmul
      let a : Y.Fn := ev s
      have hsub : ∀ n : ℕ, a ^ n ∈ LinearMap.range ev := by
        intro n
        refine ⟨(1 : Y.Line).sectionOfReg (f ^ n) (hfn n), ?_⟩
        change ((1 : Y.Line).sectionOfReg (f ^ n) (hfn n)).app (genericPoint Y) () = a ^ n
        rw [(1 : Y.Line).sectionOfReg_apply]
        change (f (genericPoint Y)) ^ n = a ^ n
        rfl
      have hle : Submodule.span k (Set.range (fun n : ℕ => a ^ n)) ≤ LinearMap.range ev := by
        rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; exact hsub n
      let A : Subalgebra k Y.Fn :=
        { carrier := Submodule.span k (Set.range (fun n : ℕ => a ^ n))
          mul_mem' := fun {x y} hx hy => by
            refine Submodule.span_induction
              (p := fun u hu => u * y ∈ Submodule.span k (Set.range (fun n : ℕ => a ^ n)))
              (fun u hu => by
                obtain ⟨i, rfl⟩ := hu
                refine Submodule.span_induction
                  (p := fun v hv => a ^ i * v ∈ Submodule.span k (Set.range (fun n : ℕ => a ^ n)))
                  (fun v hv => by
                    obtain ⟨j, rfl⟩ := hv
                    rw [← pow_add]; exact Submodule.subset_span ⟨i + j, rfl⟩)
                  (by simp)
                  (fun v₁ v₂ _ _ ih₁ ih₂ => by rw [mul_add]; exact add_mem ih₁ ih₂)
                  (fun c v _ ihv => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihv) hy)
              (by simp)
              (fun u₁ u₂ _ _ ih₁ ih₂ => by rw [add_mul]; exact add_mem ih₁ ih₂)
              (fun c u _ ihu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihu) hx
          one_mem' := Submodule.subset_span ⟨0, pow_zero a⟩
          add_mem' := add_mem
          zero_mem' := zero_mem _
          algebraMap_mem' := fun c => by
            have : algebraMap k Y.Fn c = c • a ^ 0 := by rw [pow_zero, Algebra.smul_def, mul_one]
            rw [this]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩) }
      have hfinA : Module.Finite k A :=
        Module.Finite.of_injective
          ((LinearEquiv.ofInjective ev hinj).symm.toLinearMap.comp (Submodule.inclusion hle))
          ((LinearEquiv.ofInjective ev hinj).symm.injective.comp (Submodule.inclusion_injective hle))
      have hintA : Algebra.IsIntegral k A := Algebra.IsIntegral.of_finite k A
      let aA : A := ⟨a, Submodule.subset_span ⟨1, pow_one a⟩⟩
      have hint_a : _root_.IsIntegral k a := by
        obtain ⟨p, hp_monic, hp_eval⟩ := hintA.isIntegral aA
        refine ⟨p, hp_monic, ?_⟩
        have hmap := Polynomial.aeval_algHom_apply (Subalgebra.val A) aA p
        have h0 : (Polynomial.aeval aA) p = 0 := (Polynomial.aeval_def aA p).trans hp_eval
        have h1 : (Polynomial.aeval (Subalgebra.val A aA)) p = 0 := by
          rw [hmap, h0, map_zero]
        exact h1
      have hmem : a ∈ algebraicClosure k Y.Fn := mem_algebraicClosure_iff.mpr hint_a.isAlgebraic
      rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k Y.Fn)] at hmem
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
      exact ⟨c, hc⟩
    · rintro _ ⟨c, rfl⟩
      refine ⟨ρ.spSections c, ?_⟩
      exact ρ.spSections_apply c (genericPoint Y) ()
  have h1 : Module.finrank k (LinearMap.range (Algebra.linearMap k Y.Fn)) = 1 := by
    have e := LinearEquiv.ofInjective (Algebra.linearMap k Y.Fn) ρ.spFn.injective
    rw [← e.finrank_eq, Module.finrank_self]
  change (Module.finrank k (S ρ (1 : Y.Line).toMod) : ℤ) = 1
  rw [(LinearEquiv.ofInjective ev hinj).finrank_eq,
    LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hrange), h1, Nat.cast_one]

omit [CharZero k] in
/-- Intersection multiplicity lower bound on `closure {z₁} ∩ closure {z₂}`:
for two distinct height-1 points `z₁ ≠ z₂` on a smooth projective surface `X`,
`(closure {z₁} ∩ closure {z₂}).ncard ≤ intersection π dim (primeLine z₁) (primeLine z₂)`. -/
private lemma ncard_inter_le_intersection
    {z₁ z₂ : X} (hz₁ : Order.height z₁ = 1) (hz₂ : Order.height z₂ = 1) (hne : z₁ ≠ z₂) :
    (closure ({z₁} : Set X) ∩ closure ({z₂} : Set X)).ncard ≤
      intersection π dim (primeLine z₁) (primeLine z₂) := by
  classical
  have := IsProjective.isProper π
  have hpc₁ := prime_curve_cut π dim z₁ hz₁
  let C₂ := locus z₂
  have : IsClosedImmersion (incl z₂) := inferInstance
  have := IsProjective.of_isClosedImmersion (incl z₂)
  have := IsProjective.comp (incl z₂) π
  have := QuasiCompact.compactSpace_of_compactSpace (incl z₂ ≫ π)
  have := LocallyOfFiniteType.isLocallyNoetherian (incl z₂ ≫ π)
  have : AlgebraicGeometry.IsNoetherian C₂ := {}
  have hdimC₂ : topologicalKrullDim C₂ = 1 := locus_dim z₂ hz₂
  have : Nontrivial C₂ := nontrivial_of_dim (by rw [hdimC₂]; decide)
  have : AlgebraicGeometry.IsIntegral C₂ := inferInstance
  have hrange₂ : Set.range (incl z₂) = closure ({z₂} : Set X) := locus_range z₂
  have hz₂_not_cl₁ : z₂ ∉ closure ({z₁} : Set X) := by
    intro hmem
    have hsp : z₁ ⤳ z₂ := (specializes_iff_mem_closure (x := z₁) (y := z₂)).mpr hmem
    have hlt : z₂ < z₁ := ⟨hsp, fun h21 => hne (Inseparable.eq (Specializes.antisymm (show z₂ ⤳ z₁ from h21) hsp)).symm⟩
    have hp := Order.height_strictMono hlt (π.height_lt_top z₂)
    rw [hz₁, hz₂] at hp
    exact lt_irrefl _ hp
  let s : C₂.Raw := (incl z₂).rawMap (primeEquation z₁)
  have hs_reg : ((incl z₂).lineMap (primeLine z₁)).Reg s := by
    have h := (hpc₁.reg.pull (incl z₂))
    simpa only [s, Scheme.Hom.lineMap, Scheme.Hom.rawMap_apply] using h
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hsub : closure ({z₂} : Set X) ⊆ closure ({z₁} : Set X) := by
      rw [← hrange₂]
      rintro _ ⟨y, rfl⟩
      have h0 : s y = 0 := congrFun hs0 y
      by_contra hnotmem
      have hu : IsUnit (primeEquation z₁ (incl z₂ y)) :=
        (prime_equation_unit (rank_two π dim) hz₁ (incl z₂ y)).mpr hnotmem
      have hu' : IsUnit (s y) := hu.map ((incl z₂).mapOs y)
      exact hu'.ne_zero h0
    exact hz₂_not_cl₁ (hsub (subset_closure rfl))
  let S : Set X := closure ({z₁} : Set X) ∩ closure ({z₂} : Set X)
  let F : Set C₂ := incl z₂ ⁻¹' S
  have hS_sub : S ⊆ Set.range (incl z₂) := fun x hx => by rw [hrange₂]; exact hx.2
  have hnot_unit_of_mem : ∀ y ∈ F, ¬ IsUnit (s y) := fun y hyF hu => by
    have hu' : IsUnit (primeEquation z₁ (incl z₂ y)) :=
      isUnit_of_map_unit ((incl z₂).mapOs y) (primeEquation z₁ (incl z₂ y)) hu
    exact ((prime_equation_unit (rank_two π dim) hz₁ (incl z₂ y)).mp hu') hyF.1
  have hF_fin : F.Finite := by
    have hfin_s := finiteZeros (incl z₂ ≫ π) hdimC₂.le hs_reg hs_ne
    refine hfin_s.finite.subset fun y hyF => ?_
    exact mt (vanishing_eq_zero y).mp (hnot_unit_of_mem y hyF)
  have hS_img : S = incl z₂ '' F := by
    ext x; constructor
    · intro hx; obtain ⟨y, rfl⟩ := hS_sub hx; exact ⟨y, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  have hvan_pos : ∀ y ∈ F, 1 ≤ (vanishing s y).toNat := by
    intro y hyF
    have hne0 : vanishing s y ≠ 0 := mt (vanishing_eq_zero y).mp (hnot_unit_of_mem y hyF)
    have hlt : vanishing s y < ⊤ :=
      (finiteZeros (incl z₂ ≫ π) hdimC₂.le hs_reg hs_ne).length y
    exact ENat.toNat_pos hne0 hlt.ne
  have hS_ncard_le : S.ncard ≤ zeros s := by
    classical
    have hF_le : F.ncard ≤ zeros s := by
      rw [Set.ncard_eq_toFinset_card F hF_fin]
      have hzeros : zeros s = ∑ y ∈ hF_fin.toFinset, (vanishing s y).toNat := by
        change (∑ᶠ y : C₂, (vanishing s y).toNat) = _
        refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
        rw [Function.mem_support] at hy
        by_contra hnotF
        have hnotF' : y ∉ F := fun hyF => hnotF (by simpa using hyF)
        have hnot_cl₁ : incl z₂ y ∉ closure ({z₁} : Set X) := fun hcl₁ =>
          hnotF' ⟨hcl₁, hrange₂.symm ▸ Set.mem_range_self y⟩
        have hu : IsUnit (s y) :=
          ((prime_equation_unit (rank_two π dim) hz₁ (incl z₂ y)).mpr hnot_cl₁).map
            ((incl z₂).mapOs y)
        exact hy (by simp [(vanishing_eq_zero y).mpr hu])
      rw [hzeros]
      calc hF_fin.toFinset.card = ∑ _y ∈ hF_fin.toFinset, 1 := by simp
        _ ≤ ∑ y ∈ hF_fin.toFinset, (vanishing s y).toNat :=
          Finset.sum_le_sum fun y hy => hvan_pos y (hF_fin.mem_toFinset.mp hy)
    rw [hS_img, Set.ncard_image_of_injective F (incl z₂).isClosedEmbedding.injective]
    exact hF_le
  have hdeg_eq : degree ((incl z₂).lineMap (primeLine z₁)) =
      intersection π dim (primeLine z₁) (primeLine z₂) := by
    rw [intersection_comm, intersection_prime π dim hz₂ (primeLine z₁), weight]
  rw [← hdeg_eq, degree_eq_zeros (incl z₂ ≫ π) hdimC₂ hs_reg hs_ne]
  exact_mod_cast hS_ncard_le

/-! ### Plane Bézout on `ℙ²_k = Sp k ⨯ PSpace (Fin 3)` -/

private abbrev P2 (k : Type) [Field k] := Sp k ⨯ PSpace (Fin 3)
private abbrev π2 (k : Type) [Field k] : P2 k ⟶ Sp k := prod.fst
private abbrev O2 (k : Type) [Field k] : (P2 k).Line := PSpace.relO1 (Sp k) (Fin 3)

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private theorem plane2IsIntegral (k : Type) [Field k] :
    AlgebraicGeometry.IsIntegral (P2 k) :=
  (π2 k).isIntegral_of_smooth

attribute [local instance] plane2IsIntegral

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma plane2_dim : topologicalKrullDim (P2 k) = 2 := by
  simpa using PSpace.dim k (Fin 3)

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- Dimension of `MvPolynomial.homogeneousSubmodule (Fin 3) k d` satisfies
`2 * finrank = (d + 1) * (d + 2)`. -/
private lemma finrank_homog_fin3 (d : ℕ) :
    2 * Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k d) = (d + 1) * (d + 2) := by
  let eval2H : MvPolynomial (Fin 3) k →+* MvPolynomial (Fin 2) k :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2), 0]
  let eval2 : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
    { eval2H with
      commutes' := fun c => by
        change eval2H (MvPolynomial.C c) = MvPolynomial.C c
        exact MvPolynomial.eval₂Hom_C _ _ _ }
  have heval2_X0 : eval2 (MvPolynomial.X (0 : Fin 3)) = MvPolynomial.X (0 : Fin 2) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have heval2_X1 : eval2 (MvPolynomial.X (1 : Fin 3)) = MvPolynomial.X (1 : Fin 2) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have heval2_X2 : eval2 (MvPolynomial.X (2 : Fin 3)) = 0 :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have heval2_monom : ∀ (e : Fin 3 →₀ ℕ) (c : k),
      eval2 (MvPolynomial.monomial e c) =
        if e 2 = 0 then
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) +
            Finsupp.single (1 : Fin 2) (e 1)) c
        else 0 := fun e c => by
    change eval2H (MvPolynomial.monomial e c) = _
    rw [MvPolynomial.eval₂Hom_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    change MvPolynomial.C c * (MvPolynomial.X (R := k) (0 : Fin 2) ^ e 0 *
        MvPolynomial.X (R := k) (1 : Fin 2) ^ e 1 *
        (0 : MvPolynomial (Fin 2) k) ^ e 2) = _
    by_cases he2 : e 2 = 0
    · simp only [he2, ↓reduceIte, pow_zero, mul_one, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        Finsupp.coe_add, Finsupp.single_apply, Pi.add_apply,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        ite_eq_right (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
    · simp only [he2, ↓reduceIte, zero_pow he2, mul_zero]
  have hmon2 : ∀ (e : Fin 2 →₀ ℕ),
      MvPolynomial.monomial e (1 : k) =
        MvPolynomial.X (R := k) (0 : Fin 2) ^ e 0 * MvPolynomial.X (R := k) (1 : Fin 2) ^ e 1 := by
    intro e
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
  have hcoeff_monom : ∀ {σ : Type} (s t : σ →₀ ℕ) (c : k),
      MvPolynomial.coeff t (MvPolynomial.monomial s c) = if t = s then c else 0 := by
    intro σ s t c
    simp [MvPolynomial.coeff, MvPolynomial.monomial, Finsupp.single_apply, eq_comm]
  have hcoeff_add_gen : ∀ {σ : Type} (t : σ →₀ ℕ) (p q : MvPolynomial σ k),
      MvPolynomial.coeff t (p + q) = MvPolynomial.coeff t p + MvPolynomial.coeff t q := by
    intro σ t p q
    have h := congrFun (congrArg DFunLike.coe (AddMonoidAlgebra.coeff_add p q)) t
    exact h
  have hV_fin : ∀ m : ℕ,
      Module.finrank k (Submodule.span k (Set.range (fun a : Fin (m + 1) =>
        MvPolynomial.X (R := k) (0 : Fin 2) ^ a.1 *
          MvPolynomial.X (R := k) (1 : Fin 2) ^ (m - a.1)))) = m + 1 := by
    intro m
    let v : Fin (m + 1) → MvPolynomial (Fin 2) k := fun a =>
      MvPolynomial.X (R := k) (0 : Fin 2) ^ a.1 *
        MvPolynomial.X (R := k) (1 : Fin 2) ^ (m - a.1)
    have hv_eq : ∀ a : Fin (m + 1), v a =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a.1 +
          Finsupp.single (1 : Fin 2) (m - a.1)) (1 : k) := fun a => by
      rw [hmon2]; simp [v]
    have hli : LinearIndependent k v := by
      rw [linearIndependent_iff']
      intro t c hsum a ha
      have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a.1 +
        Finsupp.single (1 : Fin 2) (m - a.1))) hsum
      simp only [MvPolynomial.coeff_sum] at hcoeff
      have hcoeff0 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a.1 +
          Finsupp.single (1 : Fin 2) (m - a.1)) (0 : MvPolynomial (Fin 2) k) = 0 := rfl
      rw [hcoeff0] at hcoeff
      have hterm : ∀ b : Fin (m + 1),
          MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) (m - a.1))
            (c b • v b) = if b = a then c b else 0 := fun b => by
        rw [hv_eq b, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, hcoeff_monom]
        have hiff : Finsupp.single (0 : Fin 2) a.1 + Finsupp.single (1 : Fin 2) (m - a.1) =
            Finsupp.single (0 : Fin 2) b.1 + Finsupp.single (1 : Fin 2) (m - b.1) ↔ b = a := by
          constructor
          · intro h
            have h0 := congrFun (congrArg DFunLike.coe h) 0
            simp at h0
            exact Fin.ext h0.symm
          · intro h; subst h; rfl
        by_cases hba : b = a
        · simp only [hba, ↓reduceIte]
        · simp only [hba, ↓reduceIte]
          split_ifs with hc
          · exact (hba (hiff.mp hc)).elim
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
      eval2.toLinearMap.comp (Submodule.subtype _)
    have hmul_inj : Function.Injective mulX2 := fun p q h => by
      apply Subtype.ext
      have h1 : MvPolynomial.X (R := k) (2 : Fin 3) * p.1 =
          MvPolynomial.X (R := k) (2 : Fin 3) * q.1 := congrArg Subtype.val h
      exact mul_left_cancel₀ (MvPolynomial.X_ne_zero (2 : Fin 3)) h1
    have hker_eq : LinearMap.ker ev = LinearMap.range mulX2 := by
      ext p
      simp only [LinearMap.mem_ker, LinearMap.mem_range, ev, LinearMap.comp_apply,
        Submodule.subtype_apply, AlgHom.toLinearMap_apply]
      constructor
      · intro hp0
        have hsplit : p.1 =
            (∑ e ∈ p.1.support.filter (fun e => e 2 = 0),
              MvPolynomial.monomial e (MvPolynomial.coeff e p.1)) +
            (∑ e ∈ p.1.support.filter (fun e => e 2 ≠ 0),
              MvPolynomial.monomial e (MvPolynomial.coeff e p.1)) := by
          conv_lhs => rw [p.1.as_sum]
          rw [← Finset.sum_filter_add_sum_filter_not p.1.support (fun e => e 2 = 0)]
        have hsum2_dvd : MvPolynomial.X (R := k) (2 : Fin 3) ∣
            ∑ e ∈ p.1.support.filter (fun e => e 2 ≠ 0),
              MvPolynomial.monomial e (MvPolynomial.coeff e p.1) := by
          refine Finset.dvd_sum fun e he => ?_
          have he2 : e 2 ≠ 0 := (Finset.mem_filter.mp he).2
          refine ⟨MvPolynomial.monomial (e - Finsupp.single (2 : Fin 3) 1) (MvPolynomial.coeff e p.1), ?_⟩
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          have hsupp : Finsupp.single (2 : Fin 3) 1 + (e - Finsupp.single (2 : Fin 3) 1) = e := by
            ext i
            by_cases hi : i = (2 : Fin 3)
            · rw [hi]; simp; omega
            · simp [hi]
          rw [hsupp]
        have hsum1_zero :
            ∑ e ∈ p.1.support.filter (fun e => e 2 = 0),
              MvPolynomial.monomial e (MvPolynomial.coeff e p.1) = 0 := by
          have hev1 : eval2 (∑ e ∈ p.1.support.filter (fun e => e 2 = 0),
              MvPolynomial.monomial e (MvPolynomial.coeff e p.1)) = 0 := by
            have h2 : eval2 (∑ e ∈ p.1.support.filter (fun e => e 2 = 0),
                MvPolynomial.monomial e (MvPolynomial.coeff e p.1)) +
                eval2 (∑ e ∈ p.1.support.filter (fun e => e 2 ≠ 0),
                MvPolynomial.monomial e (MvPolynomial.coeff e p.1)) = 0 := by
              rw [← map_add, ← hsplit, hp0]
            obtain ⟨q, hq⟩ := hsum2_dvd
            rw [hq, map_mul, heval2_X2, zero_mul, add_zero] at h2
            exact h2
          have hcoeff0 : ∀ e ∈ p.1.support.filter (fun e => e 2 = 0), MvPolynomial.coeff e p.1 = 0 := by
            intro e he
            have he2 : e 2 = 0 := (Finset.mem_filter.mp he).2
            let d₀ : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1)
            have hcoeff_add : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → MvPolynomial (Fin 2) k),
                MvPolynomial.coeff d₀ (∑ x ∈ s, f x) =
                ∑ x ∈ s, MvPolynomial.coeff d₀ (f x) := by
              intro s f
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, hcoeff_add_gen, ih]
            have hc := congrArg (MvPolynomial.coeff d₀) hev1
            rw [map_sum, hcoeff_add] at hc
            have hc0 : MvPolynomial.coeff d₀ (0 : MvPolynomial (Fin 2) k) = 0 := rfl
            rw [hc0] at hc
            have hterm_e : ∀ e' ∈ p.1.support.filter (fun e => e 2 = 0),
                MvPolynomial.coeff d₀ (eval2 (MvPolynomial.monomial e' (MvPolynomial.coeff e' p.1))) =
                if e' = e then MvPolynomial.coeff e' p.1 else 0 := by
              intro e' he'
              have he'2 : e' 2 = 0 := (Finset.mem_filter.mp he').2
              simp only [heval2_monom e', he'2, ↓reduceIte]
              rw [hcoeff_monom]
              have hiff : d₀ =
                  Finsupp.single (0 : Fin 2) (e' 0) + Finsupp.single (1 : Fin 2) (e' 1) ↔
                  e' = e := by
                constructor
                · intro h
                  have h0' := congrFun (congrArg DFunLike.coe h) 0
                  have h1' := congrFun (congrArg DFunLike.coe h) 1
                  simp [d₀] at h0' h1'
                  ext i; fin_cases i <;> simp [he2, he'2] <;> omega
                · intro h; subst h; rfl
              simp [hiff]
            rw [Finset.sum_congr rfl hterm_e, Finset.sum_ite_eq'] at hc
            simpa [he] using hc
          refine Finset.sum_eq_zero fun e he => ?_
          rw [hcoeff0 e he, MvPolynomial.monomial_zero]
        have hp_eq : p.1 = ∑ e ∈ p.1.support.filter (fun e => e 2 ≠ 0),
            MvPolynomial.monomial e (MvPolynomial.coeff e p.1) := by
          conv_lhs => rw [hsplit, hsum1_zero, zero_add]
        obtain ⟨q, hq⟩ := hsum2_dvd
        have hp_eq' : p.1 = MvPolynomial.X (R := k) (2 : Fin 3) * q := hp_eq.trans hq
        have hq_hom : q.IsHomogeneous m := by
          have h1 : (MvPolynomial.X (R := k) (2 : Fin 3) * q).IsHomogeneous (m + 1) := hp_eq' ▸
            (MvPolynomial.mem_homogeneousSubmodule (m + 1) p.1).mp p.2
          rw [MvPolynomial.IsHomogeneous] at h1 ⊢
          intro e he
          have h2 : MvPolynomial.coeff (e + Finsupp.single (2 : Fin 3) 1)
              (MvPolynomial.X (R := k) (2 : Fin 3) * q) = MvPolynomial.coeff e q := by
            let d₂ : Fin 3 →₀ ℕ := e + Finsupp.single (2 : Fin 3) 1
            have hsum_coeff : MvPolynomial.coeff d₂ (MvPolynomial.X (R := k) (2 : Fin 3) * q) =
                ∑ d ∈ q.support, MvPolynomial.coeff d₂
                  (MvPolynomial.monomial (Finsupp.single (2 : Fin 3) 1) 1 *
                    MvPolynomial.monomial d (q.coeff d)) := by
              conv_lhs => rw [q.as_sum, Finset.mul_sum, MvPolynomial.X]
              have haux : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → MvPolynomial (Fin 3) k),
                  MvPolynomial.coeff d₂ (∑ x ∈ s, f x) = ∑ x ∈ s, MvPolynomial.coeff d₂ (f x) := by
                intro s f
                induction s using Finset.induction_on with
                | empty => simp
                | @insert a s ha ih =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha, hcoeff_add_gen, ih]
              exact haux _ _
            rw [hsum_coeff]
            have hterm : ∀ d ∈ q.support,
                MvPolynomial.coeff d₂
                  (MvPolynomial.monomial (Finsupp.single (2 : Fin 3) 1) 1 *
                    MvPolynomial.monomial d (q.coeff d)) =
                if d = e then q.coeff d else 0 := fun d _ => by
              rw [MvPolynomial.monomial_mul_monomial, one_mul, hcoeff_monom]
              have hiff : d₂ = Finsupp.single (2 : Fin 3) 1 + d ↔ d = e := by
                constructor
                · intro h; ext i; have := congrFun (congrArg DFunLike.coe h) i
                  simp [d₂] at this ⊢; omega
                · intro h; subst h; dsimp [d₂]; rw [add_comm]
              simp [hiff]
            rw [Finset.sum_congr rfl hterm]
            by_cases heq : e ∈ q.support
            · rw [Finset.sum_ite_eq']; simp only [heq, ↓reduceIte]
            · rw [Finset.sum_ite_eq']; simp only [heq, ↓reduceIte]
              exact (MvPolynomial.notMem_support_iff.mp heq).symm
          by_cases hqe : MvPolynomial.coeff e q = 0
          · exact (he hqe).elim
          · have h1e : (Finsupp.weight 1) (e + Finsupp.single (2 : Fin 3) 1) = m + 1 :=
              h1 (by change MvPolynomial.coeff _ _ ≠ 0; rw [h2]; exact he)
            rw [Finsupp.weight_apply,
              Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at h1e ⊢
            simp at h1e ⊢
            omega
        exact ⟨⟨q, (MvPolynomial.mem_homogeneousSubmodule m q).mpr hq_hom⟩, Subtype.ext hp_eq'.symm⟩
      · rintro ⟨q, rfl⟩
        change eval2 (MvPolynomial.X (R := k) (2 : Fin 3) * q.1) = 0
        rw [map_mul, heval2_X2, zero_mul]
    have hrange_le : LinearMap.range ev ≤
        Submodule.span k (Set.range (fun a : Fin (m + 2) =>
          MvPolynomial.X (R := k) (0 : Fin 2) ^ a.1 *
            MvPolynomial.X (R := k) (1 : Fin 2) ^ (m + 1 - a.1))) := by
      rintro _ ⟨p, rfl⟩
      change eval2 p.1 ∈ _
      rw [p.1.as_sum, map_sum]
      refine Submodule.sum_mem _ fun e he => ?_
      have hdeg : e 0 + e 1 + e 2 = m + 1 := by
        have hne : p.1.coeff e ≠ 0 := fun h0 => MvPolynomial.notMem_support_iff.mpr h0 he
        have hm := (MvPolynomial.mem_homogeneousSubmodule (m + 1) p.1).mp p.2 hne
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hm
      by_cases he2 : e 2 = 0
      · simp only [heval2_monom e, he2, ↓reduceIte]
        have he1 : e 1 = m + 1 - e 0 := by omega
        have hsm : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) +
              Finsupp.single (1 : Fin 2) (e 1)) (p.1.coeff e) =
            p.1.coeff e • (MvPolynomial.X (R := k) (0 : Fin 2) ^ e 0 *
              MvPolynomial.X (R := k) (1 : Fin 2) ^ (m + 1 - e 0)) := by
          rw [← mul_one (p.1.coeff e), ← smul_eq_mul, ← MvPolynomial.smul_monomial, hmon2]
          simp [he1]
        rw [hsm]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e 0, by omega⟩, rfl⟩)
      · simp only [heval2_monom e, he2, ↓reduceIte]
        exact Submodule.zero_mem _
    let ev' : MvPolynomial.homogeneousSubmodule (Fin 3) k (m + 1) →ₗ[k]
        Submodule.span k (Set.range (fun a : Fin (m + 2) =>
          MvPolynomial.X (R := k) (0 : Fin 2) ^ a.1 *
            MvPolynomial.X (R := k) (1 : Fin 2) ^ (m + 1 - a.1))) :=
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
            have hdeg : Finsupp.degree e = m + 1 := by
              rw [show Finsupp.degree e = e.sum (fun _ n => n) from rfl,
                Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
              simp [e]
              omega
            exact hdeg
          refine ⟨⟨MvPolynomial.monomial e (1 : k),
            (MvPolynomial.mem_homogeneousSubmodule (m + 1) _).mpr he_hom⟩, Subtype.ext ?_⟩
          change eval2 (MvPolynomial.monomial e (1 : k)) = _
          have he2 : e 2 = 0 := by simp [e]
          simp only [heval2_monom e, he2, ↓reduceIte, hmon2]
          simp [e])
        ⟨0, Subtype.ext (map_zero _)⟩
        (fun _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ => ⟨p₁ + p₂, Subtype.ext (by simp [map_add, hp₁, hp₂])⟩)
        (fun c _ _ ⟨p, hp⟩ => ⟨c • p, Subtype.ext (by simp [map_smul, hp])⟩) hy
    have hker_fin : Module.finrank k (LinearMap.ker ev') =
        Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k m) := by
      have hker_eq' : LinearMap.ker ev' = LinearMap.ker ev := by
        ext x; simp [ev']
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
          have h1eq : (1 : MvPolynomial (Fin 3) k) = MvPolynomial.monomial 0 1 := rfl
          conv_lhs => rw [p.as_sum]
          conv_rhs => rw [h1eq, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [Finset.sum_eq_single (0 : Fin 3 →₀ ℕ)]
          · intro e he he0
            have hne : p.coeff e ≠ 0 := fun h0 => MvPolynomial.notMem_support_iff.mpr h0 he
            have hdeg := hp0 hne
            rw [Finsupp.weight_apply] at hdeg
            have hsum : e.sum (fun i c => c • (1 : Fin 3 → ℕ) i) = e 0 + e 1 + e 2 := by
              have h1 : e.sum (fun i c => c • (1 : Fin 3 → ℕ) i) = ∑ i : Fin 3, e i := by
                rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
                simp only [Pi.one_apply, nsmul_eq_mul, mul_one, Nat.cast_id]
              rw [h1, Fin.sum_univ_three]
            rw [hsum] at hdeg
            have he_zero : e = 0 := Finsupp.ext fun i => by fin_cases i <;> simp <;> omega
            exact (he0 he_zero).elim
          · intro h0'
            rw [MvPolynomial.notMem_support_iff.mp h0', MvPolynomial.monomial_zero]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [← hsp, finrank_span_singleton (one_ne_zero : (1 : MvPolynomial (Fin 3) k) ≠ 0)]
  induction d with
  | zero => rw [h0]
  | succ d ih =>
    rw [hstep d, mul_add, ih]
    ring

omit [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- On `ℙ²_k = Sp k ⨯ PSpace (Fin 3)`, the self-intersection of `O2 = O(1)` is `1`. -/
private lemma plane_O1_self_intersection_bf (hdim2 : topologicalKrullDim (P2 k) = 2) :
    intersection (π2 k) hdim2 (O2 k) (O2 k) = 1 := by
  have hcohom := QC.PSpaceCohom.assemblyStep.twistCohom k (Fin 3)
  have hhd_plane : ∀ d : ℕ, 2 * hd (π2 k) ((O2 k) ^ d) = ((d : ℤ) + 1) * ((d : ℤ) + 2) := by
    intro d
    have hfin1 : Module.Finite k (S (π2 k) (O2 k ^ d).toMod) := finite_S (π2 k) (O2 k ^ d).fp
    have hfin2 : Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin 3) k d) :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (σ := Fin 3) (R := k) d)
    have heq : Module.finrank k (S (π2 k) (O2 k ^ d).toMod) =
        Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 3) k d) := by
      have hbij := hcohom.poly (by simp : 0 < Nat.card (Fin 3)) d
      let := QC.twistSectionsScalar k (Fin 3) (d : ℤ)
      exact (LinearEquiv.ofBijective (QC.twistPoly k (Fin 3) d) hbij).symm.finrank_eq
    change 2 * (Module.finrank k (S (π2 k) (O2 k ^ d).toMod) : ℤ) = _
    rw [heq]
    have hnat := finrank_homog_fin3 (k := k) d
    exact_mod_cast hnat
  have hsec_ev : ∀ᶠ n : ℤ in atTop,
      (hd (π2 k) ((O2 k) ^ n) - hd (π2 k) ((O2 k) ^ (n - 1))) -
        (hd (π2 k) ((O2 k) ^ (n - 1)) - hd (π2 k) ((O2 k) ^ (n - 2))) =
          intersection (π2 k) hdim2 (O2 k) (O2 k) := by
    have ht2 : Tendsto (fun n : ℤ => n - 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-2) tendsto_id
    have hsec := intersection_section_formula (π2 k)
      (PSpace.isVeryAmple_relO1 (Fin 3) (Sp k)) hdim2 (O2 k) (O2 k) 1
    filter_upwards [ht2.eventually hsec] with n hn
    have hdiff :
        (hd (π2 k) ((O2 k) ^ n) - hd (π2 k) ((O2 k) ^ (n - 1))) -
          (hd (π2 k) ((O2 k) ^ (n - 1)) - hd (π2 k) ((O2 k) ^ (n - 2))) =
            sectionDifference (π2 k) ((O2 k) ^ (n - 2) * 1) (O2 k) (O2 k) := by
      unfold sectionDifference
      have e1 : (O2 k) ^ n = (O2 k) ^ (n - 2) * 1 * (O2 k) * (O2 k) := by
        calc (O2 k) ^ n = (O2 k) ^ ((n - 2) + 1 + 1) := by congr 1; omega
          _ = (O2 k) ^ (n - 2) * (O2 k) * (O2 k) := by rw [zpow_add, zpow_add, zpow_one]
          _ = (O2 k) ^ (n - 2) * 1 * (O2 k) * (O2 k) := by rw [mul_one]
      have e2 : (O2 k) ^ (n - 1) = (O2 k) ^ (n - 2) * 1 * (O2 k) := by
        calc (O2 k) ^ (n - 1) = (O2 k) ^ ((n - 2) + 1) := by congr 1; omega
          _ = (O2 k) ^ (n - 2) * (O2 k) := by rw [zpow_add, zpow_one]
          _ = (O2 k) ^ (n - 2) * 1 * (O2 k) := by rw [mul_one]
      rw [e1, e2]; simp only [mul_one]
    rw [hdiff, hn]
  obtain ⟨n, hn2, hsec_n⟩ := ((eventually_ge_atTop (2 : ℤ)).and hsec_ev).exists
  let d : ℕ := (n - 2).toNat
  have hd_eq : (d : ℤ) = n - 2 := Int.toNat_of_nonneg (by omega)
  have hn_eq : n = (d : ℤ) + 2 := by omega
  rw [hn_eq,
    show (d : ℤ) + 2 - 1 = (d : ℤ) + 1 by omega,
    show (d : ℤ) + 2 - 2 = (d : ℤ) by omega, zpow_natCast,
    show (O2 k) ^ ((d : ℤ) + 2) = (O2 k) ^ (d + 2) from by
      rw [← zpow_natCast (O2 k) (d + 2)]; rfl,
    show (O2 k) ^ ((d : ℤ) + 1) = (O2 k) ^ (d + 1) from by
      rw [← zpow_natCast (O2 k) (d + 1)]; rfl] at hsec_n
  have h0 := hhd_plane d
  have h1 := hhd_plane (d + 1)
  have h2 := hhd_plane (d + 2)
  push_cast at h1 h2
  linarith

omit [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- Two line bundles on an integral scheme that admit everywhere non-zero-divisor regular sections
generating the same stalk ideal everywhere are isomorphic. -/
private lemma isomorphic_of_same_span_bf {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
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

omit [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- Over an infinite field, a finite family of proper submodules does not cover the whole space. -/
private lemma exists_notMem_of_finite_submodules {V : Type*} [AddCommGroup V] [Module k V]
    {ι : Type*} (s : Finset ι) (W : ι → Submodule k V) (hW : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  have hinf : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i s hi ih =>
    obtain ⟨v, hv⟩ := ih (fun j hj => hW j (Finset.mem_insert_of_mem hj))
    have hWi : W i ≠ ⊤ := hW i (Finset.mem_insert_self i s)
    by_cases hvs : v ∉ W i
    · refine ⟨v, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hvs
      · exact hv j hjs
    · push Not at hvs
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ W i := by
        by_contra hall
        push Not at hall
        exact hWi (top_unique fun x _ => hall x)
      have hfin_shift_of_notMem : ∀ (M : Submodule k V), w ∉ M → {c : k | c • w + v ∈ M}.Finite := fun M hwM => by
        by_cases hne : ({c : k | c • w + v ∈ M}).Nonempty
        · obtain ⟨c₀, hc₀⟩ := hne
          refine (Set.finite_singleton c₀).subset fun c hc => Set.mem_singleton_iff.mpr ?_
          by_contra hne_c
          have hdiff : (c - c₀) • w ∈ M := by
            have h1 : (c • w + v) - (c₀ • w + v) ∈ M := M.sub_mem hc hc₀
            have h2 : (c • w + v) - (c₀ • w + v) = (c - c₀) • w := by rw [sub_smul]; abel
            rwa [← h2]
          have hne0 : c - c₀ ≠ 0 := sub_ne_zero.mpr hne_c
          have hw_mem : w ∈ M := by
            have := M.smul_mem (c - c₀)⁻¹ hdiff
            rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at this
          exact hwM hw_mem
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          rw [hne]; exact Set.finite_empty
      have hfin_shift_of_mem : ∀ (M : Submodule k V), v ∉ M → w ∈ M → {c : k | c • w + v ∈ M} = ∅ :=
        fun M hvM hwM => Set.eq_empty_iff_forall_notMem.mpr fun c hc => by
          have hcw : c • w ∈ M := M.smul_mem c hwM
          have hvM' : v ∈ M := by
            have := M.sub_mem hc hcw
            rwa [add_sub_cancel_left] at this
          exact hvM hvM'
      have hbad_i : {c : k | c • w + v ∈ W i}.Finite := hfin_shift_of_notMem (W i) hw
      have hbad_s : (⋃ j ∈ s, {c : k | c • w + v ∈ W j}).Finite := by
        refine Set.Finite.biUnion s.finite_toSet fun j hj => ?_
        by_cases hwj : w ∈ W j
        · rw [hfin_shift_of_mem (W j) (hv j hj) hwj]; exact Set.finite_empty
        · exact hfin_shift_of_notMem (W j) hwj
      have hbad_fin : ({c : k | c • w + v ∈ W i} ∪ ⋃ j ∈ s, {c : k | c • w + v ∈ W j}).Finite :=
        hbad_i.union hbad_s
      obtain ⟨c, hc⟩ := hinf.exists_notMem_finset hbad_fin.toFinset
      refine ⟨c • w + v, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · intro hmem
        exact hc (hbad_fin.mem_toFinset.mpr (Or.inl hmem))
      · intro hmem
        exact hc (hbad_fin.mem_toFinset.mpr (Or.inr (Set.mem_biUnion hjs hmem)))

/-! ### Homogeneous plane cuts and Bézout on `ℙ²_k` -/

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- Homogenization of a polynomial in `MvPolynomial {j : Fin 3 // j ≠ i} k` to degree `d` using `X i`. -/
private def homogPlane (i : Fin 3) (d : ℕ)
    (p : MvPolynomial {j : Fin 3 // j ≠ i} k) : MvPolynomial (Fin 3) k :=
  ∑ r ∈ Finset.range (p.totalDegree + 1),
    MvPolynomial.X i ^ (d - r) *
      MvPolynomial.homogeneousComponent r (MvPolynomial.rename Subtype.val p)

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma homogPlane_isHomogeneous (i : Fin 3) (d : ℕ)
    (p : MvPolynomial {j : Fin 3 // j ≠ i} k)
    (hd : p.totalDegree ≤ d) :
    (homogPlane (k := k) i d p).IsHomogeneous d := by
  unfold homogPlane
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r hr => ?_
  have hr_le : r ≤ d := (Nat.le_of_lt_succ (Finset.mem_range.mp hr)).trans hd
  have h1 := (MvPolynomial.isHomogeneous_X_pow (R := k) i (d - r)).mul
    (MvPolynomial.homogeneousComponent_mem r (MvPolynomial.rename Subtype.val p))
  rwa [Nat.sub_add_cancel hr_le] at h1

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma sum_homogComponent_rename (i : Fin 3) (p : MvPolynomial {j : Fin 3 // j ≠ i} k) :
    (∑ r ∈ Finset.range (p.totalDegree + 1),
      MvPolynomial.homogeneousComponent r (MvPolynomial.rename (R := k) Subtype.val p)) =
      MvPolynomial.rename (R := k) Subtype.val p := by
  have hsub : Finset.range ((MvPolynomial.rename (R := k) Subtype.val p).totalDegree + 1) ⊆
      Finset.range (p.totalDegree + 1) :=
    Finset.range_mono (Nat.add_le_add_right (MvPolynomial.totalDegree_rename_le Subtype.val p) 1)
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (MvPolynomial.rename (R := k) Subtype.val p)]
  symm
  refine Finset.sum_subset hsub fun r _ hr => ?_
  refine MvPolynomial.homogeneousComponent_eq_zero r _ (by
    by_contra hle
    push Not at hle
    exact hr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma chartPoly_homogPlane (i : Fin 3) (d : ℕ)
    (p : MvPolynomial {j : Fin 3 // j ≠ i} k) :
    PSpace.chartPoly i (R := k) (homogPlane (k := k) i d p) =
      PSpace.relChartSpecEquiv (CommRingCat.of k) i p := by
  unfold homogPlane
  simp only [map_sum, map_mul, map_pow, PSpace.chartPoly_X, PSpace.relRatio_self, one_pow, one_mul]
  rw [← map_sum, sum_homogComponent_rename, PSpace.chartPoly_rename]

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- Helper: `genericPoint (P2 k)` belongs to every nonempty standard chart `relChart (Sp k) i`. -/
private lemma genericPoint_mem_relChart_bf (i : Fin 3) (hneU : Nonempty (PSpace.relChart (Sp k) i)) :
    genericPoint (P2 k) ∈ PSpace.relChart (Sp k) i := by
  by_contra hnot
  have hnot' : ¬ (genericPoint (P2 k) ∈ (PSpace.relChart (Sp k) i : Set (P2 k))) := hnot
  have hsub : closure ({genericPoint (P2 k)} : Set (P2 k)) ⊆ (PSpace.relChart (Sp k) i : Set (P2 k))ᶜ :=
    closure_minimal (Set.singleton_subset_iff.mpr hnot') (PSpace.relChart (Sp k) i).isOpen.isClosed_compl
  rw [genericPoint_spec] at hsub
  obtain ⟨w⟩ := hneU
  have hmem : ¬ (w.1 ∈ (PSpace.relChart (Sp k) i : Set (P2 k))) := hsub (Set.mem_univ w.1)
  exact hmem w.2

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- Two homogeneous polynomials of the same degree on `ℙ²_k` with the same `chartPoly i`
are equal. -/
private lemma homog_eq_of_chartPoly_eq (i : Fin 3) {d : ℕ}
    {F₁ F₂ : MvPolynomial (Fin 3) k}
    (h₁ : F₁.IsHomogeneous d) (h₂ : F₂.IsHomogeneous d)
    (heq : PSpace.chartPoly i (R := k) F₁ = PSpace.chartPoly i (R := k) F₂) :
    F₁ = F₂ := by
  have hneU : Nonempty (PSpace.relChart (Sp k) i) := by
    let v0 : {j : Fin 3 // j ≠ i} → Γ(Sp k, ⊤) := fun _ => 0
    let x0 : 𝔸({j : Fin 3 // j ≠ i}; Sp k) :=
      AffineSpace.homOfVector (𝟙 (Sp k)) v0 (PrimeSpectrum.mk ⊥ inferInstance)
    exact ⟨PSpace.ofAffine (Sp k) i x0, by rw [← PSpace.opensRange_ofAffine]; exact ⟨x0, rfl⟩⟩
  have hgen_mem : genericPoint (P2 k) ∈ PSpace.relChart (Sp k) i :=
    genericPoint_mem_relChart_bf i hneU
  have hgen_eq : PSpace.poly (R := k) (ι := Fin 3) F₁ (genericPoint (P2 k)) =
      PSpace.poly (R := k) (ι := Fin 3) F₂ (genericPoint (P2 k)) := by
    rw [PSpace.poly_eq i h₁ (genericPoint (P2 k)) hgen_mem,
      PSpace.poly_eq i h₂ (genericPoint (P2 k)) hgen_mem, heq]
  have hsec_eq : ((O2 k) ^ d).sectionOfReg (PSpace.poly (R := k) (ι := Fin 3) F₁)
        (PSpace.reg_poly h₁) =
      ((O2 k) ^ d).sectionOfReg (PSpace.poly (R := k) (ι := Fin 3) F₂)
        (PSpace.reg_poly h₂) := by
    have hs₁ := ((O2 k) ^ d).reg_sections
      (((O2 k) ^ d).sectionOfReg (PSpace.poly (R := k) (ι := Fin 3) F₁) (PSpace.reg_poly h₁))
    have hs₂ := ((O2 k) ^ d).reg_sections
      (((O2 k) ^ d).sectionOfReg (PSpace.poly (R := k) (ι := Fin 3) F₂) (PSpace.reg_poly h₂))
    refine Sheets.Hom.ext (funext fun x => funext fun _ => (P2 k).toFn_injective x ?_)
    rw [(hs₁ x).toFn, (hs₂ x).toFn]
    change ((O2 k) ^ d).coeff x * (P2 k).atGen (fun y => (PSpace.poly F₁) y) =
      ((O2 k) ^ d).coeff x * (P2 k).atGen (fun y => (PSpace.poly F₂) y)
    have hat : (P2 k).atGen (fun y => (PSpace.poly F₁) y) =
        (P2 k).atGen (fun y => (PSpace.poly F₂) y) := by
      rw [Scheme.atGen_apply, Scheme.atGen_apply, hgen_eq]
    rw [hat]
  have hpoly_eq : PSpace.poly (R := k) (ι := Fin 3) F₁ = PSpace.poly (R := k) (ι := Fin 3) F₂ := by
    funext x
    have h := congrArg (fun s : ((O2 k) ^ d).toMod.Sections => s.app x ()) hsec_eq
    rw [((O2 k) ^ d).sectionOfReg_apply, ((O2 k) ^ d).sectionOfReg_apply] at h
    exact h
  have hcohom := QC.PSpaceCohom.assemblyStep.twistCohom k (Fin 3)
  have hbij := hcohom.poly (by simp : 0 < Nat.card (Fin 3)) d
  let := QC.twistSectionsScalar k (Fin 3) (d : ℤ)
  have htw : QC.twistPoly k (Fin 3) d ⟨F₁, (MvPolynomial.mem_homogeneousSubmodule d F₁).mpr h₁⟩ =
      QC.twistPoly k (Fin 3) d ⟨F₂, (MvPolynomial.mem_homogeneousSubmodule d F₂).mpr h₂⟩ := by
    refine Sheets.Hom.ext (funext fun x => funext fun _ => ?_)
    exact congrFun hpoly_eq x
  exact congrArg Subtype.val (hbij.1 htw)

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- Dehomogenization ring hom `MvPolynomial (Fin 3) k →+* MvPolynomial {j // j ≠ i} k`
setting `X i ↦ 1` and `X (j : Fin 3) ↦ X ⟨j, hj⟩`. -/
private def dehomPlane (i : Fin 3) :
    MvPolynomial (Fin 3) k →+* MvPolynomial {j : Fin 3 // j ≠ i} k :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun l : Fin 3 =>
    if hl : l = i then 1 else MvPolynomial.X ⟨l, hl⟩)

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma dehomPlane_X_self (i : Fin 3) :
    dehomPlane (k := k) i (MvPolynomial.X i) = 1 := by
  simp [dehomPlane]

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma dehomPlane_X_ne (i : Fin 3) {j : Fin 3} (hj : j ≠ i) :
    dehomPlane (k := k) i (MvPolynomial.X j) = MvPolynomial.X ⟨j, hj⟩ := by
  simp [dehomPlane, hj]

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma dehomPlane_rename (i : Fin 3) (p : MvPolynomial {j : Fin 3 // j ≠ i} k) :
    dehomPlane (k := k) i (MvPolynomial.rename Subtype.val p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dehomPlane]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.rename_X, hp]
    congr 1
    exact dehomPlane_X_ne i j.2

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma dehomPlane_homogPlane (i : Fin 3) (d : ℕ)
    (p : MvPolynomial {j : Fin 3 // j ≠ i} k) :
    dehomPlane (k := k) i (homogPlane (k := k) i d p) = p := by
  unfold homogPlane
  simp only [map_sum, map_mul, map_pow, dehomPlane_X_self, one_pow, one_mul]
  rw [← map_sum, sum_homogComponent_rename, dehomPlane_rename]

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma totalDegree_dehomPlane_le (i : Fin 3) (p : MvPolynomial (Fin 3) k) :
    (dehomPlane (k := k) i p).totalDegree ≤ p.totalDegree := by
  classical
  have hmon : ∀ (e : Fin 3 →₀ ℕ) (c : k),
      dehomPlane (k := k) i (MvPolynomial.monomial e c) =
        MvPolynomial.monomial (e.comapDomain Subtype.val Subtype.val_injective.injOn) c := fun e c => by
    change MvPolynomial.eval₂Hom MvPolynomial.C _ (MvPolynomial.monomial e c) = _
    rw [MvPolynomial.eval₂Hom_monomial,
      Finsupp.prod_fintype e (fun l k_1 =>
        (if hl : l = i then (1 : MvPolynomial {j : Fin 3 // j ≠ i} k) else MvPolynomial.X ⟨l, hl⟩) ^ k_1)
        (fun _ => pow_zero _)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceDIte, one_pow, one_mul]
    have hprod : (∏ l ∈ Finset.univ.erase i,
        (if hl : l = i then (1 : MvPolynomial {j : Fin 3 // j ≠ i} k)
          else MvPolynomial.X ⟨l, hl⟩) ^ e l) =
        ∏ x : {j : Fin 3 // j ≠ i},
          (MvPolynomial.X (R := k) x) ^ (e.comapDomain Subtype.val Subtype.val_injective.injOn x) := by
      refine Finset.prod_bij (fun l hl => (⟨l, (Finset.mem_erase.mp hl).1⟩ : {j : Fin 3 // j ≠ i}))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩, rfl⟩)
        (fun l hl => by
          have hli : l ≠ i := (Finset.mem_erase.mp hl).1
          simp only [hli, ↓reduceDIte, Finsupp.comapDomain_apply])
    rw [hprod, MvPolynomial.monomial_eq]
    exact congrArg (MvPolynomial.C c * ·)
      (Finsupp.prod_fintype (e.comapDomain Subtype.val Subtype.val_injective.injOn)
        (fun x k_1 => MvPolynomial.X (R := k) x ^ k_1) (fun _ => pow_zero _)).symm
  have hmon_deg : ∀ (e : Fin 3 →₀ ℕ) (c : k),
      (dehomPlane (k := k) i (MvPolynomial.monomial e c)).totalDegree ≤
        ∑ l : Fin 3, e l := fun e c => by
    rw [hmon e c]
    by_cases hc : c = 0
    · simp [hc]
    · rw [MvPolynomial.totalDegree_monomial _ hc]
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      calc ∑ x : {j : Fin 3 // j ≠ i}, (e.comapDomain Subtype.val Subtype.val_injective.injOn) x
          = ∑ l ∈ Finset.univ.erase i, e l := by
            simp only [Finsupp.comapDomain_apply]
            exact (Finset.sum_subtype (Finset.univ.erase i) (p := fun l => l ≠ i) (fun _ => by simp) e).symm
        _ ≤ ∑ l : Fin 3, e l :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum_eq : ∑ e ∈ p.support, dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e)) =
      dehomPlane (k := k) i p := by
    conv_rhs => rw [p.as_sum, map_sum]
  have htot : (dehomPlane (k := k) i p).totalDegree =
      (∑ e ∈ p.support, dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))).totalDegree := by
    rw [hsum_eq]
  rw [htot, MvPolynomial.totalDegree]
  refine Finset.sup_le fun e' he' => ?_
  have hex : ∃ e ∈ p.support, e' ∈ (dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))).support := by
    by_contra hall
    push Not at hall
    have haux : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → MvPolynomial {j : Fin 3 // j ≠ i} k),
        MvPolynomial.coeff e' (∑ x ∈ s, f x) = ∑ x ∈ s, MvPolynomial.coeff e' (f x) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd : MvPolynomial.coeff e' (f a + ∑ x ∈ s, f x) =
            MvPolynomial.coeff e' (f a) + MvPolynomial.coeff e' (∑ x ∈ s, f x) :=
          congrFun (congrArg DFunLike.coe (AddMonoidAlgebra.coeff_add (f a) (∑ x ∈ s, f x))) e'
        rw [hadd, ih]
    have h0 : MvPolynomial.coeff e' (∑ e ∈ p.support,
        dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))) = 0 := by
      rw [haux]
      exact Finset.sum_eq_zero fun e he => MvPolynomial.notMem_support_iff.mp (hall e he)
    exact (MvPolynomial.mem_support_iff.mp he') h0
  obtain ⟨e, he, he'mem⟩ := hex
  have h1 := hmon_deg e (p.coeff e)
  have h2 : e'.sum (fun _ n => n) ≤ (dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))).totalDegree :=
    Finset.le_sup (f := fun s : {j : Fin 3 // j ≠ i} →₀ ℕ => s.sum fun _ n => n) he'mem
  have h3 : ∑ l : Fin 3, e l = e.sum (fun _ n => n) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hle_p : e.sum (fun _ n => n) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ n => n) he
  exact (h2.trans h1).trans (h3.symm ▸ hle_p)

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma isUnit_of_totalDegree_eq_zero_bf {σ : Type} [Fintype σ]
    {p : MvPolynomial σ k} (hp0 : p ≠ 0) (hpd : p.totalDegree = 0) :
    IsUnit p ∧ p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
  classical
  obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hp0
  have hle0 : e₀.sum (fun _ n => n) ≤ 0 :=
    (Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ n => n) he₀).trans hpd.le
  rw [Finsupp.sum_fintype e₀ (fun _ n => n) (fun _ => rfl)] at hle0
  have he₀_eq : e₀ = 0 := Finsupp.ext fun x =>
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans hle0)
  have h0_mem : (0 : σ →₀ ℕ) ∈ p.support := he₀_eq ▸ he₀
  have hpC : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
    conv_lhs => rw [p.as_sum]
    rw [Finset.sum_eq_single (0 : σ →₀ ℕ)]
    · rfl
    · intro e he he0
      have hle : e.sum (fun _ n => n) ≤ 0 :=
        (Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ n => n) he).trans hpd.le
      rw [Finsupp.sum_fintype e (fun _ n => n) (fun _ => rfl)] at hle
      have he_eq : e = 0 := Finsupp.ext fun x =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans hle)
      exact (he0 he_eq).elim
    · intro h; exact (h h0_mem).elim
  have hc : MvPolynomial.coeff 0 p ≠ 0 := MvPolynomial.mem_support_iff.mp h0_mem
  exact ⟨hpC.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C, hpC⟩

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma totalDegree_dehomPlane_le_of_isHomogeneous (i : Fin 3) {n : ℕ}
    {p : MvPolynomial (Fin 3) k} (hp : p.IsHomogeneous n) :
    (dehomPlane (k := k) i p).totalDegree ≤ n := by
  classical
  have hmon : ∀ (e : Fin 3 →₀ ℕ) (c : k),
      dehomPlane (k := k) i (MvPolynomial.monomial e c) =
        MvPolynomial.monomial (e.comapDomain Subtype.val Subtype.val_injective.injOn) c := fun e c => by
    change MvPolynomial.eval₂Hom MvPolynomial.C _ (MvPolynomial.monomial e c) = _
    rw [MvPolynomial.eval₂Hom_monomial,
      Finsupp.prod_fintype e (fun l k_1 =>
        (if hl : l = i then (1 : MvPolynomial {j : Fin 3 // j ≠ i} k) else MvPolynomial.X ⟨l, hl⟩) ^ k_1)
        (fun _ => pow_zero _)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceDIte, one_pow, one_mul]
    have hprod : (∏ l ∈ Finset.univ.erase i,
        (if hl : l = i then (1 : MvPolynomial {j : Fin 3 // j ≠ i} k)
          else MvPolynomial.X ⟨l, hl⟩) ^ e l) =
        ∏ x : {j : Fin 3 // j ≠ i},
          (MvPolynomial.X (R := k) x) ^ (e.comapDomain Subtype.val Subtype.val_injective.injOn x) := by
      refine Finset.prod_bij (fun l hl => (⟨l, (Finset.mem_erase.mp hl).1⟩ : {j : Fin 3 // j ≠ i}))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩, rfl⟩)
        (fun l hl => by
          have hli : l ≠ i := (Finset.mem_erase.mp hl).1
          simp only [hli, ↓reduceDIte, Finsupp.comapDomain_apply])
    rw [hprod, MvPolynomial.monomial_eq]
    exact congrArg (MvPolynomial.C c * ·)
      (Finsupp.prod_fintype (e.comapDomain Subtype.val Subtype.val_injective.injOn)
        (fun x k_1 => MvPolynomial.X (R := k) x ^ k_1) (fun _ => pow_zero _)).symm
  have hsum_eq : ∑ e ∈ p.support, dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e)) =
      dehomPlane (k := k) i p := by
    conv_rhs => rw [p.as_sum, map_sum]
  rw [← hsum_eq, MvPolynomial.totalDegree]
  refine Finset.sup_le fun e' he' => ?_
  have hex : ∃ e ∈ p.support, e' ∈ (dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))).support := by
    by_contra hall; push Not at hall
    have haux : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → MvPolynomial {j : Fin 3 // j ≠ i} k),
        MvPolynomial.coeff e' (∑ x ∈ s, f x) = ∑ x ∈ s, MvPolynomial.coeff e' (f x) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        let p₁ : AddMonoidAlgebra k ({j : Fin 3 // j ≠ i} →₀ ℕ) := f a
        let p₂ : AddMonoidAlgebra k ({j : Fin 3 // j ≠ i} →₀ ℕ) := ∑ x ∈ s, f x
        have hadd : MvPolynomial.coeff e' (f a + ∑ x ∈ s, f x) =
            MvPolynomial.coeff e' (f a) + MvPolynomial.coeff e' (∑ x ∈ s, f x) := by
          change (p₁ + p₂).coeff e' = p₁.coeff e' + p₂.coeff e'
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        rw [hadd, ih]
    have h0 : MvPolynomial.coeff e' (∑ e ∈ p.support,
        dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))) = 0 := by
      rw [haux]; exact Finset.sum_eq_zero fun e he => MvPolynomial.notMem_support_iff.mp (hall e he)
    exact (MvPolynomial.mem_support_iff.mp he') h0
  obtain ⟨e, he, he'mem⟩ := hex
  have hce : p.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have hde := hp hce
  rw [Finsupp.weight_apply] at hde
  have hsum_e : ∑ l : Fin 3, e l = n := by
    have h1' : ∑ l : Fin 3, e l = ∑ l : Fin 3, e l • (1 : Fin 3 → ℕ) l := by
      refine Finset.sum_congr rfl fun l _ => ?_; simp
    have h2' : ∑ l : Fin 3, e l • (1 : Fin 3 → ℕ) l = e.sum (fun l c => c • (1 : Fin 3 → ℕ) l) :=
      (Finsupp.sum_fintype e (fun l c => c • (1 : Fin 3 → ℕ) l) (fun _ => by simp)).symm
    exact h1'.trans (h2'.trans hde)
  have hmon_deg : (dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))).totalDegree ≤
      ∑ l ∈ Finset.univ.erase i, e l := by
    rw [hmon e (p.coeff e), MvPolynomial.totalDegree_monomial _ hce, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    have heq : ∑ x : {j : Fin 3 // j ≠ i}, (e.comapDomain Subtype.val Subtype.val_injective.injOn) x =
        ∑ l ∈ Finset.univ.erase i, e l := by
      simp only [Finsupp.comapDomain_apply]
      exact (Finset.sum_subtype (Finset.univ.erase i) (p := fun l => l ≠ i) (fun _ => by simp) e).symm
    rw [heq]
  have h2 : e'.sum (fun _ n => n) ≤ (dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))).totalDegree :=
    Finset.le_sup (f := fun s : {j : Fin 3 // j ≠ i} →₀ ℕ => s.sum fun _ n => n) he'mem
  have h3 : ∑ l ∈ Finset.univ.erase i, e l ≤ ∑ l : Fin 3, e l :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  omega

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma totalDegree_dehomPlane_lt_of_dvd_X (i : Fin 3) {n : ℕ}
    {p z : MvPolynomial (Fin 3) k} (hp_ne0 : p ≠ 0) (hp : p.IsHomogeneous n)
    (hdvd : p = MvPolynomial.X i * z) :
    (dehomPlane (k := k) i p).totalDegree + 1 ≤ n := by
  classical
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hpC : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
      conv_lhs => rw [p.as_sum]
      rw [Finset.sum_eq_single (0 : Fin 3 →₀ ℕ)]
      · rfl
      · intro e he he0
        have hde' := hp (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply] at hde'
        have hse : ∑ l : Fin 3, e l = 0 := by
          have h1' : ∑ l : Fin 3, e l = ∑ l : Fin 3, e l • (1 : Fin 3 → ℕ) l := by
            refine Finset.sum_congr rfl fun l _ => ?_; simp
          have h2' : ∑ l : Fin 3, e l • (1 : Fin 3 → ℕ) l = e.sum (fun l c => c • (1 : Fin 3 → ℕ) l) :=
            (Finsupp.sum_fintype e (fun l c => c • (1 : Fin 3 → ℕ) l) (fun _ => by simp)).symm
          rw [h1', h2', hde', hn0]
        exact (he0 (Finsupp.ext fun l => Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hse.le))).elim
      · intro h
        obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hp_ne0
        have hde0 := hp (MvPolynomial.mem_support_iff.mp he₀)
        rw [Finsupp.weight_apply] at hde0
        have hse0 : ∑ l : Fin 3, e₀ l = 0 := by
          have h1' : ∑ l : Fin 3, e₀ l = ∑ l : Fin 3, e₀ l • (1 : Fin 3 → ℕ) l := by
            refine Finset.sum_congr rfl fun l _ => ?_; simp
          have h2' : ∑ l : Fin 3, e₀ l • (1 : Fin 3 → ℕ) l = e₀.sum (fun l c => c • (1 : Fin 3 → ℕ) l) :=
            (Finsupp.sum_fintype e₀ (fun l c => c • (1 : Fin 3 → ℕ) l) (fun _ => by simp)).symm
          rw [h1', h2', hde0, hn0]
        have he0_eq : e₀ = 0 := Finsupp.ext fun l => Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hse0.le)
        exact (h (he0_eq ▸ he₀)).elim
    rw [hpC] at hdvd
    have hc0 : MvPolynomial.coeff 0 p ≠ 0 := fun h => hp_ne0 (by rw [hpC, h, map_zero])
    have h1 := congrArg (fun g : MvPolynomial (Fin 3) k => g.coeff 0) hdvd
    have hR0 : MvPolynomial.coeff 0 (MvPolynomial.X (R := k) i * z) = 0 := by
      have hmul := MvPolynomial.coeff_mul (MvPolynomial.X (R := k) i) z 0
      have hsum0 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (0 : Fin 3 →₀ ℕ),
          (MvPolynomial.X (R := k) i).coeff x.1 * z.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun ⟨s, t⟩ hst => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hst
        have hne : Finsupp.single i 1 ≠ s := by
          intro heq
          have hsi : s i = 0 := by
            have := congrArg (fun f : Fin 3 →₀ ℕ => f i) hst; simp at this ⊢; omega
          have := congrArg (fun f : Fin 3 →₀ ℕ => f i) heq; simp [hsi] at this
        exact mul_eq_zero_of_left (by simp [MvPolynomial.coeff, MvPolynomial.X, MvPolynomial.monomial, hne.symm]) _
      exact hmul.trans hsum0
    have hL1 : MvPolynomial.coeff (0 : Fin 3 →₀ ℕ) (MvPolynomial.C (MvPolynomial.coeff (0 : Fin 3 →₀ ℕ) p)) =
        MvPolynomial.coeff (0 : Fin 3 →₀ ℕ) p := by
      simp [MvPolynomial.coeff_C]
    rw [hL1, hR0] at h1
    exact hc0 h1
  have hmon : ∀ (e : Fin 3 →₀ ℕ) (c : k),
      dehomPlane (k := k) i (MvPolynomial.monomial e c) =
        MvPolynomial.monomial (e.comapDomain Subtype.val Subtype.val_injective.injOn) c := fun e c => by
    change MvPolynomial.eval₂Hom MvPolynomial.C _ (MvPolynomial.monomial e c) = _
    rw [MvPolynomial.eval₂Hom_monomial,
      Finsupp.prod_fintype e (fun l k_1 =>
        (if hl : l = i then (1 : MvPolynomial {j : Fin 3 // j ≠ i} k) else MvPolynomial.X ⟨l, hl⟩) ^ k_1)
        (fun _ => pow_zero _)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceDIte, one_pow, one_mul]
    have hprod : (∏ l ∈ Finset.univ.erase i,
        (if hl : l = i then (1 : MvPolynomial {j : Fin 3 // j ≠ i} k)
          else MvPolynomial.X ⟨l, hl⟩) ^ e l) =
        ∏ x : {j : Fin 3 // j ≠ i},
          (MvPolynomial.X (R := k) x) ^ (e.comapDomain Subtype.val Subtype.val_injective.injOn x) := by
      refine Finset.prod_bij (fun l hl => (⟨l, (Finset.mem_erase.mp hl).1⟩ : {j : Fin 3 // j ≠ i}))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩, rfl⟩)
        (fun l hl => by
          have hli : l ≠ i := (Finset.mem_erase.mp hl).1
          simp only [hli, ↓reduceDIte, Finsupp.comapDomain_apply])
    rw [hprod, MvPolynomial.monomial_eq]
    exact congrArg (MvPolynomial.C c * ·)
      (Finsupp.prod_fintype (e.comapDomain Subtype.val Subtype.val_injective.injOn)
        (fun x k_1 => MvPolynomial.X (R := k) x ^ k_1) (fun _ => pow_zero _)).symm
  have hsum_eq : ∑ e ∈ p.support, dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e)) =
      dehomPlane (k := k) i p := by
    conv_rhs => rw [p.as_sum, map_sum]
  rw [← hsum_eq, MvPolynomial.totalDegree]
  refine Nat.add_le_of_le_sub hn_pos (Finset.sup_le fun e' he' => ?_)
  have hex : ∃ e ∈ p.support, e' ∈ (dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))).support := by
    by_contra hall; push Not at hall
    have haux : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → MvPolynomial {j : Fin 3 // j ≠ i} k),
        MvPolynomial.coeff e' (∑ x ∈ s, f x) = ∑ x ∈ s, MvPolynomial.coeff e' (f x) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        let p₁ : AddMonoidAlgebra k ({j : Fin 3 // j ≠ i} →₀ ℕ) := f a
        let p₂ : AddMonoidAlgebra k ({j : Fin 3 // j ≠ i} →₀ ℕ) := ∑ x ∈ s, f x
        have hadd : MvPolynomial.coeff e' (f a + ∑ x ∈ s, f x) =
            MvPolynomial.coeff e' (f a) + MvPolynomial.coeff e' (∑ x ∈ s, f x) := by
          change (p₁ + p₂).coeff e' = p₁.coeff e' + p₂.coeff e'
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        rw [hadd, ih]
    have h0 : MvPolynomial.coeff e' (∑ e ∈ p.support,
        dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))) = 0 := by
      rw [haux]; exact Finset.sum_eq_zero fun e he => MvPolynomial.notMem_support_iff.mp (hall e he)
    exact (MvPolynomial.mem_support_iff.mp he') h0
  obtain ⟨e, he, he'mem⟩ := hex
  have hce : p.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have hei_pos : 1 ≤ e i := by
    by_contra h0
    have hei0 : e i = 0 := by omega
    have hc0 : p.coeff e = 0 := by
      have hmul := MvPolynomial.coeff_mul (MvPolynomial.X (R := k) i) z e
      have hsum0 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e,
          (MvPolynomial.X (R := k) i).coeff x.1 * z.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun ⟨s, t⟩ hst => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hst
        have hne : Finsupp.single i 1 ≠ s := by
          intro heq
          have hsi : s i = 0 := by
            have := congrArg (fun f : Fin 3 →₀ ℕ => f i) hst; simp [hei0] at this ⊢; omega
          have := congrArg (fun f : Fin 3 →₀ ℕ => f i) heq; simp [hsi] at this
        exact mul_eq_zero_of_left (by simp [MvPolynomial.coeff, MvPolynomial.X, MvPolynomial.monomial, hne.symm]) _
      exact (congrArg (fun g : MvPolynomial (Fin 3) k => g.coeff e) hdvd).trans (hmul.trans hsum0)
    exact hce hc0
  have hde := hp hce
  rw [Finsupp.weight_apply] at hde
  have hsum_e : ∑ l : Fin 3, e l = n := by
    have h1' : ∑ l : Fin 3, e l = ∑ l : Fin 3, e l • (1 : Fin 3 → ℕ) l := by
      refine Finset.sum_congr rfl fun l _ => ?_; simp
    have h2' : ∑ l : Fin 3, e l • (1 : Fin 3 → ℕ) l = e.sum (fun l c => c • (1 : Fin 3 → ℕ) l) :=
      (Finsupp.sum_fintype e (fun l c => c • (1 : Fin 3 → ℕ) l) (fun _ => by simp)).symm
    exact h1'.trans (h2'.trans hde)
  have hmon_eq : (dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))).totalDegree =
      ∑ l ∈ Finset.univ.erase i, e l := by
    rw [hmon e (p.coeff e), MvPolynomial.totalDegree_monomial _ hce, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [Finsupp.comapDomain_apply]
    exact (Finset.sum_subtype (Finset.univ.erase i) (p := fun l => l ≠ i) (fun _ => by simp) e).symm
  have h2 : e'.sum (fun _ n => n) ≤ (dehomPlane (k := k) i (MvPolynomial.monomial e (p.coeff e))).totalDegree :=
    Finset.le_sup (f := fun s : {j : Fin 3 // j ≠ i} →₀ ℕ => s.sum fun _ n => n) he'mem
  have herase : ∑ l ∈ Finset.univ.erase i, e l + e i = ∑ l : Fin 3, e l :=
    Finset.sum_erase_add Finset.univ e (Finset.mem_univ i)
  omega

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma chartPoly_eq_relChartSpecEquiv_dehomPlane (i : Fin 3) (p : MvPolynomial (Fin 3) k) :
    PSpace.chartPoly i (R := k) p =
      PSpace.relChartSpecEquiv (CommRingCat.of k) i (dehomPlane (k := k) i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    change PSpace.chartPoly i (R := k) (MvPolynomial.C a) = _
    rw [PSpace.chartPoly_C, show dehomPlane (k := k) i (MvPolynomial.C a) = MvPolynomial.C a from
      MvPolynomial.eval₂Hom_C _ _ _, PSpace.relChartSpecEquiv_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p l hp =>
    simp only [map_mul, PSpace.chartPoly_X, hp]
    congr 1
    change PSpace.relRatio (Sp k) i l = PSpace.relChartSpecEquiv (CommRingCat.of k) i (dehomPlane i (MvPolynomial.X l))
    by_cases hli : l = i
    · subst hli
      rw [dehomPlane_X_self, map_one, PSpace.relRatio_self]
    · rw [dehomPlane_X_ne i hli, PSpace.relChartSpecEquiv_X]

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- Every height-1 prime ideal in `MvPolynomial {j : Fin 3 // j ≠ i} k` is generated by an
irreducible polynomial of positive total degree. -/
private lemma exists_irreducible_of_height_one (i : Fin 3)
    (P : Ideal (MvPolynomial {j : Fin 3 // j ≠ i} k)) [hPprime : P.IsPrime]
    (hP : P.height = 1) :
    ∃ f : MvPolynomial {j : Fin 3 // j ≠ i} k, Irreducible f ∧ 1 ≤ f.totalDegree ∧
      P = Ideal.span {f} := by
  let R := MvPolynomial {j : Fin 3 // j ≠ i} k
  have hbot_height : (⊥ : Ideal R).height = 0 := Ideal.height_bot
  have hspan_height_ge1 : ∀ {Q : Ideal R} [Q.IsPrime], Q ≠ ⊥ → 1 ≤ Q.height := fun {Q} hQ hne => by
    have h0 : Order.height (⟨⊥, inferInstance⟩ : PrimeSpectrum R) = 0 :=
      (PrimeSpectrum.height_eq_orderHeight ⟨⊥, inferInstance⟩).symm.trans hbot_height
    have hle : (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ≤ ⟨Q, hQ⟩ := fun _ hx => bot_le (a := Q) hx
    have hlt : (⟨⊥, inferInstance⟩ : PrimeSpectrum R) < ⟨Q, hQ⟩ :=
      lt_of_le_of_ne hle (fun h => hne (congrArg PrimeSpectrum.asIdeal h.symm))
    have htop : Order.height (⟨⊥, inferInstance⟩ : PrimeSpectrum R) < (⊤ : ℕ∞) := by
      rw [h0]; decide
    have hmono : Order.height (⟨⊥, inferInstance⟩ : PrimeSpectrum R) <
        Order.height (⟨Q, hQ⟩ : PrimeSpectrum R) :=
      Order.height_strictMono hlt htop
    rw [h0, ← PrimeSpectrum.height_eq_orderHeight ⟨Q, hQ⟩] at hmono
    exact Order.one_le_iff_pos.mpr (by omega)
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, hbot_height] at hP
    exact one_ne_zero hP.symm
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
    intro hl0
    rw [hl0, Multiset.prod_zero] at hl_prod_mem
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
  have hspan_le_P : Ideal.span ({f} : Set R) ≤ P :=
    (Ideal.span_singleton_le_iff_mem P).mpr hfP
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
    have hfC : f = MvPolynomial.C (MvPolynomial.coeff 0 f) := by
      conv_lhs => rw [f.as_sum]
      rw [Finset.sum_eq_single (0 : {j : Fin 3 // j ≠ i} →₀ ℕ)]
      · rfl
      · intro e he he0
        have hle : e.sum (fun _ n => n) ≤ f.totalDegree :=
          Finset.le_sup (f := fun s : {j : Fin 3 // j ≠ i} →₀ ℕ => s.sum fun _ n => n) he
        rw [hd0] at hle
        have hsum : ∑ x : {j : Fin 3 // j ≠ i}, e x = 0 := by
          rw [Finsupp.sum_fintype e (fun _ n => n) (fun _ => rfl)] at hle
          exact Nat.eq_zero_of_le_zero hle
        have he_zero : e = 0 := Finsupp.ext fun j =>
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum.le)
        exact (he0 he_zero).elim
      · intro h0'
        rw [MvPolynomial.notMem_support_iff.mp h0', map_zero]
    have hunit : IsUnit f := by
      rw [hfC]
      have hc0 : MvPolynomial.coeff 0 f ≠ 0 := by
        intro h0; rw [h0, map_zero] at hfC; exact hf_ne0 hfC
      exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
    exact hf_irr.not_isUnit hunit
  exact ⟨f, hf_irr, hdeg_pos, hspan_eq_P.symm⟩

/-- Local `IsPrime` and `Algebra`/`IsLocalization.AtPrime` instances on `Sp R`. -/
private local instance (R : Type) [CommRing R] (x : Sp R) :
    x.asIdeal.IsPrime :=
  x.isPrime

private local instance (R : Type) [CommRing R] (x : Sp R) :
    Algebra R ((Sp R).Os x) :=
  ((Sp R).ptOs x).toRingHom.toAlgebra

private local instance (R : Type) [CommRing R] (x : Sp R) :
    IsLocalization.AtPrime ((Sp R).Os x) x.asIdeal :=
  Sp.isLocalization_ptOs x

/-- Helper: in a domain `R`, `P.primeCompl` consists of non-zero-divisors. -/
private lemma primeCompl_le_nonZeroDivisors_bf {R : Type} [CommRing R] [IsDomain R]
    (P : Ideal R) [P.IsPrime] : P.primeCompl ≤ nonZeroDivisors R := by
  intro r hr
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  exact hr (h0 ▸ P.zero_mem)

/-- Ring isomorphism `k ≃+* Γ(Sp k, ⊤)`. -/
private noncomputable def fieldGammaEquiv (k : Type) [Field k] : k ≃+* Γ(Sp k, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv

/-- Ring isomorphism `MvPolynomial {l // l ≠ i} Γ(Sp k, ⊤) ≃+* MvPolynomial {l // l ≠ i} k`. -/
private noncomputable def polyGammaEquiv (i : Fin 3) :
    MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤) ≃+* MvPolynomial {l : Fin 3 // l ≠ i} k :=
  RingEquiv.ofBijective (MvPolynomial.map (fieldGammaEquiv (k := k)).symm.toRingHom)
    ⟨MvPolynomial.map_injective _ (fieldGammaEquiv (k := k)).symm.injective,
     MvPolynomial.map_surjective _ (fieldGammaEquiv (k := k)).symm.surjective⟩

/-- Isomorphism `Sp (MvPolynomial {l : Fin 3 // l ≠ i} k) ≅ 𝔸({l : Fin 3 // l ≠ i}; Sp k)`. -/
private noncomputable def planeChartIso (i : Fin 3) :
    Sp (MvPolynomial {l : Fin 3 // l ≠ i} k) ≅ 𝔸({l : Fin 3 // l ≠ i}; Sp k) :=
  (Scheme.Spec.mapIso (polyGammaEquiv (k := k) i).toCommRingCatIso.op)
    ≪≫ (AffineSpace.isoOfIsAffine {l : Fin 3 // l ≠ i} (Sp k)).symm

/-- Open immersion `Sp (MvPolynomial {l : Fin 3 // l ≠ i} k) ⟶ ℙ²_k` parameterizing the standard chart `U_i`. -/
private noncomputable def planeChartHom (i : Fin 3) :
    Sp (MvPolynomial {l : Fin 3 // l ≠ i} k) ⟶ P2 k :=
  (planeChartIso (k := k) i).hom ≫ PSpace.ofAffine (Sp k) i

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private instance planeChartHom_isOpenImmersion (i : Fin 3) :
    IsOpenImmersion (planeChartHom (k := k) i) := by
  unfold planeChartHom; infer_instance

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma planeChartHom_opensRange (i : Fin 3) :
    (planeChartHom (k := k) i).opensRange = PSpace.relChart (Sp k) i := by
  unfold planeChartHom
  rw [Scheme.Hom.opensRange_comp_of_isIso, PSpace.opensRange_ofAffine]

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma planeChartHom_preimage (i : Fin 3) :
    planeChartHom (k := k) i ⁻¹ᵁ PSpace.relChart (Sp k) i = ⊤ :=
  top_le_iff.mp fun y _ => by
    change planeChartHom (k := k) i y ∈ PSpace.relChart (Sp k) i
    rw [← PSpace.opensRange_ofAffine]
    exact ⟨(planeChartIso (k := k) i).hom y, rfl⟩

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma planeChartIso_hom_appTop_eval (i : Fin 3) (g : MvPolynomial {l : Fin 3 // l ≠ i} k) :
    (planeChartIso (k := k) i).hom.appTop
      ((AffineSpace.isoOfIsAffine {l : Fin 3 // l ≠ i} (Sp k)).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))).inv
          ((polyGammaEquiv (k := k) i).symm g))) =
      Sp.global g := by
  have hcomp : (planeChartIso (k := k) i).hom ≫
      (AffineSpace.isoOfIsAffine {l : Fin 3 // l ≠ i} (Sp k)).hom =
      Scheme.Spec.map (CommRingCat.ofHom (polyGammaEquiv (k := k) i).toRingHom).op := by
    dsimp only [planeChartIso]
    simp
  let q₀ : MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤) := (polyGammaEquiv (k := k) i).symm g
  have h1 := congrArg (fun (m : Sp (MvPolynomial {l : Fin 3 // l ≠ i} k) ⟶
      Spec (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))) =>
      m.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))).inv q₀)) hcomp
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1
  have h2 : (Scheme.Spec.map (CommRingCat.ofHom (polyGammaEquiv (k := k) i).toRingHom).op).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))).inv q₀) =
      Sp.global g := by
    have hnat' := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (polyGammaEquiv (k := k) i).toRingHom)) q₀
    rw [CommRingCat.comp_apply] at hnat'
    exact hnat'.symm.trans (by
      change Sp.global ((polyGammaEquiv (k := k) i) ((polyGammaEquiv (k := k) i).symm g)) = Sp.global g
      rw [(polyGammaEquiv (k := k) i).apply_symm_apply])
  rw [h2] at h1
  exact h1

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma planeChartHom_appLE_relChartSpecEquiv (i : Fin 3)
    (g : MvPolynomial {l : Fin 3 // l ≠ i} k) :
    (planeChartHom (k := k) i).appLE (PSpace.relChart (Sp k) i) ⊤ (planeChartHom_preimage i).ge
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
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rfl
  have hcomp_aff : ∀ p : MvPolynomial {l : Fin 3 // l ≠ i} k,
      (PSpace.ofAffine (Sp k) i).appLE (PSpace.relChart (Sp k) i) ⊤
        (PSpace.preimage_ofAffine (Sp k) i).ge
        (PSpace.relChartSpecEquiv (CommRingCat.of k) i p) =
      (AffineSpace.isoOfIsAffine {l : Fin 3 // l ≠ i} (Sp k)).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial {l : Fin 3 // l ≠ i} Γ(Sp k, ⊤)))).inv
          ((polyGammaEquiv (k := k) i).symm p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [PSpace.relChartSpecEquiv_C, hinv_eval]
      have hC : (polyGammaEquiv (k := k) i).symm (MvPolynomial.C a) =
          MvPolynomial.C (fieldGammaEquiv k a) := by
        apply (polyGammaEquiv (k := k) i).injective
        rw [RingEquiv.apply_symm_apply]; dsimp only [polyGammaEquiv]; simp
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
      have hX : (polyGammaEquiv (k := k) i).symm (MvPolynomial.X j) = MvPolynomial.X j := by
        apply (polyGammaEquiv (k := k) i).injective
        rw [RingEquiv.apply_symm_apply]
        dsimp only [polyGammaEquiv]
        simp
      rw [hX, hinv_eval, MvPolynomial.eval₂Hom_X']
  have hpre : (planeChartHom (k := k) i) ⁻¹ᵁ PSpace.relChart (Sp k) i = ⊤ := planeChartHom_preimage i
  have h1 : (planeChartHom (k := k) i).appLE (PSpace.relChart (Sp k) i) ⊤ hpre.ge
      (PSpace.relChartSpecEquiv (CommRingCat.of k) i g) =
      (planeChartIso (k := k) i).hom.appTop
        ((PSpace.ofAffine (Sp k) i).appLE (PSpace.relChart (Sp k) i) ⊤
          (PSpace.preimage_ofAffine (Sp k) i).ge
          (PSpace.relChartSpecEquiv (CommRingCat.of k) i g)) := by
    have hcomp_app := Scheme.Hom.appLE_comp_appLE (planeChartIso (k := k) i).hom
      (PSpace.ofAffine (Sp k) i) (PSpace.relChart (Sp k) i) ⊤ ⊤
      (PSpace.preimage_ofAffine (Sp k) i).ge le_top
    have hcomp_app' := congrArg (fun φ => φ (PSpace.relChartSpecEquiv (CommRingCat.of k) i g)) hcomp_app.symm
    dsimp only [planeChartHom]
    simpa only [CommRingCat.comp_apply, Scheme.Hom.appLE_top] using hcomp_app'
  rw [h1, hcomp_aff g]
  exact planeChartIso_hom_appTop_eval i g

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma germOs_app_preimage_top_bf {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)
    (hU : f ⁻¹ᵁ U = ⊤) (y : X) (hyU : y ∈ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    (X.germOs (f ⁻¹ᵁ U) y hyU) (f.app U s) = (X.germOs ⊤ y trivial) (f.appLE U ⊤ hU.ge s) :=
  (X.germOs_res (homOfLE hU.ge) y trivial (f.app U s)).symm

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma planeChartHom_mapOs_relChartSpecEquiv (i : Fin 3)
    (g : MvPolynomial {l : Fin 3 // l ≠ i} k)
    (y : Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)) :
    (planeChartHom (k := k) i).mapOs y
      ((P2 k).germOs (PSpace.relChart (Sp k) i) (planeChartHom (k := k) i y)
        (planeChartHom_opensRange (k := k) i ▸ Set.mem_range_self y)
        (PSpace.relChartSpecEquiv (CommRingCat.of k) i g)) =
      algebraMap (MvPolynomial {l : Fin 3 // l ≠ i} k)
        ((Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)).Os y) g := by
  have hyU : planeChartHom (k := k) i y ∈ PSpace.relChart (Sp k) i :=
    planeChartHom_opensRange (k := k) i ▸ Set.mem_range_self y
  have h2 := Scheme.Hom.mapOs_germOs (planeChartHom (k := k) i) (PSpace.relChart (Sp k) i) y hyU
    (PSpace.relChartSpecEquiv (CommRingCat.of k) i g)
  have h3 : ((Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)).germOs
      ((planeChartHom (k := k) i) ⁻¹ᵁ PSpace.relChart (Sp k) i) y hyU)
      ((planeChartHom (k := k) i).app (PSpace.relChart (Sp k) i)
        (PSpace.relChartSpecEquiv (CommRingCat.of k) i g)) =
      algebraMap (MvPolynomial {l : Fin 3 // l ≠ i} k)
        ((Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)).Os y) g := by
    rw [germOs_app_preimage_top_bf (planeChartHom (k := k) i) (PSpace.relChart (Sp k) i)
      (planeChartHom_preimage i) y hyU, planeChartHom_appLE_relChartSpecEquiv i g, ← Sp.raw_eq_germ g y]
    rfl
  exact h2.trans h3

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- An irreducible element in a prime ideal `P` of a UFD domain `R` remains irreducible in
`Localization.AtPrime P`. -/
private lemma hirr_loc_bf {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (P : Ideal R) [hPprime : P.IsPrime] {p : R} (hp : Irreducible p) (hpP : p ∈ P) :
    Irreducible (algebraMap R (Localization.AtPrime P) p) := by
  let L := Localization.AtPrime P
  refine ⟨?_, ?_⟩
  · intro hu
    rw [IsLocalization.AtPrime.isUnit_to_map_iff L P p] at hu
    exact hu hpP
  · intro a b hab
    obtain ⟨⟨r₁, s₁⟩, ha⟩ := IsLocalization.surj P.primeCompl a
    obtain ⟨⟨r₂, s₂⟩, hb⟩ := IsLocalization.surj P.primeCompl b
    have hs₁ : (s₁ : R) ∉ P := s₁.2
    have hs₂ : (s₂ : R) ∉ P := s₂.2
    have hs₁₂ : (s₁ : R) * (s₂ : R) ∉ P := fun h => (hPprime.mem_or_mem h).elim hs₁ hs₂
    have ha_eq : a = IsLocalization.mk' L r₁ s₁ :=
      IsLocalization.eq_mk'_iff_mul_eq.mpr ha
    have hb_eq : b = IsLocalization.mk' L r₂ s₂ :=
      IsLocalization.eq_mk'_iff_mul_eq.mpr hb
    rw [ha_eq, hb_eq] at hab
    have hmul : IsLocalization.mk' L (r₁ * r₂) (s₁ * s₂) = algebraMap R L p := by
      rw [IsLocalization.mk'_mul, hab]
    have hmul' : algebraMap R L (r₁ * r₂) = algebraMap R L (p * ((s₁ : R) * (s₂ : R))) := by
      have h1 : IsLocalization.mk' L ((s₁ : R) * (s₂ : R) * (r₁ * r₂)) (s₁ * s₂) =
          algebraMap R L ((s₁ : R) * (s₂ : R)) * algebraMap R L p := by
        rw [← hmul, ← IsLocalization.mul_mk'_eq_mk'_of_mul, map_mul]
      have h2 : IsLocalization.mk' L ((s₁ : R) * (s₂ : R) * (r₁ * r₂)) (s₁ * s₂) =
          algebraMap R L (r₁ * r₂) := by
        symm
        rw [IsLocalization.eq_mk'_iff_mul_eq, mul_comm (algebraMap R L (r₁ * r₂)), ← map_mul]
        rfl
      exact h2.symm.trans (by rw [h1, mul_comm, ← map_mul])
    have hinj := IsLocalization.injective L (primeCompl_le_nonZeroDivisors_bf P)
    have hdvd : p ∣ r₁ * r₂ := ⟨(s₁ : R) * (s₂ : R), hinj (by rw [hmul', map_mul])⟩
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    rcases hp_prime.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · right
      rw [hb_eq, IsLocalization.AtPrime.isUnit_mk'_iff]
      have hs1 : p * ((s₁ : R) * (s₂ : R)) = p * (q * r₂) := by
        apply hinj
        rw [← hmul', hq]
        simp only [map_mul]
        ac_rfl
      have hsr : (s₁ : R) * (s₂ : R) = q * r₂ := mul_left_cancel₀ hp.ne_zero hs1
      intro hr₂P
      exact hs₁₂ (hsr ▸ P.mul_mem_left q hr₂P)
    · left
      rw [ha_eq, IsLocalization.AtPrime.isUnit_mk'_iff]
      have hs1 : p * ((s₁ : R) * (s₂ : R)) = p * (r₁ * q) := by
        apply hinj
        rw [← hmul', hq]
        simp only [map_mul]
        ac_rfl
      have hsr : (s₁ : R) * (s₂ : R) = r₁ * q := mul_left_cancel₀ hp.ne_zero hs1
      intro hr₁P
      exact hs₁₂ (hsr ▸ P.mul_mem_right q hr₁P)

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- On an integral curve `C` in `ℙ²_k`, a global regular section of `j.lineMap ((O2 k)^d)`
that is a non-unit at every point of `V = j ⁻¹ᵁ relChart i` (with `genericPoint C ∈ V`)
must vanish identically. -/
private lemma curve_section_eq_zero_of_nonUnit_on_chart {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C]
    [CompactSpace C] (j : C ⟶ P2 k) (i : Fin 3) (d : ℕ) {s : (P2 k).Raw}
    (hs_reg : ((O2 k) ^ d).Reg s) (hgenV : j (genericPoint C) ∈ PSpace.relChart (Sp k) i)
    (hnu_all : ∀ y : C, ¬ IsUnit (s (j y))) :
    j.rawMap s = 0 := by
  classical
  let sC : C.Raw := j.rawMap s
  let LC : C.Line := j.lineMap ((O2 k) ^ d)
  have hsC_reg : LC.Reg sC := hs_reg.pull j
  let V : C.Opens := j ⁻¹ᵁ PSpace.relChart (Sp k) i
  have hgenV' : genericPoint C ∈ V := hgenV
  let uC : C.Raw := fun y => j.mapOs y (PSpace.relX (Sp k) i (j y)) ^ d
  have huC_unit : ∀ y ∈ V, IsUnit (uC y) := fun y hy => by
    dsimp only [uC]
    rw [← map_pow]
    exact (((PSpace.isUnit_relX (Sp k) i (j y)).mpr hy).pow d).map (j.mapOs y)
  let t : C.Raw := fun y => if hy : y ∈ V then (huC_unit y hy).unit⁻¹.val * sC y else 0
  have hsC_eq_t : ∀ y (hy : y ∈ V), sC y = uC y * t y := fun y hy => by
    simp only [t, hy, ↓reduceDIte, ← mul_assoc]
    have h1 : uC y * (huC_unit y hy).unit⁻¹.val = 1 := (huC_unit y hy).unit.mul_inv
    rw [h1, one_mul]
  have ht_reg : C.RegOn (V : Set C) t := by
    intro y hy
    have h1 : LC.RegAt y (uC * t) := by
      refine (hsC_reg y).congr ?_
      filter_upwards [V.isOpen.mem_nhds hy] with z hz
      exact hsC_eq_t z hz
    have h2 : LC.RegAt y uC := by
      have hregX : ((O2 k) ^ d).Reg (fun z => PSpace.relX (Sp k) i z ^ d) :=
        (PSpace.reg_relX (Sp k) i).pow d
      refine ((hregX.pull j) y).congr (Eventually.of_forall fun z => ?_)
      dsimp only [uC, Scheme.Hom.rawMap_apply]
      rw [map_pow]
    have hV_nhds : ∀ᶠ z in nhds y, z ∈ V := V.isOpen.mem_nhds hy
    have h3 : (1 : C.Line).RegAt y t :=
      LineBundle.RegAt.div h2
        (hV_nhds.mono fun z hz => (huC_unit z hz).mem_nonZeroDivisors)
        (by rw [mul_one]; exact h1)
    exact C.regAt_𝒪.mp h3
  obtain ⟨tV, htV⟩ := ht_reg.exists_section
  have ht_zero_gen : t (genericPoint C) = 0 := by
    by_contra ht_ne0
    obtain ⟨_, ⟨(W : C.Opens), hW_aff, rfl⟩, hgenW, hWV⟩ :=
      (AlgebraicGeometry.Scheme.isBasis_affineOpens (X := C)).exists_subset_of_mem_open hgenV' V.isOpen
    have : Nonempty W := ⟨⟨genericPoint C, hgenW⟩⟩
    have : IsDomain Γ(C, W) := inferInstance
    let RW := Γ(C, W)
    let tW : RW := C.presheaf.map (homOfLE hWV).op tV
    have htW_ne0 : tW ≠ 0 := by
      intro h0
      have hgen_eq : t (genericPoint C) = C.germOs W (genericPoint C) hgenW tW :=
        ((C.germOs_res (homOfLE hWV) (genericPoint C) hgenW tV).trans
          (htV (genericPoint C) (hWV hgenW))).symm
      rw [hgen_eq, h0, map_zero] at ht_ne0
      exact ht_ne0 rfl
    have hW_aff' : IsAffineOpen W := hW_aff
    have : IsOpenImmersion hW_aff'.fromSpec := inferInstance
    let P₀ : Sp ↑RW := ⟨⊥, inferInstance⟩
    let P₀' : PrimeSpectrum ↑RW := ⟨⊥, inferInstance⟩
    let y : C := hW_aff'.fromSpec P₀
    have hyW : y ∈ W := by rw [← hW_aff'.opensRange_fromSpec]; exact ⟨P₀, rfl⟩
    have hyV : y ∈ V := hWV hyW
    have hy_gen : y = genericPoint C := by
      have hcl_P₀ : closure ({P₀} : Set (Sp ↑RW)) = Set.univ := by
        change closure ({P₀'} : Set (PrimeSpectrum ↑RW)) = Set.univ
        rw [PrimeSpectrum.closure_singleton (R := ↑RW) P₀']
        ext Q; simp [P₀']
      have hpre_y : hW_aff'.fromSpec ⁻¹' ({y} : Set C) = ({P₀} : Set (Sp ↑RW)) := by
        have hy_eq : ({y} : Set C) = hW_aff'.fromSpec '' ({P₀} : Set (Sp ↑RW)) := by
          ext z; simp [y]
        rw [hy_eq]
        exact Set.preimage_image_eq {P₀} hW_aff'.fromSpec.injective
      have hcl_pre := IsOpenMap.preimage_closure_eq_closure_preimage
        hW_aff'.fromSpec.isOpenEmbedding.isOpenMap hW_aff'.fromSpec.continuous ({y} : Set C)
      rw [hpre_y, hcl_P₀] at hcl_pre
      have hgenW' : genericPoint C ∈ hW_aff'.fromSpec.opensRange := by
        rw [hW_aff'.opensRange_fromSpec]; exact hgenW
      obtain ⟨Q, hQ⟩ := hgenW'
      have hQcl : Q ∈ hW_aff'.fromSpec ⁻¹' closure ({y} : Set C) := by
        rw [hcl_pre]; trivial
      have hsp1 : y ⤳ genericPoint C :=
        (specializes_iff_mem_closure (x := y) (y := genericPoint C)).mpr (by rw [← hQ]; exact hQcl)
      have hsp2 : genericPoint C ⤳ y :=
        (specializes_iff_mem_closure (x := genericPoint C) (y := y)).mpr
          ((genericPoint_spec C).symm ▸ Set.mem_univ y)
      exact (Specializes.antisymm hsp1 hsp2).eq
    have hgerm_eq : C.germOs W y hyW tW = t y :=
      (C.germOs_res (homOfLE hWV) y hyW tV).trans (htV y hyV)
    have : IsLocalization.AtPrime ((Sp ↑RW).Os P₀) P₀.asIdeal := Sp.isLocalization_ptOs P₀
    have hu_loc : IsUnit (algebraMap (↑RW) ((Sp ↑RW).Os P₀) tW) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff ((Sp ↑RW).Os P₀) P₀.asIdeal tW).mpr htW_ne0
    let φ : C.Os y →+* (Sp ↑RW).Os P₀ := hW_aff'.fromSpec.mapOs P₀
    have hpreW : hW_aff'.fromSpec ⁻¹ᵁ W = ⊤ := top_le_iff.mp fun Q _ => by
      have hQ : hW_aff'.fromSpec Q ∈ Set.range hW_aff'.fromSpec := ⟨Q, rfl⟩
      rwa [IsAffineOpen.range_fromSpec hW_aff'] at hQ
    have hφ_eq : φ (C.germOs W y hyW tW) = algebraMap (↑RW) ((Sp ↑RW).Os P₀) tW := by
      dsimp only [φ]
      rw [Scheme.Hom.mapOs_germOs, hW_aff'.fromSpec_app_self, ConcreteCategory.comp_apply]
      have hres := (Sp ↑RW).germOs_res (eqToHom hpreW) P₀ hyW ((Scheme.ΓSpecIso Γ(C, W)).inv tW)
      change ((Sp ↑RW).germOs (hW_aff'.fromSpec ⁻¹ᵁ W) P₀ hyW)
        (((Sp ↑RW).presheaf.map (eqToHom hpreW).op).hom ((Scheme.ΓSpecIso Γ(C, W)).inv tW)) = _
      rw [hres]
      change ((Sp ↑RW).germOs ⊤ P₀ trivial) (Sp.global tW) = algebraMap (↑RW) ((Sp ↑RW).Os P₀) tW
      rw [← Sp.raw_eq_germ tW P₀]
      rfl
    let e := RingEquiv.ofBijective φ (hW_aff'.fromSpec.bijective_mapOs P₀)
    have hu_germ : IsUnit (C.germOs W y hyW tW) := by
      have hu_e : IsUnit (e (C.germOs W y hyW tW)) := by
        change IsUnit (φ (C.germOs W y hyW tW))
        rw [hφ_eq]; exact hu_loc
      obtain ⟨u, hu⟩ := hu_e
      refine ⟨Units.map e.symm.toRingHom.toMonoidHom u, e.injective ?_⟩
      change e (e.symm u.val) = e (C.germOs W y hyW tW)
      rw [e.apply_symm_apply]; exact hu
    have hu_ty : IsUnit (t y) := hgerm_eq ▸ hu_germ
    have hu_sC : IsUnit (sC y) := hsC_eq_t y hyV ▸ (huC_unit y hyV).mul hu_ty
    rw [hy_gen] at hu_sC
    exact hnu_all (genericPoint C) (by simpa [sC] using hu_sC)
  have hsC_gen : sC (genericPoint C) = 0 := by
    rw [hsC_eq_t (genericPoint C) hgenV', ht_zero_gen, mul_zero]
  have hsec_sC := LC.reg_sections (LC.sectionOfReg sC hsC_reg)
  have hsec_0 := LC.reg_sections (LC.sectionOfReg 0 LC.reg_zero)
  have hsec_eq : LC.sectionOfReg sC hsC_reg = LC.sectionOfReg 0 LC.reg_zero := by
    refine Sheets.Hom.ext (funext fun z => funext fun _ => C.toFn_injective z ?_)
    rw [(hsec_sC z).toFn, (hsec_0 z).toFn]
    have hat : C.atGen (fun y => (LC.sectionOfReg sC hsC_reg).app y ()) =
        C.atGen (fun y => (LC.sectionOfReg 0 LC.reg_zero).app y ()) := by
      simp only [LC.sectionOfReg_apply]
      change C.atGen (fun y => sC y) = C.atGen (fun y => (0 : C.Raw) y)
      rw [Scheme.atGen_apply, Scheme.atGen_apply, hsC_gen, Pi.zero_apply]
    change LC.coeff z * C.atGen (fun y => sC y) =
      LC.coeff z * C.atGen (fun y => (0 : C.Raw) y)
    rw [show C.atGen (fun y => sC y) = C.atGen (fun y => (0 : C.Raw) y) from hat]
  funext z
  have h := congrArg (fun m : LC.toMod.Sections => m.app z ()) hsec_eq
  simpa only [LC.sectionOfReg_apply, Pi.zero_apply] using h

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- Chart-level unit criterion on `ℙ²_k`: at any point `y` of chart `U_j`,
`poly G (planeChartHom j y)` is a unit iff `dehomPlane j G ∉ y.asIdeal`. -/
private lemma planeChartHom_unit_iff_bf (j : Fin 3) {m : ℕ} {G : MvPolynomial (Fin 3) k}
    (hG : G.IsHomogeneous m) (y : Sp (MvPolynomial {l : Fin 3 // l ≠ j} k)) :
    IsUnit (PSpace.poly (R := k) (ι := Fin 3) G (planeChartHom (k := k) j y)) ↔
      dehomPlane (k := k) j G ∉ y.asIdeal := by
  let R_j := MvPolynomial {l : Fin 3 // l ≠ j} k
  let Φ_j := planeChartHom (k := k) j
  have hyU : Φ_j y ∈ PSpace.relChart (Sp k) j := planeChartHom_opensRange (k := k) j ▸ Set.mem_range_self y
  have hpe := PSpace.poly_eq j hG (Φ_j y) hyU
  have hX_unit : IsUnit (PSpace.relX (Sp k) j (Φ_j y)) := (PSpace.isUnit_relX ..).mpr hyU
  rw [hpe, IsUnit.mul_iff, chartPoly_eq_relChartSpecEquiv_dehomPlane]
  let e := RingEquiv.ofBijective (Φ_j.mapOs y) (Φ_j.bijective_mapOs y)
  have h1 : IsUnit ((P2 k).germOs (PSpace.relChart (Sp k) j) (Φ_j y) hyU
      (PSpace.relChartSpecEquiv (CommRingCat.of k) j (dehomPlane (k := k) j G))) ↔
      IsUnit (algebraMap R_j ((Sp R_j).Os y) (dehomPlane (k := k) j G)) := by
    rw [← planeChartHom_mapOs_relChartSpecEquiv j (dehomPlane (k := k) j G) y]
    constructor
    · intro hu; exact hu.map e.toRingHom
    · rintro ⟨u, hu⟩
      refine ⟨Units.map e.symm.toRingHom.toMonoidHom u, e.injective ?_⟩
      change e (e.symm u.val) = e ((P2 k).germOs (PSpace.relChart (Sp k) j) (Φ_j y) hyU
        (PSpace.relChartSpecEquiv (CommRingCat.of k) j (dehomPlane (k := k) j G)))
      rw [e.apply_symm_apply]; exact hu
  have hloc : IsUnit (algebraMap R_j ((Sp R_j).Os y) (dehomPlane (k := k) j G)) ↔
      dehomPlane (k := k) j G ∉ y.asIdeal :=
    IsLocalization.AtPrime.isUnit_to_map_iff ((Sp R_j).Os y) y.asIdeal _
  simp only [hX_unit.pow _, true_and, h1, hloc]

set_option maxHeartbeats 1200000 in
omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
private lemma planeChartHom_primeHeight_one_of_scheme_height_one (j : Fin 3)
    (w_j : Sp (MvPolynomial {l : Fin 3 // l ≠ j} k))
    (hw_j : Order.height (planeChartHom (k := k) j w_j) = 1) :
    w_j.asIdeal.height = 1 := by
  classical
  let R_j := MvPolynomial {l : Fin 3 // l ≠ j} k
  let Φ_j := planeChartHom (k := k) j
  have hΦ_lt : ∀ {a b : Sp R_j}, a < b → Φ_j a < Φ_j b := fun {a b} hab => by
    have h1 : b ⤳ a ∧ ¬ a ⤳ b := by
      rw [← Scheme.le_iff_specializes, ← Scheme.le_iff_specializes]
      exact lt_iff_le_not_ge.mp hab
    refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr (h1.1.map Φ_j.continuous), fun hle => ?_⟩
    exact h1.2 (Φ_j.isOpenEmbedding.isEmbedding.specializes_iff.mp (Scheme.le_iff_specializes.mp hle))
  have hΦ_ht_ge : ∀ (z : Sp R_j) (c : LTSeries (P2 k)), c.last ≤ Φ_j z → (c.length : WithTop ℕ) ≤ Order.height (Φ_j z) :=
    fun z c hle => le_iSup₂_of_le c hle le_rfl
  let η_j : Sp R_j := ⟨⊥, inferInstance⟩
  have hΦ_gen : Φ_j η_j = genericPoint (P2 k) := by
    have hopen : IsOpen (Φ_j.opensRange : Set (P2 k)) := Φ_j.isOpenEmbedding.isOpen_range
    have hne : (Φ_j.opensRange : Set (P2 k)).Nonempty := ⟨Φ_j η_j, Set.mem_range_self η_j⟩
    have hmem : genericPoint (P2 k) ∈ (Φ_j.opensRange : Set (P2 k)) := by
      by_contra hnot
      have hsub : closure ({genericPoint (P2 k)} : Set (P2 k)) ⊆ (Φ_j.opensRange : Set (P2 k))ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr hnot) hopen.isClosed_compl
      rw [genericPoint_spec] at hsub
      exact (hsub (Set.mem_univ (Φ_j η_j))) (Set.mem_range_self η_j)
    obtain ⟨z, hz⟩ : genericPoint (P2 k) ∈ Set.range Φ_j := hmem
    have hsp : Φ_j z ⤳ Φ_j η_j := by
      rw [hz]; exact (genericPoint_spec (P2 k)).specializes (Set.mem_univ (Φ_j η_j))
    have hsp' : z ⤳ η_j := Φ_j.isOpenEmbedding.isEmbedding.specializes_iff.mp hsp
    have hηz : η_j ⤳ z := (PrimeSpectrum.le_iff_specializes η_j z).mp bot_le
    have hz' : η_j = z := (Specializes.antisymm hsp' hηz).eq.symm
    exact (congrArg Φ_j hz').trans hz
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
      · left; exact (isUnit_of_totalDegree_eq_zero_bf ha0 ha).1
      · right; exact (isUnit_of_totalDegree_eq_zero_bf hb0 hb).1
  have hX0_prime : Prime (MvPolynomial.X (R := k) l₀) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hX0_irr
  let P₁ : Ideal R_j := Ideal.span {MvPolynomial.X (R := k) l₀}
  have hP₁_prime : P₁.IsPrime := (Ideal.span_singleton_prime hX0_irr.ne_zero).mpr hX0_prime
  let ev : R_j →+* k := MvPolynomial.eval₂Hom (RingHom.id k) (fun _ => 0)
  have hev_C : ∀ c : k, ev (MvPolynomial.C c) = c := fun c => by
    change MvPolynomial.eval₂ (RingHom.id k) (fun _ => 0) (MvPolynomial.C c) = c
    exact MvPolynomial.eval₂_C _ _ _
  have hev_X : ∀ l : {l : Fin 3 // l ≠ j}, ev (MvPolynomial.X l) = 0 := fun l => by
    change MvPolynomial.eval₂ (RingHom.id k) (fun _ => 0) (MvPolynomial.X l) = 0
    exact MvPolynomial.eval₂_X _ _ _
  have hev_surj : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, hev_C c⟩
  have hP₂_max : (RingHom.ker ev).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (RingHom.quotientKerEquivOfSurjective hev_surj).toMulEquiv.isField (Field.toIsField k)
  have hP₂_prime : (RingHom.ker ev).IsPrime := hP₂_max.isPrime
  let p₀ : Sp R_j := η_j
  let p₁ : Sp R_j := ⟨P₁, hP₁_prime⟩
  let p₂ : Sp R_j := ⟨RingHom.ker ev, hP₂_prime⟩
  have hp₁₀ : p₁ < p₀ := by
    rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    have hηp1 : η_j ⤳ p₁ := (PrimeSpectrum.le_iff_specializes η_j p₁).mp bot_le
    refine ⟨hηp1, fun hsp => ?_⟩
    have heq : η_j = p₁ := (Specializes.antisymm hsp hηp1).eq.symm
    have hmem : MvPolynomial.X (R := k) l₀ ∈ η_j.asIdeal := by
      rw [heq]; exact Ideal.subset_span (Set.mem_singleton (MvPolynomial.X (R := k) l₀))
    exact MvPolynomial.X_ne_zero l₀ (Ideal.mem_bot.mp hmem)
  have hp₂₁ : p₂ < p₁ := by
    rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    have hP₁_le : P₁ ≤ RingHom.ker ev := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hev_X]
    have hsp12 : p₁ ⤳ p₂ := (PrimeSpectrum.le_iff_specializes p₁ p₂).mp
      ((PrimeSpectrum.asIdeal_le_asIdeal p₁ p₂).mp hP₁_le)
    refine ⟨hsp12, fun hsp => ?_⟩
    have hP₂_le : RingHom.ker ev ≤ P₁ :=
      (PrimeSpectrum.asIdeal_le_asIdeal p₂ p₁).mpr
        ((PrimeSpectrum.le_iff_specializes p₂ p₁).mpr hsp)
    have hX1_mem : MvPolynomial.X (R := k) l₁ ∈ P₁ :=
      hP₂_le (RingHom.mem_ker.mpr (hev_X l₁))
    rw [Ideal.mem_span_singleton] at hX1_mem
    obtain ⟨q, hq⟩ := hX1_mem
    have hc := congrArg (fun g : MvPolynomial {l : Fin 3 // l ≠ j} k => g.coeff (Finsupp.single l₁ 1)) hq
    have hL : (MvPolynomial.X (R := k) l₁).coeff (Finsupp.single l₁ 1) = 1 := by simp
    have hR : (MvPolynomial.X (R := k) l₀ * q).coeff (Finsupp.single l₁ 1) = 0 := by
      have hmul := MvPolynomial.coeff_mul (MvPolynomial.X (R := k) l₀) q (Finsupp.single l₁ 1)
      have hsum0 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single l₁ 1),
          (MvPolynomial.X (R := k) l₀).coeff x.1 * q.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun ⟨s, t⟩ hst => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hst
        have hne : Finsupp.single l₀ 1 ≠ s := by
          intro heq
          have h3' : Finsupp.single l₀ 1 l₀ = s l₀ := congrArg (fun f : {l : Fin 3 // l ≠ j} →₀ ℕ => f l₀) heq
          have h4' : s l₀ + t l₀ = Finsupp.single l₁ 1 l₀ := congrArg (fun f : {l : Fin 3 // l ≠ j} →₀ ℕ => f l₀) hst
          simp [hl₀₁] at h3' h4'; omega
        exact mul_eq_zero_of_left (by simp [MvPolynomial.coeff, MvPolynomial.X, MvPolynomial.monomial, hne.symm]) _
      exact hmul.trans hsum0
    change (MvPolynomial.X (R := k) l₁).coeff (Finsupp.single l₁ 1) =
      (MvPolynomial.X (R := k) l₀ * q).coeff (Finsupp.single l₁ 1) at hc
    rw [hL, hR] at hc
    exact one_ne_zero hc
  have hw_ne_bot : w_j.asIdeal ≠ ⊥ := by
    intro hbot
    have hw_eq : w_j = η_j := PrimeSpectrum.ext hbot
    let c : LTSeries (P2 k) :=
      { length := 2
        toFun := ![Φ_j p₂, Φ_j p₁, Φ_j p₀]
        step := fun i => by
          fin_cases i
          · exact Set.mem_ofPred_eq.mpr (hΦ_lt hp₂₁)
          · exact Set.mem_ofPred_eq.mpr (hΦ_lt hp₁₀) }
    have h2le : (2 : WithTop ℕ) ≤ Order.height (Φ_j w_j) :=
      hΦ_ht_ge w_j c (by rw [hw_eq]; change Φ_j p₀ ≤ Φ_j p₀; exact le_rfl)
    rw [hw_j] at h2le
    exact not_le_of_gt (by decide : (1 : WithTop ℕ) < 2) h2le
  have hge1 : 1 ≤ w_j.asIdeal.height := by
    let w_j' : PrimeSpectrum R_j := w_j
    have h0w : (⟨⊥, inferInstance⟩ : PrimeSpectrum R_j) < w_j' :=
      lt_of_le_of_ne bot_le (fun h => hw_ne_bot (congrArg PrimeSpectrum.asIdeal h).symm)
    let c : LTSeries (PrimeSpectrum R_j) :=
      { length := 1
        toFun := ![⟨⊥, inferInstance⟩, w_j']
        step := fun i => by
          fin_cases i
          exact Set.mem_ofPred_eq.mpr h0w }
    have hht : (1 : WithTop ℕ) ≤ Order.height w_j' :=
      le_iSup₂_of_le c (show c.last ≤ w_j' from le_rfl) (by change (1 : WithTop ℕ) ≤ (1 : ℕ); exact le_rfl)
    have heq_ht : (w_j'.asIdeal.height : WithTop ℕ) = Order.height w_j' :=
      PrimeSpectrum.height_eq_orderHeight w_j'
    rw [← heq_ht] at hht
    exact_mod_cast hht
  let toSp (x : PrimeSpectrum R_j) : Sp R_j := x
  have hPS_to_Sp_lt : ∀ {a b : PrimeSpectrum R_j}, a < b → toSp b < toSp a := fun {a b} hab => by
    have h1 : toSp a ⤳ toSp b := (PrimeSpectrum.le_iff_specializes a b).mp hab.le
    have h2 : ¬ (toSp b ⤳ toSp a) := fun hsp =>
      hab.ne (le_antisymm hab.le ((PrimeSpectrum.le_iff_specializes b a).mpr hsp))
    exact lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr h1, fun h => h2 (Scheme.le_iff_specializes.mp h)⟩
  have hlts_le_dim : ∀ c : LTSeries (P2 k), c.length ≤ 2 := fun c => by
    let Z : Fin (c.length + 1) → IrreducibleCloseds (P2 k) := fun i =>
      ⟨closure ({c.toFun i} : Set (P2 k)), isIrreducible_singleton.closure, isClosed_closure⟩
    have hZ_lt : ∀ i : Fin c.length, Z i.castSucc < Z i.succ := fun i => by
      have hstep : c.toFun i.castSucc < c.toFun i.succ := Set.mem_ofPred_eq.mp (c.step i)
      have hsp : c.toFun i.succ ⤳ c.toFun i.castSucc ∧ ¬ c.toFun i.castSucc ⤳ c.toFun i.succ := by
        rw [← Scheme.le_iff_specializes, ← Scheme.le_iff_specializes]
        exact lt_iff_le_not_ge.mp hstep
      have hsub : closure ({c.toFun i.castSucc} : Set (P2 k)) ⊆ closure ({c.toFun i.succ} : Set (P2 k)) :=
        closure_minimal (Set.singleton_subset_iff.mpr hsp.1.mem_closure) isClosed_closure
      have hne : closure ({c.toFun i.castSucc} : Set (P2 k)) ≠ closure ({c.toFun i.succ} : Set (P2 k)) := by
        intro heq
        have hmem : c.toFun i.succ ∈ closure ({c.toFun i.castSucc} : Set (P2 k)) := by
          rw [heq]; exact subset_closure rfl
        exact hsp.2 ((specializes_iff_mem_closure (x := c.toFun i.castSucc) (y := c.toFun i.succ)).mpr hmem)
      exact lt_of_le_of_ne hsub (fun h => hne (congrArg SetLike.coe h))
    have hdim_le : ((c.length : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim (P2 k) := by
      unfold topologicalKrullDim
      exact le_iSup (f := fun p : LTSeries (IrreducibleCloseds (P2 k)) => ((p.length : ℕ∞) : WithBot ℕ∞))
        ⟨c.length, Z, fun i => Set.mem_ofPred_eq.mpr (hZ_lt i)⟩
    rw [plane2_dim] at hdim_le
    have h1 : (c.length : ℕ∞) ≤ (2 : ℕ∞) := by simpa using WithBot.coe_le_coe.mp hdim_le
    exact (Nat.cast_le (α := ℕ∞)).mp h1
  have hle1 : w_j.asIdeal.height ≤ 1 := by
    by_contra hgt
    push Not at hgt
    let w_j' : PrimeSpectrum R_j := w_j
    have hgt' : (1 : WithTop ℕ) < Order.height w_j' := by
      have heq_ht : (w_j'.asIdeal.height : WithTop ℕ) = Order.height w_j' :=
        PrimeSpectrum.height_eq_orderHeight w_j'
      rw [← heq_ht]
      change (1 : WithTop ℕ) < (w_j.asIdeal.height : WithTop ℕ)
      exact_mod_cast hgt
    have hex : ∃ c : LTSeries (PrimeSpectrum R_j), ∃ (_ : c.last ≤ w_j'), (1 : WithTop ℕ) < (c.length : WithTop ℕ) := by
      by_contra hall; push Not at hall
      exact not_lt_of_ge (iSup₂_le hall) hgt'
    obtain ⟨c, hc_le, hc_len⟩ := hex
    have hc_len' : (2 : ℕ) ≤ c.length := by
      have : (1 : ℕ) < c.length := by exact_mod_cast hc_len
      omega
    have hc0_bot : c.toFun ⟨0, by omega⟩ = ⟨⊥, inferInstance⟩ := by
      by_contra hne
      have h0 : c.toFun ⟨0, by omega⟩ < c.toFun ⟨1, by omega⟩ := Set.mem_ofPred_eq.mp (c.step ⟨0, by omega⟩)
      have hc1_w : c.toFun ⟨1, by omega⟩ < w_j' := by
        refine lt_of_le_of_ne ((c.monotone (show (⟨1, by omega⟩ : Fin (c.length + 1)) ≤ Fin.last c.length from by
          change (1 : ℕ) ≤ c.length; omega)).trans hc_le) (fun heq => ?_)
        have h2le : c.toFun ⟨2, by omega⟩ ≤ c.toFun ⟨1, by omega⟩ :=
          ((c.monotone (show (⟨2, by omega⟩ : Fin (c.length + 1)) ≤ Fin.last c.length from by
            change (2 : ℕ) ≤ c.length; omega)).trans hc_le).trans heq.symm.le
        have h12 : c.toFun ⟨1, by omega⟩ < c.toFun ⟨2, by omega⟩ := Set.mem_ofPred_eq.mp (c.step ⟨1, by omega⟩)
        exact h12.ne (le_antisymm h12.le h2le)
      let cP : LTSeries (P2 k) :=
        { length := 3
          toFun := ![Φ_j w_j, Φ_j (c.toFun ⟨1, by omega⟩), Φ_j (c.toFun ⟨0, by omega⟩), Φ_j η_j]
          step := fun i => by
            fin_cases i
            · exact Set.mem_ofPred_eq.mpr (hΦ_lt (hPS_to_Sp_lt hc1_w))
            · exact Set.mem_ofPred_eq.mpr (hΦ_lt (hPS_to_Sp_lt h0))
            · exact Set.mem_ofPred_eq.mpr (hΦ_lt (hPS_to_Sp_lt (lt_of_le_of_ne (bot_le (a := c.toFun ⟨0, by omega⟩)) (fun h => hne h.symm)))) }
      have h3le : (3 : WithTop ℕ) ≤ Order.height (Φ_j η_j) :=
        hΦ_ht_ge η_j cP (by have hlast : cP.last = Φ_j η_j := rfl; rw [hlast, hΦ_gen])
      have hlen3 : cP.length ≤ 2 := hlts_le_dim cP
      have hlen3' : cP.length = 3 := rfl
      omega
    by_cases hwm : w_j.asIdeal.IsMaximal
    · have hex1 : ∃ c₁ : LTSeries (P2 k), ∃ (_ : c₁.last ≤ Φ_j w_j), (1 : WithTop ℕ) ≤ (c₁.length : WithTop ℕ) := by
        by_contra hall; push Not at hall
        have h0' : Order.height (Φ_j w_j) ≤ (0 : WithTop ℕ) := iSup₂_le fun c₁ hc₁ => by
          have hlt := hall c₁ hc₁
          change (c₁.length : WithTop ℕ) < 1 at hlt
          have h0n : c₁.length = 0 := by
            cases hc : c₁.length with
            | zero => rfl
            | succ n =>
              rw [hc] at hlt
              have h2 : n + 1 < 1 := by exact_mod_cast hlt
              omega
          rw [h0n]; exact le_rfl
        rw [hw_j] at h0'
        exact not_le_of_gt (by decide : (0 : WithTop ℕ) < 1) h0'
      obtain ⟨c₁, hc₁_le, hc₁_len⟩ := hex1
      have hlen1 : 1 ≤ c₁.length := by exact_mod_cast hc₁_len
      have hstep0 : c₁.toFun ⟨0, by omega⟩ < c₁.toFun ⟨1, by omega⟩ := Set.mem_ofPred_eq.mp (c₁.step ⟨0, by omega⟩)
      have hc1w : c₁.toFun ⟨1, by omega⟩ ≤ Φ_j w_j :=
        (c₁.monotone (show (⟨1, by omega⟩ : Fin (c₁.length + 1)) ≤ Fin.last c₁.length from by
          change (1 : ℕ) ≤ c₁.length; omega)).trans hc₁_le
      have hcl_w : IsClosed ({Φ_j w_j} : Set (P2 k)) := by
        let : Field (R_j ⧸ w_j.asIdeal) := ((Ideal.Quotient.maximal_ideal_iff_isField_quotient w_j.asIdeal).mp hwm).toField
        let : Algebra k (R_j ⧸ w_j.asIdeal) := Ideal.Quotient.algebra k
        have : Algebra.FiniteType k (R_j ⧸ w_j.asIdeal) :=
          Algebra.FiniteType.of_surjective (f := Ideal.Quotient.mkₐ k w_j.asIdeal) (fun y => let ⟨r, hr⟩ := Ideal.Quotient.mk_surjective y; ⟨r, hr⟩)
        have hfin_quot : Module.Finite k (R_j ⧸ w_j.asIdeal) :=
          finite_of_finite_type_of_isJacobsonRing k (R_j ⧸ w_j.asIdeal)
        let e₁ : (P2 k).residueField (Φ_j w_j) ≃+* (Sp R_j).residueField w_j :=
          (asIso (Φ_j.residueFieldMap w_j)).commRingCatIsoToRingEquiv
        let e₂' : (R_j ⧸ w_j.asIdeal) ≃+* (w_j.asIdeal.ResidueField) :=
          RingEquiv.ofBijective (algebraMap (R_j ⧸ w_j.asIdeal) (w_j.asIdeal.ResidueField))
            (Ideal.bijective_algebraMap_quotient_residueField w_j.asIdeal)
        let e₂ : (Sp R_j).residueField w_j ≃+* (R_j ⧸ w_j.asIdeal) :=
          ((Scheme.Spec.residueFieldIso (CommRingCat.of R_j) w_j).commRingCatIsoToRingEquiv).trans e₂'.symm
        let e_k_hom : k →+* (Sp k).residueField (π2 k (Φ_j w_j)) :=
          ((Scheme.ΓSpecIso (CommRingCat.of ((Sp k).residueField (π2 k (Φ_j w_j))))).hom.hom).comp
            ((((Sp k).fromSpecResidueField (π2 k (Φ_j w_j))).appTop.hom).comp
              (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
        have he_k_surj : Function.Surjective e_k_hom := by
          intro y
          let I := (π2 k (Φ_j w_j)).asIdeal
          let e_bot : k ≃+* k ⧸ (⊥ : Ideal k) := (RingEquiv.quotientBot k).symm
          have hI_bot : I = ⊥ := Ideal.eq_bot_of_prime I
          let e_eq : k ⧸ (⊥ : Ideal k) ≃+* k ⧸ I :=
            Ideal.quotientEquiv (⊥ : Ideal k) I (RingEquiv.refl k)
              (by rw [hI_bot]; exact (Ideal.map_bot (f := (RingEquiv.refl k).toRingHom)).symm)
          let e_res : k ⧸ I ≃+* I.ResidueField :=
            RingEquiv.ofBijective (algebraMap (k ⧸ I) I.ResidueField)
              (Ideal.bijective_algebraMap_quotient_residueField I)
          let e_I : k ≃+* I.ResidueField := (e_bot.trans e_eq).trans e_res
          refine ⟨e_I.symm ((Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom.hom y), ?_⟩
          apply (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).commRingCatIsoToRingEquiv.injective
          change (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom.hom (e_k_hom _) =
            (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom.hom y
          set a : k := e_I.symm ((Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom.hom y)
          have ha : algebraMap k I.ResidueField a =
              (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom.hom y := by
            change e_I a = _; exact e_I.apply_symm_apply _
          have hcomp_id : Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom ≫
              (Sp k).fromSpecResidueField (π2 k (Φ_j w_j)) =
              Spec.map (CommRingCat.ofHom (algebraMap k I.ResidueField)) := by
            rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (R := CommRingCat.of k) (π2 k (Φ_j w_j)),
              ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
          have hstep := congrArg (fun m => m.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)) hcomp_id
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hstep
          have hnat_alg := ConcreteCategory.congr_hom
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k I.ResidueField))) a
          rw [CommRingCat.comp_apply] at hnat_alg
          have hnat_hom : (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of ((Sp k).residueField (π2 k (Φ_j w_j))))).inv (e_k_hom a)) =
              (Scheme.ΓSpecIso (CommRingCat.of I.ResidueField)).inv
                ((Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom.hom (e_k_hom a)) :=
            (ConcreteCategory.congr_hom
              (Scheme.ΓSpecIso_inv_naturality (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom)
              (e_k_hom a)).symm
          apply (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).commRingCatIsoToRingEquiv.symm.injective
          change (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).inv.hom
              ((Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom.hom (e_k_hom a)) =
            (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).inv.hom
              ((Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom.hom y)
          rw [← ha]
          have hek_inv : (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).residueField (π2 k (Φ_j w_j))))).inv (e_k_hom a) =
              ((Sp k).fromSpecResidueField (π2 k (Φ_j w_j))).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a) :=
            (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).residueField (π2 k (Φ_j w_j))))).hom_inv_id_apply _
          have hmap_eq : (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of ((Sp k).residueField (π2 k (Φ_j w_j))))).inv (e_k_hom a)) =
              (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom).appTop
                (((Sp k).fromSpecResidueField (π2 k (Φ_j w_j))).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)) :=
            congrArg (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom).appTop hek_inv
          have hcomb_inv : (Scheme.ΓSpecIso (CommRingCat.of I.ResidueField)).commRingCatIsoToRingEquiv.symm
              ((CommRingCat.ofHom (algebraMap k I.ResidueField)) a) =
              (Scheme.ΓSpecIso (CommRingCat.of I.ResidueField)).commRingCatIsoToRingEquiv.symm
                ((Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom.hom (e_k_hom a)) :=
            hnat_alg.trans (hstep.symm.trans (hmap_eq.symm.trans hnat_hom))
          have heq : (CommRingCat.ofHom (algebraMap k I.ResidueField)) a =
              (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).hom.hom (e_k_hom a) :=
            (Scheme.ΓSpecIso (CommRingCat.of I.ResidueField)).commRingCatIsoToRingEquiv.symm.injective hcomb_inv
          exact congrArg (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).inv.hom heq.symm
        let e_k : k ≃+* (Sp k).residueField (π2 k (Φ_j w_j)) :=
          RingEquiv.ofBijective e_k_hom ⟨e_k_hom.injective, he_k_surj⟩
        let φ_k : k →+* (P2 k).residueField (Φ_j w_j) :=
          ((π2 k).residueFieldMap (Φ_j w_j)).hom.comp e_k.toRingHom
        let : Algebra k ((P2 k).residueField (Φ_j w_j)) := φ_k.toAlgebra
        have hcomp_eq : ∀ c : k, e₂ (e₁ (φ_k c)) = Ideal.Quotient.mk w_j.asIdeal (MvPolynomial.C c) := fun c => by
          have hhom_comp : (Φ_j ≫ π2 k).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) =
              Sp.global (MvPolynomial.C c) := by
            have h1 := planeChartHom_appLE_relChartSpecEquiv j (MvPolynomial.C c)
            have hc := Scheme.Hom.appLE_comp_appLE Φ_j (π2 k) ⊤ (PSpace.relChart (Sp k) j) ⊤
              le_top (planeChartHom_preimage j).ge
            have h2 := congrArg (fun φ => φ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) hc.symm
            rw [CommRingCat.comp_apply, Scheme.Hom.appLE_top] at h2
            have h3 : (π2 k).appLE ⊤ (PSpace.relChart (Sp k) j) (by rw [Scheme.Hom.preimage_top]; exact le_top)
                ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) =
                PSpace.relChartSpecEquiv (CommRingCat.of k) j (MvPolynomial.C c) := by
              rw [PSpace.relChartSpecEquiv_C]
            rw [h3, h1] at h2
            exact h2
          have hnat_π : ((P2 k).fromSpecResidueField (Φ_j w_j) ≫ π2 k) =
              Spec.map ((π2 k).residueFieldMap (Φ_j w_j)) ≫ (Sp k).fromSpecResidueField (π2 k (Φ_j w_j)) :=
            (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (π2 k) (Φ_j w_j)).symm
          have hfrom_P2 : ((P2 k).fromSpecResidueField (Φ_j w_j) ≫ π2 k).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) =
              (Scheme.ΓSpecIso (CommRingCat.of ((P2 k).residueField (Φ_j w_j)))).inv (φ_k c) := by
            have h1 := congrArg (fun m => m.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) hnat_π
            rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1
            have hek : (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).residueField (π2 k (Φ_j w_j))))).inv (e_k c) =
                ((Sp k).fromSpecResidueField (π2 k (Φ_j w_j))).appTop
                  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
              change (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).residueField (π2 k (Φ_j w_j))))).inv
                ((Scheme.ΓSpecIso (CommRingCat.of ((Sp k).residueField (π2 k (Φ_j w_j))))).hom _) = _
              exact (Scheme.ΓSpecIso (CommRingCat.of ((Sp k).residueField (π2 k (Φ_j w_j))))).hom_inv_id_apply _
            rw [← hek] at h1
            have hnat_φ := ConcreteCategory.congr_hom
              (Scheme.ΓSpecIso_inv_naturality ((π2 k).residueFieldMap (Φ_j w_j))) (e_k c)
            rw [CommRingCat.comp_apply] at hnat_φ
            exact h1.trans hnat_φ.symm
          let algR : R_j →+* (Sp R_j).residueField w_j :=
            e₂.symm.toRingHom.comp (Ideal.Quotient.mk w_j.asIdeal)
          have hhom_res : (Φ_j.residueFieldMap w_j).hom (φ_k c) = algR (MvPolynomial.C c) := by
            have hnat_R := ConcreteCategory.congr_hom
              (Scheme.ΓSpecIso_inv_naturality (Φ_j.residueFieldMap w_j)) (φ_k c)
            rw [CommRingCat.comp_apply] at hnat_R
            have hnat_C := ConcreteCategory.congr_hom
              (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.C : k →+* R_j))) c
            rw [CommRingCat.comp_apply] at hnat_C
            have hnat_alg := ConcreteCategory.congr_hom
              (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk w_j.asIdeal)))
              (MvPolynomial.C c)
            rw [CommRingCat.comp_apply] at hnat_alg
            have hfrom_algR : ∀ r : R_j,
                ((Sp R_j).fromSpecResidueField w_j).appTop ((Scheme.ΓSpecIso (CommRingCat.of R_j)).inv r) =
                  (Scheme.ΓSpecIso (CommRingCat.of ((Sp R_j).residueField w_j))).inv (algR r) := fun r => by
              have he2_inv : (Scheme.Spec.residueFieldIso (CommRingCat.of R_j) w_j).hom.hom (algR r) =
                  algebraMap R_j w_j.asIdeal.ResidueField r := by
                have h1 : e₂ (algR r) = Ideal.Quotient.mk w_j.asIdeal r := e₂.apply_symm_apply _
                have h2 : e₂' (e₂ (algR r)) = algebraMap R_j w_j.asIdeal.ResidueField r := by
                  rw [h1]; rfl
                exact (e₂'.apply_symm_apply _).symm.trans h2
              have hsp := congrArg (fun m => m.appTop ((Scheme.ΓSpecIso (CommRingCat.of R_j)).inv r))
                (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (R := CommRingCat.of R_j) w_j)
              rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hsp
              have hnat_alg' := ConcreteCategory.congr_hom
                (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R_j w_j.asIdeal.ResidueField))) r
              rw [CommRingCat.comp_apply] at hnat_alg'
              have hnat_e2 : (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R_j) w_j).inv).appTop
                  ((Scheme.ΓSpecIso (CommRingCat.of w_j.asIdeal.ResidueField)).inv
                    (algebraMap R_j w_j.asIdeal.ResidueField r)) =
                  (Scheme.ΓSpecIso (CommRingCat.of ((Sp R_j).residueField w_j))).inv (algR r) := by
                have h := ConcreteCategory.congr_hom
                  (Scheme.ΓSpecIso_inv_naturality (Scheme.Spec.residueFieldIso (CommRingCat.of R_j) w_j).inv)
                  (algebraMap R_j w_j.asIdeal.ResidueField r)
                rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
                have hres : (Scheme.Spec.residueFieldIso (CommRingCat.of R_j) w_j).inv.hom
                    (algebraMap R_j w_j.asIdeal.ResidueField r) = algR r := by
                  apply (Scheme.Spec.residueFieldIso (CommRingCat.of R_j) w_j).commRingCatIsoToRingEquiv.injective
                  change (Scheme.Spec.residueFieldIso (CommRingCat.of R_j) w_j).hom.hom
                      ((Scheme.Spec.residueFieldIso (CommRingCat.of R_j) w_j).inv.hom
                        (algebraMap R_j w_j.asIdeal.ResidueField r)) =
                    (Scheme.Spec.residueFieldIso (CommRingCat.of R_j) w_j).hom.hom (algR r)
                  rw [(Scheme.Spec.residueFieldIso (CommRingCat.of R_j) w_j).inv_hom_id_apply]
                  exact he2_inv.symm
                rw [hres] at h
                exact h.symm
              exact hsp.symm.trans
                ((congrArg (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R_j) w_j).inv).appTop
                  hnat_alg'.symm).trans hnat_e2)
            let πc : Γ(P2 k, ⊤) := (π2 k).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)
            have hπc : Φ_j.appTop πc = Sp.global (MvPolynomial.C c) := by
              dsimp only [πc]
              rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hhom_comp]
            have h1 := congrArg (fun m => m.appTop πc)
              (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField Φ_j w_j)
            rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
              Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hπc] at h1
            have h2 : (Scheme.ΓSpecIso (CommRingCat.of ((Sp R_j).residueField w_j))).inv
                ((Φ_j.residueFieldMap w_j).hom (φ_k c)) =
                (Scheme.ΓSpecIso (CommRingCat.of ((Sp R_j).residueField w_j))).inv (algR (MvPolynomial.C c)) := by
              have hnat_R' : (Scheme.ΓSpecIso (CommRingCat.of ((Sp R_j).residueField w_j))).inv
                  ((Φ_j.residueFieldMap w_j).hom (φ_k c)) =
                  (Spec.map (Φ_j.residueFieldMap w_j)).appTop
                    ((Scheme.ΓSpecIso (CommRingCat.of ((P2 k).residueField (Φ_j w_j)))).inv (φ_k c)) := by
                have h := ConcreteCategory.congr_hom
                  (Scheme.ΓSpecIso_inv_naturality (Φ_j.residueFieldMap w_j)) (φ_k c)
                rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
                exact h
              rw [hnat_R', ← hfrom_P2, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
              change (Spec.map (Φ_j.residueFieldMap w_j)).appTop (((P2 k).fromSpecResidueField (Φ_j w_j)).appTop πc) = _
              rw [h1]
              exact hfrom_algR (MvPolynomial.C c)
            exact (Scheme.ΓSpecIso (CommRingCat.of ((Sp R_j).residueField w_j))).commRingCatIsoToRingEquiv.symm.injective h2
          change e₂ ((Φ_j.residueFieldMap w_j).hom (φ_k c)) = _
          rw [hhom_res]
          change e₂ (e₂.symm (Ideal.Quotient.mk w_j.asIdeal (MvPolynomial.C c))) = _
          exact e₂.apply_symm_apply _
        let lin : (P2 k).residueField (Φ_j w_j) →ₗ[k] (R_j ⧸ w_j.asIdeal) :=
          { toFun := fun x => e₂ (e₁ x)
            map_add' := fun x y => map_add (e₂.toRingHom.comp e₁.toRingHom) x y
            map_smul' := fun c x => by
              simp only [RingHom.id_apply, Algebra.smul_def]
              change e₂ (e₁ (φ_k c * x)) = Ideal.Quotient.mk w_j.asIdeal (MvPolynomial.C c) * e₂ (e₁ x)
              rw [map_mul, map_mul, hcomp_eq c] }
        have hfin_res : Module.Finite k ((P2 k).residueField (Φ_j w_j)) :=
          Module.Finite.of_injective lin (e₂.injective.comp e₁.injective)
        have hfin_hom : IsFinite ((P2 k).fromSpecResidueField (Φ_j w_j) ≫ π2 k) := by
          rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (π2 k) (Φ_j w_j)]
          let : Algebra ((Sp k).residueField (π2 k (Φ_j w_j))) ((P2 k).residueField (Φ_j w_j)) :=
            ((π2 k).residueFieldMap (Φ_j w_j)).hom.toAlgebra
          let : Algebra k ((Sp k).residueField (π2 k (Φ_j w_j))) := e_k.toRingHom.toAlgebra
          have : IsScalarTower k ((Sp k).residueField (π2 k (Φ_j w_j))) ((P2 k).residueField (Φ_j w_j)) :=
            IsScalarTower.of_algebraMap_eq fun _ => rfl
          have : Module.Finite k ((Sp k).residueField (π2 k (Φ_j w_j))) :=
            Module.Finite.of_surjective
              ((Algebra.ofId k ((Sp k).residueField (π2 k (Φ_j w_j)))).toLinearMap) e_k.surjective
          have hfin_π : ((π2 k).residueFieldMap (Φ_j w_j)).hom.Finite :=
            @Module.Finite.of_surjective k (R_j ⧸ w_j.asIdeal) _ _ _
              ((Sp k).residueField (π2 k (Φ_j w_j))) ((P2 k).residueField (Φ_j w_j)) _ _
              (((π2 k).residueFieldMap (Φ_j w_j)).hom.toModule) e_k.toRingHom hfin_quot
              { toFun := fun x => e₁.symm (e₂.symm x)
                map_add' := fun x y => by simp
                map_smul' := fun c x => by
                  change e₁.symm (e₂.symm (c • x)) = φ_k c * e₁.symm (e₂.symm x)
                  apply (e₂.toRingHom.comp e₁.toRingHom).injective
                  change e₂ (e₁ (e₁.symm (e₂.symm (c • x)))) = e₂ (e₁ (φ_k c * e₁.symm (e₂.symm x)))
                  rw [e₁.apply_symm_apply, map_mul, map_mul, e₁.apply_symm_apply, e₂.apply_symm_apply,
                    e₂.apply_symm_apply, hcomp_eq c, Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap]
                  rfl }
              (e₁.symm.surjective.comp e₂.symm.surjective)
          have hfin_map : IsFinite (Spec.map ((π2 k).residueFieldMap (Φ_j w_j))) :=
            (IsFinite.SpecMap_iff _).mpr hfin_π
          have hfin_k : IsFinite ((Sp k).fromSpecResidueField (π2 k (Φ_j w_j))) := by
            rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (R := CommRingCat.of k) (π2 k (Φ_j w_j))]
            let I₀ := (π2 k (Φ_j w_j)).asIdeal
            have hfin_alg : (algebraMap k I₀.ResidueField).Finite := by
              let e_bot : k ≃+* k ⧸ (⊥ : Ideal k) := (RingEquiv.quotientBot k).symm
              let e_eq : k ⧸ (⊥ : Ideal k) ≃+* k ⧸ I₀ :=
                Ideal.quotientEquiv (⊥ : Ideal k) I₀ (RingEquiv.refl k)
                  (by rw [Ideal.eq_bot_of_prime I₀]; exact (Ideal.map_bot (f := (RingEquiv.refl k).toRingHom)).symm)
              have hsurj : Function.Surjective (algebraMap k I₀.ResidueField) :=
                (Ideal.bijective_algebraMap_quotient_residueField I₀).2.comp
                  (e_eq.surjective.comp e_bot.surjective)
              exact RingHom.Finite.of_surjective (algebraMap k I₀.ResidueField) hsurj
            have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k I₀.ResidueField))) :=
              (IsFinite.SpecMap_iff _).mpr hfin_alg
            have : IsFinite (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).inv) := by
              let f := Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of k) (π2 k (Φ_j w_j))).inv
              have : IsIso f := inferInstance
              exact IsFinite.of_comp f (inv f)
            infer_instance
          have : IsFinite ((Sp k).fromSpecResidueField (π2 k (Φ_j w_j))) := hfin_k
          infer_instance
        have : IsFinite ((P2 k).fromSpecResidueField (Φ_j w_j)) :=
          IsFinite.of_comp ((P2 k).fromSpecResidueField (Φ_j w_j)) (π2 k)
        have hcl_range : IsClosed (Set.range ((P2 k).fromSpecResidueField (Φ_j w_j))) :=
          ((P2 k).fromSpecResidueField (Φ_j w_j)).isClosedMap.isClosed_range
        simpa [Scheme.range_fromSpecResidueField] using hcl_range
      have hsp_w1 : Φ_j w_j ⤳ c₁.toFun ⟨1, by omega⟩ := Scheme.le_iff_specializes.mp hc1w
      have hsp_10 : c₁.toFun ⟨1, by omega⟩ ⤳ c₁.toFun ⟨0, by omega⟩ := Scheme.le_iff_specializes.mp hstep0.le
      have hmem_cl1 : c₁.toFun ⟨1, by omega⟩ ∈ ({Φ_j w_j} : Set (P2 k)) := by
        rw [← hcl_w.closure_eq]
        exact hsp_w1.mem_closure
      have hmem_cl0 : c₁.toFun ⟨0, by omega⟩ ∈ ({Φ_j w_j} : Set (P2 k)) := by
        rw [← hcl_w.closure_eq]
        exact (hsp_w1.trans hsp_10).mem_closure
      rw [Set.mem_singleton_iff] at hmem_cl1 hmem_cl0
      exact hstep0.ne (hmem_cl0.trans hmem_cl1.symm)
    · obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal w_j.asIdeal w_j.isPrime.ne_top
      have hm_gt : w_j' < ⟨m, hm_max.isPrime⟩ :=
        lt_of_le_of_ne hm_le (fun heq => hwm (by rw [congrArg PrimeSpectrum.asIdeal heq]; exact hm_max))
      have h0_c1 : (⟨⊥, inferInstance⟩ : PrimeSpectrum R_j) < c.toFun ⟨1, by omega⟩ := by
        rw [← hc0_bot]; exact Set.mem_ofPred_eq.mp (c.step ⟨0, by omega⟩)
      have hc1_w : c.toFun ⟨1, by omega⟩ < w_j' := by
        refine lt_of_le_of_ne ((c.monotone (show (⟨1, by omega⟩ : Fin (c.length + 1)) ≤ Fin.last c.length from by
          change (1 : ℕ) ≤ c.length; omega)).trans hc_le) (fun heq => ?_)
        have h2le : c.toFun ⟨2, by omega⟩ ≤ c.toFun ⟨1, by omega⟩ :=
          ((c.monotone (show (⟨2, by omega⟩ : Fin (c.length + 1)) ≤ Fin.last c.length from by
            change (2 : ℕ) ≤ c.length; omega)).trans hc_le).trans heq.symm.le
        have h12 : c.toFun ⟨1, by omega⟩ < c.toFun ⟨2, by omega⟩ := Set.mem_ofPred_eq.mp (c.step ⟨1, by omega⟩)
        exact h12.ne (le_antisymm h12.le h2le)
      let cP : LTSeries (P2 k) :=
        { length := 3
          toFun := ![Φ_j ⟨m, hm_max.isPrime⟩, Φ_j w_j, Φ_j (c.toFun ⟨1, by omega⟩), Φ_j η_j]
          step := fun i => by
            fin_cases i
            · exact Set.mem_ofPred_eq.mpr (hΦ_lt (hPS_to_Sp_lt hm_gt))
            · exact Set.mem_ofPred_eq.mpr (hΦ_lt (hPS_to_Sp_lt hc1_w))
            · exact Set.mem_ofPred_eq.mpr (hΦ_lt (hPS_to_Sp_lt h0_c1)) }
      have h3le : (3 : WithTop ℕ) ≤ Order.height (Φ_j η_j) :=
        hΦ_ht_ge η_j cP (by have hlast : cP.last = Φ_j η_j := rfl; rw [hlast, hΦ_gen])
      have hlen3 : cP.length ≤ 2 := hlts_le_dim cP
      have hlen3' : cP.length = 3 := rfl
      omega
  exact le_antisymm hle1 hge1

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- For any height-1 point `w` on `ℙ²_k`, there is a homogeneous polynomial `F ≠ 0` of degree `d ≥ 1`
whose non-unit locus on `ℙ²_k` is precisely `closure {w}`. -/
private lemma homog_cut_notUnit_iff_bf {w : P2 k} (hw : Order.height w = 1) :
    ∃ (i : Fin 3) (d : ℕ) (F : MvPolynomial (Fin 3) k) (f₀ : MvPolynomial {l : Fin 3 // l ≠ i} k),
      w ∈ PSpace.relChart (Sp k) i ∧ 1 ≤ d ∧ F ≠ 0 ∧ F.IsHomogeneous d ∧
      dehomPlane (k := k) i F = f₀ ∧ Irreducible f₀ ∧ f₀.totalDegree = d ∧
      (∀ x : P2 k, ¬ IsUnit (PSpace.poly (R := k) (ι := Fin 3) F x) ↔ x ∈ closure ({w} : Set (P2 k))) := by
  classical
  obtain ⟨i, hi⟩ := PSpace.exists_mem_relChart (Sp (R := k)) w
  let R_i := MvPolynomial {j : Fin 3 // j ≠ i} k
  let Φ_i := planeChartHom (k := k) i
  have hi' : w ∈ (Φ_i.opensRange : Set (P2 k)) := by rw [planeChartHom_opensRange]; exact hi
  obtain ⟨w_i, hw_i⟩ := hi'
  have hchart_preimage_closed : ∀ (j : Fin 3),
      let R_j := MvPolynomial {l : Fin 3 // l ≠ j} k
      let Φ_j := planeChartHom (k := k) j
      ∃ I_j : Ideal R_j, Φ_j ⁻¹' closure ({w} : Set (P2 k)) = PrimeSpectrum.zeroLocus (I_j : Set R_j) := by
    intro j R_j Φ_j
    have hcl : IsClosed (Φ_j ⁻¹' closure ({w} : Set (P2 k))) := isClosed_closure.preimage Φ_j.continuous
    refine ⟨PrimeSpectrum.vanishingIdeal (Φ_j ⁻¹' closure ({w} : Set (P2 k))), ?_⟩
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact hcl.closure_eq.symm
  have hheight_pull : ∀ (j : Fin 3) (w_j : Sp (MvPolynomial {l : Fin 3 // l ≠ j} k)),
      planeChartHom (k := k) j w_j = w → w_j.asIdeal.height = 1 := by
    intro j w_j hw_j
    let Φ_j := planeChartHom (k := k) j
    have h1 : Order.height (Φ_j w_j) = 1 := hw_j ▸ hw
    exact planeChartHom_primeHeight_one_of_scheme_height_one j w_j h1
  have hwi_ht : w_i.asIdeal.height = 1 := hheight_pull i w_i hw_i
  obtain ⟨f₀, hf₀_irr, hf₀_deg, hwi_span⟩ := exists_irreducible_of_height_one i w_i.asIdeal hwi_ht
  have hf₀_prime : Prime f₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf₀_irr
  have hf₀_span_prime : (Ideal.span ({f₀} : Set R_i)).IsPrime :=
    (Ideal.span_singleton_prime hf₀_irr.ne_zero).mpr hf₀_prime
  let d : ℕ := f₀.totalDegree
  let F : MvPolynomial (Fin 3) k := homogPlane (k := k) i d f₀
  have hF_hom : F.IsHomogeneous d := homogPlane_isHomogeneous i d f₀ le_rfl
  have hF_ne0 : F ≠ 0 := fun h0 => hf₀_irr.ne_zero (by
    have := congrArg (dehomPlane (k := k) i) h0
    rw [dehomPlane_homogPlane i d f₀, map_zero] at this; exact this)
  have hF_reg : ((O2 k) ^ d).Reg (PSpace.poly (R := k) (ι := Fin 3) F) := PSpace.reg_poly hF_hom
  have hF_dehom_i : dehomPlane (k := k) i F = f₀ := dehomPlane_homogPlane i d f₀
  refine ⟨i, d, F, f₀, hi, hf₀_deg, hF_ne0, hF_hom, hF_dehom_i, hf₀_irr, rfl, ?_⟩
  have hnotUnit_wi : ¬ IsUnit (PSpace.poly (R := k) (ι := Fin 3) F (Φ_i w_i)) := by
    rw [planeChartHom_unit_iff_bf i hF_hom w_i, hF_dehom_i, hwi_span]
    exact not_not.mpr (Ideal.subset_span (Set.mem_singleton f₀))
  intro x
  constructor
  · intro hnu
    by_contra hxnot
    obtain ⟨j, hj⟩ := PSpace.exists_mem_relChart (Sp k) x
    let R_j := MvPolynomial {l : Fin 3 // l ≠ j} k
    let Φ_j := planeChartHom (k := k) j
    have hj' : x ∈ (Φ_j.opensRange : Set (P2 k)) := by rw [planeChartHom_opensRange]; exact hj
    obtain ⟨y, hy⟩ := hj'
    obtain ⟨I_j, hI_j⟩ := hchart_preimage_closed j
    have hy_not : y ∉ Φ_j ⁻¹' closure ({w} : Set (P2 k)) := by
      change Φ_j y ∉ closure ({w} : Set (P2 k)); rwa [hy]
    rw [hI_j] at hy_not
    have hnot_le : ¬ I_j ≤ y.asIdeal := fun hle => hy_not hle
    obtain ⟨h, hhI, hhy⟩ : ∃ h ∈ I_j, h ∉ y.asIdeal := SetLike.not_le_iff_exists.mp hnot_le
    let m : ℕ := h.totalDegree
    let H : MvPolynomial (Fin 3) k := homogPlane (k := k) j m h
    have hH_hom : H.IsHomogeneous m := homogPlane_isHomogeneous j m h le_rfl
    let P : MvPolynomial (Fin 3) k := MvPolynomial.X j ^ (m + 1) * H
    have hP_hom : P.IsHomogeneous ((m + 1) + m) :=
      (MvPolynomial.isHomogeneous_X_pow (R := k) j (m + 1)).mul hH_hom
    let p_i : R_i := dehomPlane (k := k) i P
    have hP_deg_le : P.totalDegree ≤ (m + 1) + m := by
      have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X (R := k) j ^ (m + 1)) H
      have h2 : (MvPolynomial.X (R := k) j ^ (m + 1)).totalDegree ≤ m + 1 := by
        calc (MvPolynomial.X (R := k) j ^ (m + 1)).totalDegree
            ≤ (m + 1) * (MvPolynomial.X (R := k) j).totalDegree := MvPolynomial.totalDegree_pow _ _
          _ ≤ (m + 1) * 1 := Nat.mul_le_mul_left _ (by simp [MvPolynomial.totalDegree_X])
          _ = m + 1 := mul_one _
      have h3 : H.totalDegree ≤ m := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun e he => ?_
        have hne_c : H.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        have hdeg := hH_hom hne_c
        have heq_sum : e.sum (fun _ n => n) = e.sum (fun l c => c • (1 : Fin 3 → ℕ) l) := by
          congr 1; funext l c; simp
        rw [Finsupp.weight_apply] at hdeg
        exact (heq_sum.trans hdeg).le
      exact le_trans h1 (Nat.add_le_add h2 h3)
    have hp_i_deg : p_i.totalDegree ≤ (m + 1) + m := (totalDegree_dehomPlane_le i P).trans hP_deg_le
    have hzero_sub : PrimeSpectrum.zeroLocus (Ideal.span ({f₀} : Set R_i) : Set R_i) ⊆
        PrimeSpectrum.zeroLocus (Ideal.span ({p_i} : Set R_i) : Set R_i) := by
      intro z hz
      rw [PrimeSpectrum.mem_zeroLocus]
      have hz_cl : Φ_i z ∈ closure ({w} : Set (P2 k)) := by
        have hcl_eq : Φ_i ⁻¹' closure ({Φ_i w_i} : Set (P2 k)) = closure ({w_i} : Set (Sp R_i)) := by
          rw [← Set.image_singleton, IsOpenMap.preimage_closure_eq_closure_preimage
            Φ_i.isOpenEmbedding.isOpenMap Φ_i.continuous, Set.preimage_image_eq _ Φ_i.injective]
        have hmem_cl : z ∈ Φ_i ⁻¹' closure ({w} : Set (P2 k)) := by
          rw [← hw_i, hcl_eq]
          have hcl_wi : closure ({w_i} : Set (PrimeSpectrum R_i)) =
              PrimeSpectrum.zeroLocus (w_i.asIdeal : Set R_i) :=
            PrimeSpectrum.closure_singleton w_i
          change z ∈ closure ({w_i} : Set (PrimeSpectrum R_i))
          rw [hcl_wi, hwi_span]
          exact hz
        exact hmem_cl
      by_cases hzj : Φ_i z ∈ PSpace.relChart (Sp k) j
      · have hj' : Φ_i z ∈ (Φ_j.opensRange : Set (P2 k)) := by
          rw [planeChartHom_opensRange]; exact hzj
        obtain ⟨z', hz'⟩ := hj'
        have hz'_cl : z' ∈ Φ_j ⁻¹' closure ({w} : Set (P2 k)) := by
          change Φ_j z' ∈ closure ({w} : Set (P2 k)); rwa [hz']
        rw [hI_j] at hz'_cl
        have hh_z' : h ∈ z'.asIdeal := hz'_cl hhI
        have hH_nu : ¬ IsUnit (PSpace.poly (R := k) (ι := Fin 3) H (Φ_i z)) := by
          rw [← hz', planeChartHom_unit_iff_bf j hH_hom z', dehomPlane_homogPlane j m h]
          exact not_not.mpr hh_z'
        have hP_nu : ¬ IsUnit (PSpace.poly (R := k) (ι := Fin 3) P (Φ_i z)) := by
          have hP_app : PSpace.poly (R := k) (ι := Fin 3) P (Φ_i z) =
              PSpace.poly (R := k) (ι := Fin 3) (MvPolynomial.X j) (Φ_i z) ^ (m + 1) *
                PSpace.poly (R := k) (ι := Fin 3) H (Φ_i z) := by
            simp only [P, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply]
          rw [hP_app, IsUnit.mul_iff]
          intro ⟨_, hHu⟩; exact hH_nu hHu
        rw [planeChartHom_unit_iff_bf i hP_hom z] at hP_nu
        exact (not_not.mp hP_nu) |> fun hmem => (Ideal.span_singleton_le_iff_mem z.asIdeal).mpr hmem
      · have hzi : Φ_i z ∈ PSpace.relChart (Sp k) i := planeChartHom_opensRange (k := k) i ▸ Set.mem_range_self z
        have hji : j ≠ i := fun heq => hzj (heq ▸ hzi)
        have hXj_mem : MvPolynomial.X (⟨j, hji⟩ : {l : Fin 3 // l ≠ i}) ∈ z.asIdeal := by
          by_contra hnotX
          let z' : Sp (MvPolynomial {l : Fin 3 // l ≠ i} k) := z
          have hu_loc : IsUnit (algebraMap (MvPolynomial {l : Fin 3 // l ≠ i} k)
              ((Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)).Os z')
              (MvPolynomial.X (R := k) (⟨j, hji⟩ : {l : Fin 3 // l ≠ i}))) :=
            (IsLocalization.AtPrime.isUnit_to_map_iff
              ((Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)).Os z') z'.asIdeal _).mpr hnotX
          let e := RingEquiv.ofBijective ((planeChartHom (k := k) i).mapOs z')
            ((planeChartHom (k := k) i).bijective_mapOs z')
          have hu_germ : IsUnit ((P2 k).germOs (PSpace.relChart (Sp k) i) (Φ_i z') hzi
              (PSpace.relChartSpecEquiv (CommRingCat.of k) i (MvPolynomial.X ⟨j, hji⟩))) := by
            rw [← planeChartHom_mapOs_relChartSpecEquiv i (MvPolynomial.X ⟨j, hji⟩) z'] at hu_loc
            obtain ⟨u, hu⟩ := hu_loc
            refine ⟨Units.map e.symm.toRingHom.toMonoidHom u, e.injective ?_⟩
            change e (e.symm u.val) = e ((P2 k).germOs (PSpace.relChart (Sp k) i) (planeChartHom (k := k) i z') hzi
              (PSpace.relChartSpecEquiv (CommRingCat.of k) i (MvPolynomial.X ⟨j, hji⟩)))
            rw [e.apply_symm_apply]; exact hu
          rw [PSpace.relChartSpecEquiv_X] at hu_germ
          have hu_prod := hu_germ.mul ((PSpace.isUnit_relX (Sp k) i (Φ_i z)).mpr hzi)
          rw [mul_comm, PSpace.relX_mul_relRatio] at hu_prod
          exact hzj ((PSpace.isUnit_relX (Sp k) j (Φ_i z)).mp hu_prod)
        have hXj_dvd : MvPolynomial.X (⟨j, hji⟩ : {l : Fin 3 // l ≠ i}) ∣ p_i := by
          refine ⟨MvPolynomial.X (R := k) ⟨j, hji⟩ ^ m * dehomPlane (k := k) i H, ?_⟩
          rw [show p_i = dehomPlane (k := k) i (MvPolynomial.X j ^ (m + 1) * H) from rfl,
            map_mul, map_pow, dehomPlane_X_ne i hji, pow_succ]
          ring
        exact (Ideal.span_singleton_le_iff_mem z.asIdeal).mpr (z.asIdeal.mem_of_dvd hXj_dvd hXj_mem)
    have hp_i_mem : p_i ∈ Ideal.span ({f₀} : Set R_i) := by
      have h1 : PrimeSpectrum.vanishingIdeal
          (PrimeSpectrum.zeroLocus (Ideal.span ({p_i} : Set R_i) : Set R_i)) ≤
          PrimeSpectrum.vanishingIdeal
            (PrimeSpectrum.zeroLocus (Ideal.span ({f₀} : Set R_i) : Set R_i)) :=
        PrimeSpectrum.vanishingIdeal_anti_mono hzero_sub
      rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
        PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
        hf₀_span_prime.radical] at h1
      exact h1 (Ideal.le_radical (Ideal.subset_span (Set.mem_singleton p_i)))
    obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton.mp hp_i_mem
    have hpi_ne0 : p_i ≠ 0 := by
      intro h0
      dsimp only [p_i] at h0
      have hP0 : P = 0 := by
        apply homog_eq_of_chartPoly_eq i hP_hom (MvPolynomial.isHomogeneous_zero _ _ _)
        rw [chartPoly_eq_relChartSpecEquiv_dehomPlane, map_zero, h0, map_zero]
      have hH0 : H = 0 := by
        have : MvPolynomial.X (R := k) j ^ (m + 1) * H = 0 := hP0
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero j))
      have hh0 : h = 0 := by
        have := congrArg (dehomPlane (k := k) j) hH0
        rw [dehomPlane_homogPlane j m h, map_zero] at this
        exact this
      exact hhy (hh0 ▸ Submodule.zero_mem _)
    have hq₀_ne0 : q₀ ≠ 0 := fun h0 => hpi_ne0 (by rw [hq₀, h0, mul_zero])
    have hpi_deg_pos : 1 ≤ p_i.totalDegree := by
      by_contra hlt
      have h0 : p_i.totalDegree = 0 := by omega
      have hpC : p_i = MvPolynomial.C (MvPolynomial.coeff 0 p_i) := by
        conv_lhs => rw [p_i.as_sum]
        rw [Finset.sum_eq_single (0 : {l : Fin 3 // l ≠ i} →₀ ℕ)]
        · rfl
        · intro e he he0
          have hle : e.sum (fun _ n => n) ≤ p_i.totalDegree :=
            Finset.le_sup (f := fun s : {l : Fin 3 // l ≠ i} →₀ ℕ => s.sum fun _ n => n) he
          rw [h0] at hle
          have hsum : ∑ x : {l : Fin 3 // l ≠ i}, e x = 0 := by
            rw [Finsupp.sum_fintype e (fun _ n => n) (fun _ => rfl)] at hle
            exact Nat.eq_zero_of_le_zero hle
          have he_zero : e = 0 := Finsupp.ext fun l =>
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hsum.le)
          exact (he0 he_zero).elim
        · intro h0'
          rw [MvPolynomial.notMem_support_iff.mp h0', map_zero]
      have hc_ne0 : MvPolynomial.coeff 0 p_i ≠ 0 := fun h0 => hpi_ne0 (by rw [hpC, h0, map_zero])
      have hpu : IsUnit p_i := by
        rw [hpC]; exact (isUnit_iff_ne_zero.mpr hc_ne0).map MvPolynomial.C
      have hfu : IsUnit f₀ := isUnit_of_dvd_unit ⟨q₀, hq₀⟩ hpu
      exact hf₀_irr.not_isUnit hfu
    have hmul_deg : (f₀ * q₀).totalDegree = f₀.totalDegree + q₀.totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hf₀_irr.ne_zero hq₀_ne0
    have hd_le_pi : d ≤ p_i.totalDegree := by
      rw [hq₀, hmul_deg]
      exact Nat.le_add_right d q₀.totalDegree
    let Q : MvPolynomial (Fin 3) k := homogPlane (k := k) i ((m + 1) + m - d) q₀
    have hq₀_deg : q₀.totalDegree ≤ (m + 1) + m - d := by
      have h1 : f₀.totalDegree + q₀.totalDegree ≤ (m + 1) + m := by
        rw [← hmul_deg, ← hq₀]; exact hp_i_deg
      exact Nat.le_sub_of_add_le' h1
    have hFQ_eq : F * Q = P := by
      apply homog_eq_of_chartPoly_eq i
      · have hmul := hF_hom.mul (homogPlane_isHomogeneous i ((m + 1) + m - d) q₀ hq₀_deg)
        rwa [Nat.add_sub_cancel' (by omega : d ≤ (m + 1) + m)] at hmul
      · exact hP_hom
      · rw [map_mul, chartPoly_homogPlane i d f₀,
          chartPoly_homogPlane i ((m + 1) + m - d) q₀,
          chartPoly_eq_relChartSpecEquiv_dehomPlane, ← map_mul, ← hq₀]
    have hunit_x : IsUnit (PSpace.poly (R := k) (ι := Fin 3) P x) := by
      rw [← hy]
      have hyU : Φ_j y ∈ PSpace.relChart (Sp (R := k)) j := planeChartHom_opensRange (k := k) j ▸ Set.mem_range_self y
      have hX_unit : IsUnit (PSpace.relX (Sp k) j (Φ_j y)) := (PSpace.isUnit_relX ..).mpr hyU
      have hmulP : PSpace.poly (R := k) (ι := Fin 3) P (Φ_j y) =
          PSpace.relX (Sp k) j (Φ_j y) ^ (m + 1) * PSpace.poly (R := k) (ι := Fin 3) H (Φ_j y) := by
        simp only [P, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, PSpace.poly_X]
      rw [hmulP, IsUnit.mul_iff]
      refine ⟨hX_unit.pow _, ?_⟩
      rw [planeChartHom_unit_iff_bf j hH_hom y, dehomPlane_homogPlane j m h]
      exact hhy
    have hF_unit : IsUnit (PSpace.poly (R := k) (ι := Fin 3) F x) :=
      isUnit_of_dvd_unit (by rw [← hFQ_eq, map_mul]; exact dvd_mul_right _ _) hunit_x
    exact hnu hF_unit
  · intro hxcl hu
    have hev : ∀ᶠ z in nhds x, IsUnit (PSpace.poly (R := k) (ι := Fin 3) F z) :=
      (hF_reg x).eventually_isUnit hu
    obtain ⟨U, hsub, hUopen, hxU⟩ := mem_nhds_iff.mp hev
    obtain ⟨z, hzU, hzw⟩ := mem_closure_iff.mp hxcl U hUopen hxU
    rw [Set.mem_singleton_iff] at hzw
    have hu_wi : IsUnit (PSpace.poly (R := k) (ι := Fin 3) F (Φ_i w_i)) := by
      rw [hw_i, ← hzw]
      exact hsub hzU
    exact hnotUnit_wi hu_wi

omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
set_option maxHeartbeats 800000 in
/-- If `F` is a nonzero homogeneous polynomial of degree `d ≥ 1` on `ℙ²_k` whose dehomogenization
on chart `i` is irreducible of total degree `d`, then any irreducible factor `p` of `dehomPlane j F`
has cofactor `q` a unit. -/
private lemma dehom_homog_factor_unit_bf {i j : Fin 3} {d : ℕ} (_hd : 1 ≤ d)
    {F : MvPolynomial (Fin 3) k} (hF_hom : F.IsHomogeneous d) (hF_ne0 : F ≠ 0)
    (hf₀_irr : Irreducible (dehomPlane (k := k) i F))
    (hf₀_deg : (dehomPlane (k := k) i F).totalDegree = d)
    {p q : MvPolynomial {l : Fin 3 // l ≠ j} k}
    (hp_irr : Irreducible p) (hq_ne0 : q ≠ 0)
    (hgq : dehomPlane (k := k) j F = p * q)
    (hij : i ≠ j) :
    IsUnit q := by
  have hji : j ≠ i := hij.symm
  let f₀ : MvPolynomial {l : Fin 3 // l ≠ i} k := dehomPlane (k := k) i F
  let d₁ : ℕ := p.totalDegree
  let d₂ : ℕ := q.totalDegree
  have hP_hom : (homogPlane (k := k) j d₁ p).IsHomogeneous d₁ :=
    homogPlane_isHomogeneous j d₁ p le_rfl
  have hQ_hom : (homogPlane (k := k) j d₂ q).IsHomogeneous d₂ :=
    homogPlane_isHomogeneous j d₂ q le_rfl
  let P : MvPolynomial (Fin 3) k := homogPlane (k := k) j d₁ p
  let Q : MvPolynomial (Fin 3) k := homogPlane (k := k) j d₂ q
  have hd₁₂ : d₁ + d₂ ≤ d := by
    have h1 : d₁ + d₂ = (dehomPlane (k := k) j F).totalDegree := by
      rw [hgq, MvPolynomial.totalDegree_mul_of_isDomain hp_irr.ne_zero hq_ne0]
    rw [h1]
    exact totalDegree_dehomPlane_le_of_isHomogeneous j hF_hom
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra h0
    have hd₁0 : d₁ = 0 := by omega
    exact hp_irr.not_isUnit (isUnit_of_totalDegree_eq_zero_bf hp_irr.ne_zero hd₁0).1
  have hF_eq : F = MvPolynomial.X j ^ (d - (d₁ + d₂)) * (P * Q) := by
    apply homog_eq_of_chartPoly_eq j
    · exact hF_hom
    · have h1 := (MvPolynomial.isHomogeneous_X_pow (R := k) j (d - (d₁ + d₂))).mul (hP_hom.mul hQ_hom)
      rwa [Nat.sub_add_cancel hd₁₂] at h1
    · rw [chartPoly_eq_relChartSpecEquiv_dehomPlane, chartPoly_eq_relChartSpecEquiv_dehomPlane]
      congr 1
      rw [map_mul, map_pow, dehomPlane_X_self, one_pow, one_mul, map_mul, hgq,
        dehomPlane_homogPlane j d₁ p, dehomPlane_homogPlane j d₂ q]
  let xj : MvPolynomial {l : Fin 3 // l ≠ i} k := MvPolynomial.X ⟨j, hji⟩
  have hmvpoly_X_irr : ∀ {σ : Type} [Fintype σ] (l : σ), Irreducible (MvPolynomial.X (R := k) l) := fun {σ} _ l => by
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · obtain ⟨v, hv⟩ := hu
      have hvm : v.val * v⁻¹.val = 1 := v.mul_inv
      have hv_ne0 : v.val ≠ 0 := fun h => by rw [h, zero_mul] at hvm; exact one_ne_zero hvm.symm
      have hvi_ne0 : v⁻¹.val ≠ 0 := fun h => by rw [h, mul_zero] at hvm; exact one_ne_zero hvm.symm
      have h1' : (v.val * v⁻¹.val).totalDegree = 0 := by rw [hvm]; simp
      rw [MvPolynomial.totalDegree_mul_of_isDomain hv_ne0 hvi_ne0] at h1'
      have hvd : v.val.totalDegree = 0 := by omega
      have hv1 : v.val.totalDegree = 1 := by rw [hv]; exact MvPolynomial.totalDegree_X l
      omega
    · have h1 : (a * b).totalDegree = 1 := by rw [← hab]; exact MvPolynomial.totalDegree_X l
      have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact MvPolynomial.X_ne_zero l hab
      have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact MvPolynomial.X_ne_zero l hab
      rw [MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0] at h1
      rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
      · left; exact (isUnit_of_totalDegree_eq_zero_bf ha0 ha).1
      · right; exact (isUnit_of_totalDegree_eq_zero_bf hb0 hb).1
  have hxj_irr : Irreducible xj := hmvpoly_X_irr (⟨j, hji⟩ : {l : Fin 3 // l ≠ i})
  have hconst_homog : ∀ {n : ℕ} {G : MvPolynomial (Fin 3) k} {c : k},
      G.IsHomogeneous n → dehomPlane (k := k) i G = MvPolynomial.C c → c ≠ 0 →
      G = MvPolynomial.C c * MvPolynomial.X i ^ n := fun {n} {G} {c} hG hde _ => by
    apply homog_eq_of_chartPoly_eq i hG
    · have h1 := (MvPolynomial.isHomogeneous_C (Fin 3) c).mul (MvPolynomial.isHomogeneous_X_pow (R := k) i n)
      rwa [zero_add] at h1
    · rw [chartPoly_eq_relChartSpecEquiv_dehomPlane, chartPoly_eq_relChartSpecEquiv_dehomPlane, hde]
      congr 1
      rw [map_mul, map_pow, dehomPlane_X_self, one_pow, mul_one]
      exact (MvPolynomial.eval₂Hom_C _ _ _).symm
  rcases Nat.lt_or_eq_of_le hd₁₂ with hlt | heq
  · have he_pos : 1 ≤ d - (d₁ + d₂) := by omega
    have hf₀_dehom : f₀ = xj ^ (d - (d₁ + d₂)) * ((dehomPlane (k := k) i P) * (dehomPlane (k := k) i Q)) := by
      have h := congrArg (dehomPlane (k := k) i) hF_eq
      simpa only [map_mul, map_pow, dehomPlane_X_ne i hji] using h
    have hxj_dvd_f₀ : xj ∣ f₀ :=
      ⟨xj ^ (d - (d₁ + d₂) - 1) * ((dehomPlane (k := k) i P) * (dehomPlane (k := k) i Q)), by
        rw [hf₀_dehom]
        calc xj ^ (d - (d₁ + d₂)) * ((dehomPlane (k := k) i P) * (dehomPlane (k := k) i Q))
            = (xj * xj ^ (d - (d₁ + d₂) - 1)) * ((dehomPlane (k := k) i P) * (dehomPlane (k := k) i Q)) := by
              rw [← pow_succ', Nat.sub_add_cancel he_pos]
          _ = xj * (xj ^ (d - (d₁ + d₂) - 1) * ((dehomPlane (k := k) i P) * (dehomPlane (k := k) i Q))) := by ring⟩
    obtain ⟨u, hu⟩ := hxj_dvd_f₀
    have hu_unit : IsUnit u := by
      rcases hf₀_irr.isUnit_or_isUnit hu with h | h
      · exact absurd h hxj_irr.not_isUnit
      · exact h
    have hd_eq_1 : d = 1 := by
      have hu_deg : u.totalDegree = 0 := by
        obtain ⟨v, hv⟩ := hu_unit
        have hvm : v.val * v⁻¹.val = 1 := v.mul_inv
        have hv0 : v.val ≠ 0 := fun h => by rw [h, zero_mul] at hvm; exact one_ne_zero hvm.symm
        have hvi0 : v⁻¹.val ≠ 0 := fun h => by rw [h, mul_zero] at hvm; exact one_ne_zero hvm.symm
        have h1' : (v.val * v⁻¹.val).totalDegree = 0 := by rw [hvm]; simp
        rw [MvPolynomial.totalDegree_mul_of_isDomain hv0 hvi0] at h1'
        rw [← hv]; omega
      have hdeg : f₀.totalDegree = xj.totalDegree + u.totalDegree := by
        rw [hu, MvPolynomial.totalDegree_mul_of_isDomain hxj_irr.ne_zero hu_unit.ne_zero]
      rw [hf₀_deg, MvPolynomial.totalDegree_X _, hu_deg] at hdeg
      omega
    have hd₂_eq_0 : d₂ = 0 := by omega
    exact (isUnit_of_totalDegree_eq_zero_bf hq_ne0 hd₂_eq_0).1
  · have hF_eq' : F = P * Q := by
      have hsub0 : d - (d₁ + d₂) = 0 := by omega
      simpa [hsub0] using hF_eq
    have hf₀_eq : f₀ = (dehomPlane (k := k) i P) * (dehomPlane (k := k) i Q) := by
      have h := congrArg (dehomPlane (k := k) i) hF_eq'
      simpa only [map_mul] using h
    have hunit_C : ∀ (v : (MvPolynomial {l : Fin 3 // l ≠ i} k)ˣ),
        ∃ c : k, c ≠ 0 ∧ v.val = MvPolynomial.C c := fun v => by
      have hv_deg : v.val.totalDegree = 0 := by
        have hvm : v.val * v⁻¹.val = 1 := v.mul_inv
        have hv0 : v.val ≠ 0 := fun h => by rw [h, zero_mul] at hvm; exact one_ne_zero hvm.symm
        have hvi0 : v⁻¹.val ≠ 0 := fun h => by rw [h, mul_zero] at hvm; exact one_ne_zero hvm.symm
        have h1' : (v.val * v⁻¹.val).totalDegree = 0 := by rw [hvm]; simp
        rw [MvPolynomial.totalDegree_mul_of_isDomain hv0 hvi0] at h1'; omega
      obtain ⟨_, hvC⟩ := isUnit_of_totalDegree_eq_zero_bf v.ne_zero hv_deg
      exact ⟨MvPolynomial.coeff 0 v.val, fun h0 => v.ne_zero (by rw [hvC, h0, map_zero]), hvC⟩
    have huQ : IsUnit (dehomPlane (k := k) i Q) :=
      (hf₀_irr.isUnit_or_isUnit (show f₀ = (dehomPlane (k := k) i P) * (dehomPlane (k := k) i Q) from hf₀_eq)).resolve_left
        (fun huP => by
          obtain ⟨v, hv⟩ := huP
          obtain ⟨c, hc0, hvc⟩ := hunit_C v
          have hP_eq : P = MvPolynomial.C (σ := Fin 3) c * MvPolynomial.X i ^ d₁ :=
            hconst_homog hP_hom (hv.symm.trans hvc) hc0
          have hp_eq : p = MvPolynomial.C c * (MvPolynomial.X (⟨i, hij⟩ : {l : Fin 3 // l ≠ j})) ^ d₁ := by
            rw [← dehomPlane_homogPlane j d₁ p]
            change dehomPlane (k := k) j P = _
            rw [hP_eq, map_mul, map_pow, dehomPlane_X_ne j hij]
            exact congrArg (· * _) (MvPolynomial.eval₂Hom_C _ _ _)
          rcases Nat.eq_zero_or_pos d₁ with hd₁0 | hd₁_pos
          · rw [hd₁0, pow_zero, mul_one] at hp_eq
            rw [hp_eq] at hp_irr
            exact hp_irr.not_isUnit ((isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
          · have hXi_dvd_F : MvPolynomial.X (R := k) i ∣ F :=
              ⟨MvPolynomial.C c * MvPolynomial.X i ^ (d₁ - 1) * Q, by
                rw [hF_eq', hP_eq]
                calc MvPolynomial.C c * MvPolynomial.X i ^ d₁ * Q
                    = MvPolynomial.C c * (MvPolynomial.X i * MvPolynomial.X i ^ (d₁ - 1)) * Q := by
                      rw [← pow_succ', Nat.sub_add_cancel hd₁_pos]
                  _ = MvPolynomial.X i * (MvPolynomial.C c * MvPolynomial.X i ^ (d₁ - 1) * Q) := by ring⟩
            obtain ⟨F₁, hF₁⟩ := hXi_dvd_F
            have hlt' := totalDegree_dehomPlane_lt_of_dvd_X i hF_ne0 hF_hom hF₁
            rw [hf₀_deg] at hlt'
            omega)
    obtain ⟨v, hv⟩ := huQ
    obtain ⟨c, hc0, hvc⟩ := hunit_C v
    have hQ_eq : Q = MvPolynomial.C c * MvPolynomial.X i ^ d₂ :=
      hconst_homog hQ_hom (hv.symm.trans hvc) hc0
    have hd₂_zero : d₂ = 0 := by
      by_contra hne
      have hXi_dvd_F : MvPolynomial.X (R := k) i ∣ F :=
        ⟨P * (MvPolynomial.C c * MvPolynomial.X i ^ (d₂ - 1)), by
          rw [hF_eq', hQ_eq]
          calc P * (MvPolynomial.C c * MvPolynomial.X i ^ d₂)
              = P * (MvPolynomial.C c * (MvPolynomial.X i * MvPolynomial.X i ^ (d₂ - 1))) := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d₂)]
            _ = MvPolynomial.X i * (P * (MvPolynomial.C c * MvPolynomial.X i ^ (d₂ - 1))) := by ring⟩
      obtain ⟨F₁, hF₁⟩ := hXi_dvd_F
      have hlt' := totalDegree_dehomPlane_lt_of_dvd_X i hF_ne0 hF_hom hF₁
      rw [hf₀_deg] at hlt'
      omega
    have hq_eq : q = MvPolynomial.C c := by
      rw [← dehomPlane_homogPlane j d₂ q]
      change dehomPlane (k := k) j Q = _
      rw [hQ_eq, hd₂_zero, pow_zero, mul_one]
      exact MvPolynomial.eval₂Hom_C _ _ _
    rw [hq_eq]
    exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

set_option maxHeartbeats 800000 in
omit [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- Every height-1 point `w` on `ℙ²_k` has `primeLine w ≅ (O2 k) ^ d` for some `d : ℕ`. -/
private lemma exists_homogeneous_cut_bf
    {w : P2 k} (hw : Order.height w = 1) :
    ∃ d : ℕ, ((O2 k) ^ d).Isomorphic (primeLine w) := by
  classical
  have hsm2 : SmoothN (π2 k) 2 := ⟨inferInstance, fun x => by
    have h1 : (((π2 k).rdim x : ℕ∞) : WithBot ℕ∞) = ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) :=
      congrArg WithBot.some ((π2 k).rdim_eq x)
    have h2 : ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := by
      have h := (π2 k).height_add_coheight x
      rw [plane2_dim] at h
      exact h
    have h3 : ((π2 k).rdim x : ℕ∞) = (2 : ℕ∞) := WithBot.coe_injective (h1.trans h2)
    exact ENat.natCast_inj.mp h3⟩
  have hpcart : (incl w).ker.IsCartier := prime_cartier hsm2 w hw
  have hcut := cuts_cartier hpcart
  obtain ⟨i, d, F, f₀, hi, hd, hF_ne0, hF_hom, hF_dehom_i, hf₀_irr, hf₀_deg, hnotUnit_iff⟩ :=
    homog_cut_notUnit_iff_bf hw
  have hF_reg : ((O2 k) ^ d).Reg (PSpace.poly (R := k) (ι := Fin 3) F) := PSpace.reg_poly hF_hom
  have hpe_ne : ∀ x : P2 k, PSpace.poly (R := k) (ι := Fin 3) F x ∈ ((P2 k).Os x)⁰ := by
    intro x
    have hgen0 : PSpace.poly (R := k) (ι := Fin 3) F (genericPoint (P2 k)) ≠ 0 := fun h0 => by
      have hsec_eq : ((O2 k) ^ d).sectionOfReg (PSpace.poly (R := k) (ι := Fin 3) F) hF_reg =
          ((O2 k) ^ d).sectionOfReg 0 ((O2 k) ^ d).reg_zero := by
        have hs₁ := ((O2 k) ^ d).reg_sections (((O2 k) ^ d).sectionOfReg (PSpace.poly F) hF_reg)
        have hs₂ := ((O2 k) ^ d).reg_sections (((O2 k) ^ d).sectionOfReg 0 ((O2 k) ^ d).reg_zero)
        refine Sheets.Hom.ext (funext fun z => funext fun _ => (P2 k).toFn_injective z ?_)
        rw [(hs₁ z).toFn, (hs₂ z).toFn]
        have hat : (P2 k).atGen (fun y => PSpace.poly F y) = (P2 k).atGen (fun y => (0 : (P2 k).Raw) y) := by
          rw [Scheme.atGen_apply, Scheme.atGen_apply, h0, Pi.zero_apply]
        change ((O2 k) ^ d).coeff z * (P2 k).atGen (fun y => PSpace.poly F y) =
          ((O2 k) ^ d).coeff z * (P2 k).atGen (fun y => (0 : (P2 k).Raw) y)
        rw [hat]
      have hpoly0 : PSpace.poly (R := k) (ι := Fin 3) F w = 0 := by
        have h := congrArg (fun m : ((O2 k) ^ d).toMod.Sections => m.app w ()) hsec_eq
        simpa only [((O2 k) ^ d).sectionOfReg_apply, Pi.zero_apply] using h
      obtain ⟨w_i, hw_i⟩ : w ∈ (planeChartHom (k := k) i).opensRange := by
        rw [planeChartHom_opensRange]; exact hi
      have hwi_U : planeChartHom (k := k) i w_i ∈ PSpace.relChart (Sp k) i :=
        planeChartHom_opensRange (k := k) i ▸ Set.mem_range_self w_i
      have hpe := PSpace.poly_eq i hF_hom (planeChartHom (k := k) i w_i) hwi_U
      rw [chartPoly_eq_relChartSpecEquiv_dehomPlane, hF_dehom_i] at hpe
      have hX_unit : IsUnit (PSpace.relX (Sp k) i (planeChartHom (k := k) i w_i) ^ d) :=
        ((PSpace.isUnit_relX (Sp k) i (planeChartHom (k := k) i w_i)).mpr hwi_U).pow d
      have hpoly_wi : PSpace.poly (R := k) (ι := Fin 3) F (planeChartHom (k := k) i w_i) = 0 := by
        rw [hw_i]; exact hpoly0
      rw [hpoly_wi] at hpe
      have hgerm0 : (P2 k).germOs (PSpace.relChart (Sp k) i) (planeChartHom (k := k) i w_i) hwi_U
          (PSpace.relChartSpecEquiv (CommRingCat.of k) i f₀) = 0 :=
        mul_left_cancel₀ hX_unit.ne_zero (by rw [mul_zero]; exact hpe.symm)
      have hmap0 : algebraMap (MvPolynomial {l : Fin 3 // l ≠ i} k)
          ((Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)).Os w_i) f₀ = 0 := by
        rw [← planeChartHom_mapOs_relChartSpecEquiv i f₀ w_i, hgerm0, map_zero]
      have hloc_inj := IsLocalization.injective ((Sp (MvPolynomial {l : Fin 3 // l ≠ i} k)).Os w_i)
        (primeCompl_le_nonZeroDivisors_bf w_i.asIdeal)
      exact hf₀_irr.ne_zero (hloc_inj (hmap0.trans (map_zero _).symm))
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hzd
    let hsec := ((O2 k) ^ d).sectionOfReg (PSpace.poly F) hF_reg
    have hreg_sec := ((O2 k) ^ d).reg_sections hsec
    have hmul0 : ((O2 k) ^ d).coeff x * (P2 k).atGen (fun z => PSpace.poly F z) = 0 := by
      have hfn := (hreg_sec x).toFn
      have hfx0 : (P2 k).toFn x (hsec.app x ()) = 0 := by
        dsimp only [hsec]
        rw [((O2 k) ^ d).sectionOfReg_apply]
        rw [hzd, map_zero]
      rw [hfx0] at hfn
      have hfn' : ((O2 k) ^ d).coeff x * (P2 k).atGen (fun z => PSpace.poly F z) = 0 := by
        rw [show (fun z => (((O2 k) ^ d).sectionOfReg (PSpace.poly F) hF_reg).app z ()) =
            (fun z => PSpace.poly F z) from funext fun z => ((O2 k) ^ d).sectionOfReg_apply (PSpace.poly F) hF_reg z ()] at hfn
        exact hfn.symm
      exact hfn'
    have hc_ne0 : ((O2 k) ^ d).coeff x ≠ 0 := ((O2 k) ^ d).coeff_ne_zero x
    have hat0 : (P2 k).atGen (fun z => PSpace.poly F z) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left hc_ne0
    rw [Scheme.atGen_apply] at hat0
    exact hgen0 hat0
  -- For any chart `j` and `y` with `Φ_j y ∈ closure {w}`, `dehomPlane j F = u * p_j` for a unit `u`
  -- and irreducible `p_j ∈ y.asIdeal` with `closure {Φ_j ⟨span {p_j}, _⟩} = closure {w}`.
  have hchart_unit_mul : ∀ (j : Fin 3) (y : Sp (MvPolynomial {l : Fin 3 // l ≠ j} k)),
      planeChartHom (k := k) j y ∈ closure ({w} : Set (P2 k)) →
      let R_j := MvPolynomial {l : Fin 3 // l ≠ j} k
      let Φ_j := planeChartHom (k := k) j
      let g_j : R_j := dehomPlane (k := k) j F
      ∃ (p_j : R_j) (w_j : Sp R_j), Irreducible p_j ∧ Φ_j w_j = w ∧ w_j.asIdeal = Ideal.span ({p_j} : Set R_j) ∧
        p_j ∈ y.asIdeal ∧
        (∀ z : Sp R_j, Φ_j z ∈ closure ({w} : Set (P2 k)) → p_j ∈ z.asIdeal) ∧
        ∃ u : R_jˣ, g_j = u.val * p_j := by
    intro j y hy R_j Φ_j g_j
    have hw_Uj : w ∈ PSpace.relChart (Sp k) j := by
      have hsp : w ⤳ Φ_j y := (specializes_iff_mem_closure (x := w) (y := Φ_j y)).mpr hy
      exact hsp.mem_open (PSpace.relChart (Sp k) j).isOpen (planeChartHom_opensRange (k := k) j ▸ Set.mem_range_self y)
    have hw_j_ex : ∃ w_j : Sp R_j, Φ_j w_j = w := by
      rw [← planeChartHom_opensRange] at hw_Uj; exact hw_Uj
    obtain ⟨w_j, hw_j⟩ := hw_j_ex
    have hwj_ht : w_j.asIdeal.height = 1 :=
      planeChartHom_primeHeight_one_of_scheme_height_one j w_j (hw_j.symm ▸ hw)
    obtain ⟨p_j, hp_j_irr, _, hwj_span⟩ := exists_irreducible_of_height_one j w_j.asIdeal hwj_ht
    have hpj_mem_z : ∀ z : Sp R_j, Φ_j z ∈ closure ({w} : Set (P2 k)) → p_j ∈ z.asIdeal := fun z hz => by
      have hcl_pre : Φ_j ⁻¹' closure ({w} : Set (P2 k)) = closure ({w_j} : Set (Sp R_j)) := by
        rw [← hw_j, ← Set.image_singleton,
          IsOpenMap.preimage_closure_eq_closure_preimage Φ_j.isOpenEmbedding.isOpenMap Φ_j.continuous,
          Set.preimage_image_eq _ Φ_j.injective]
      let z' : PrimeSpectrum R_j := z
      let w_j' : PrimeSpectrum R_j := w_j
      have hz_cl : z' ∈ closure ({w_j'} : Set (PrimeSpectrum R_j)) := hcl_pre ▸ hz
      rw [PrimeSpectrum.closure_singleton, hwj_span] at hz_cl
      exact hz_cl (Ideal.subset_span (Set.mem_singleton p_j))
    have hg_j_ne0 : g_j ≠ 0 := fun h0 => by
      have hF0 : F = 0 := by
        apply homog_eq_of_chartPoly_eq j hF_hom (MvPolynomial.isHomogeneous_zero _ _ _)
        rw [chartPoly_eq_relChartSpecEquiv_dehomPlane, map_zero, show dehomPlane (k := k) j F = g_j from rfl, h0, map_zero]
      exact hF_ne0 hF0
    have hg_j_mem : g_j ∈ Ideal.span ({p_j} : Set R_j) := by
      have hpj_prime : Prime p_j := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_j_irr
      have hpj_span_prime : (Ideal.span ({p_j} : Set R_j)).IsPrime :=
        (Ideal.span_singleton_prime hp_j_irr.ne_zero).mpr hpj_prime
      have hsub : PrimeSpectrum.zeroLocus (Ideal.span ({p_j} : Set R_j) : Set R_j) ⊆
          PrimeSpectrum.zeroLocus (Ideal.span ({g_j} : Set R_j) : Set R_j) := fun z hz => by
        rw [PrimeSpectrum.mem_zeroLocus]
        have hpz : p_j ∈ z.asIdeal := hz (Ideal.subset_span (Set.mem_singleton p_j))
        let z' : PrimeSpectrum R_j := z
        let w_j' : PrimeSpectrum R_j := w_j
        have hwz : w_j' ≤ z' := (PrimeSpectrum.asIdeal_le_asIdeal w_j' z').mp (by rw [show w_j'.asIdeal = Ideal.span {p_j} from hwj_span]; exact (Ideal.span_singleton_le_iff_mem z'.asIdeal).mpr hpz)
        have hz_cl : Φ_j z ∈ closure ({w} : Set (P2 k)) := by
          rw [← hw_j]
          exact ((PrimeSpectrum.le_iff_specializes w_j' z').mp hwz).map Φ_j.continuous |>.mem_closure
        have hnu : ¬ IsUnit (PSpace.poly (R := k) (ι := Fin 3) F (Φ_j z)) :=
          (hnotUnit_iff (Φ_j z)).mpr hz_cl
        rw [planeChartHom_unit_iff_bf j hF_hom z] at hnu
        exact (Ideal.span_singleton_le_iff_mem z.asIdeal).mpr (not_not.mp hnu)
      have h1 := PrimeSpectrum.vanishingIdeal_anti_mono hsub
      rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
        hpj_span_prime.radical] at h1
      exact h1 (Ideal.le_radical (Ideal.subset_span (Set.mem_singleton g_j)))
    obtain ⟨q_j, hq_j⟩ := Ideal.mem_span_singleton.mp hg_j_mem
    have hq_j_ne0 : q_j ≠ 0 := fun h0 => hg_j_ne0 (by rw [hq_j, h0, mul_zero])
    have hq_j_unit : IsUnit q_j := by
      by_cases hij : i = j
      · subst hij
        have hgi : g_j = f₀ := hF_dehom_i
        rw [hgi] at hq_j
        rcases hf₀_irr.isUnit_or_isUnit hq_j with h1 | h2
        · exact (hp_j_irr.not_isUnit h1).elim
        · exact h2
      · have hf₀_irr' : Irreducible (dehomPlane (k := k) i F) := hF_dehom_i.symm ▸ hf₀_irr
        have hf₀_deg' : (dehomPlane (k := k) i F).totalDegree = d := hF_dehom_i.symm ▸ hf₀_deg
        exact dehom_homog_factor_unit_bf (i := i) (j := j) hd hF_hom hF_ne0 hf₀_irr' hf₀_deg' hp_j_irr hq_j_ne0 hq_j hij
    exact ⟨p_j, w_j, hp_j_irr, hw_j, hwj_span, hpj_mem_z y hy, hpj_mem_z, hq_j_unit.unit, by change g_j = q_j * p_j; rw [hq_j, mul_comm]⟩
  -- Now prove `∀ x : P2 k, (incl w).ker.stalk x = Ideal.span {poly F x}`!
  have hspan_all : ∀ x : P2 k, (incl w).ker.stalk x =
      Ideal.span ({PSpace.poly (R := k) (ι := Fin 3) F x} : Set ((P2 k).Os x)) := by
    intro x
    by_cases hxcl : x ∈ closure ({w} : Set (P2 k))
    · obtain ⟨j, hj⟩ := PSpace.exists_mem_relChart (Sp (R := k)) x
      let R_j := MvPolynomial {l : Fin 3 // l ≠ j} k
      let Φ_j := planeChartHom (k := k) j
      have hj' : x ∈ (Φ_j.opensRange : Set (P2 k)) := by rw [planeChartHom_opensRange]; exact hj
      obtain ⟨y, rfl⟩ := hj'
      obtain ⟨p_j, w_j, hp_j_irr, hw_j, hwj_span, hpj_mem_y, _, u_j, hg_j_eq⟩ := hchart_unit_mul j y hxcl
      have hj : Φ_j y ∈ PSpace.relChart (Sp (R := k)) j := planeChartHom_opensRange (k := k) j ▸ Set.mem_range_self y
      let α_y : R_j →+* (P2 k).Os (Φ_j y) :=
        ((P2 k).germOs (PSpace.relChart (Sp k) j) (Φ_j y) hj).comp
          (PSpace.relChartSpecEquiv (CommRingCat.of k) j).toRingHom
      have hα_y_p : PSpace.poly (R := k) (ι := Fin 3) F (Φ_j y) =
          PSpace.relX (Sp k) j (Φ_j y) ^ d * α_y (u_j.val * p_j) := by
        rw [PSpace.poly_eq j hF_hom (Φ_j y) hj, chartPoly_eq_relChartSpecEquiv_dehomPlane, ← hg_j_eq]
        rfl
      have hirr_αp : Irreducible (α_y p_j) := by
        have hirr_loc0 : Irreducible (algebraMap R_j (Localization.AtPrime y.asIdeal) p_j) :=
          hirr_loc_bf y.asIdeal hp_j_irr hpj_mem_y
        have hcomm : Sp.osEquiv y (algebraMap R_j ((Sp R_j).Os y) p_j) =
            algebraMap R_j (Localization.AtPrime y.asIdeal) p_j := Sp.osEquiv_ptOs y p_j
        have hirr_loc' : Irreducible (algebraMap R_j ((Sp R_j).Os y) p_j) := by
          refine ⟨fun hu => hirr_loc0.not_isUnit (hcomm ▸ hu.map (Sp.osEquiv y).toRingHom), fun a b hab => ?_⟩
          have hab' : algebraMap R_j (Localization.AtPrime y.asIdeal) p_j =
              Sp.osEquiv y a * Sp.osEquiv y b := by
            rw [← hcomm, hab, map_mul]
          rcases hirr_loc0.isUnit_or_isUnit hab' with ha | hb
          · left; obtain ⟨u, hu⟩ := ha
            refine ⟨Units.map (Sp.osEquiv y).symm.toRingHom.toMonoidHom u, (Sp.osEquiv y).injective ?_⟩
            change Sp.osEquiv y ((Sp.osEquiv y).symm u.val) = Sp.osEquiv y a
            rw [RingEquiv.apply_symm_apply]; exact hu
          · right; obtain ⟨u, hu⟩ := hb
            refine ⟨Units.map (Sp.osEquiv y).symm.toRingHom.toMonoidHom u, (Sp.osEquiv y).injective ?_⟩
            change Sp.osEquiv y ((Sp.osEquiv y).symm u.val) = Sp.osEquiv y b
            rw [RingEquiv.apply_symm_apply]; exact hu
        have hmap : (Φ_j.mapOs y) (α_y p_j) = algebraMap R_j ((Sp R_j).Os y) p_j :=
          planeChartHom_mapOs_relChartSpecEquiv j p_j y
        refine ⟨fun hu => hirr_loc'.not_isUnit (hmap ▸ hu.map (Φ_j.mapOs y)), fun a b hab => ?_⟩
        have hab' : algebraMap R_j ((Sp R_j).Os y) p_j =
            (Φ_j.mapOs y a) * (Φ_j.mapOs y b) := by
          rw [← hmap, hab, map_mul]
        rcases hirr_loc'.isUnit_or_isUnit hab' with ha | hb
        · left; obtain ⟨u, hu⟩ := ha
          let e := RingEquiv.ofBijective (Φ_j.mapOs y) (Φ_j.bijective_mapOs y)
          refine ⟨Units.map e.symm.toRingHom.toMonoidHom u, e.injective ?_⟩
          change e (e.symm u.val) = e a
          rw [e.apply_symm_apply]; exact hu
        · right; obtain ⟨u, hu⟩ := hb
          let e := RingEquiv.ofBijective (Φ_j.mapOs y) (Φ_j.bijective_mapOs y)
          refine ⟨Units.map e.symm.toRingHom.toMonoidHom u, e.injective ?_⟩
          change e (e.symm u.val) = e b
          rw [e.apply_symm_apply]; exact hu
      have hαp_mem_ker : α_y p_j ∈ (incl w).ker.stalk (Φ_j y) := by
        have hw_Uj : Φ_j w_j ∈ PSpace.relChart (Sp k) j := planeChartHom_opensRange (k := k) j ▸ Set.mem_range_self w_j
        let α_w : R_j →+* (P2 k).Os (Φ_j w_j) :=
          ((P2 k).germOs (PSpace.relChart (Sp k) j) (Φ_j w_j) hw_Uj).comp
            (PSpace.relChartSpecEquiv (CommRingCat.of k) j).toRingHom
        have hpj_mem_wj : p_j ∈ w_j.asIdeal := by
          rw [hwj_span]; exact Ideal.subset_span (Set.mem_singleton p_j)
        have hαw_nu : ¬ IsUnit (α_w p_j) := by
          intro hu
          have hmap_eq : (Φ_j.mapOs w_j) (α_w p_j) = algebraMap R_j ((Sp R_j).Os w_j) p_j :=
            planeChartHom_mapOs_relChartSpecEquiv j p_j w_j
          have hu_loc : IsUnit (algebraMap R_j ((Sp R_j).Os w_j) p_j) := hmap_eq ▸ hu.map (Φ_j.mapOs w_j)
          exact ((IsLocalization.AtPrime.isUnit_to_map_iff ((Sp R_j).Os w_j) w_j.asIdeal p_j).mp hu_loc) hpj_mem_wj
        have hαw_mem : α_w p_j ∈ (incl w).ker.stalk (Φ_j w_j) := by
          have hst : (incl w).ker.stalk (Φ_j w_j) = IsLocalRing.maximalIdeal ((P2 k).Os (Φ_j w_j)) := by
            rw [hw_j]; exact stalk_at_prime w
          rw [hst]
          exact mem_nonunits_iff.mpr hαw_nu
        let s_p : (P2 k).Raw := fun z =>
          if hz : z ∈ PSpace.relChart (Sp k) j then
            (P2 k).germOs (PSpace.relChart (Sp k) j) z hz (PSpace.relChartSpecEquiv (CommRingCat.of k) j p_j)
          else 0
        have hs_p_reg : ∀ z (hz : z ∈ PSpace.relChart (Sp k) j), (P2 k).RegAt z s_p := fun z hz =>
          ⟨PSpace.relChart (Sp k) j, hz, PSpace.relChartSpecEquiv (CommRingCat.of k) j p_j,
            fun z' hz' => by dsimp only [s_p]; simp [hz']⟩
        have hs_p_w : s_p (Φ_j w_j) ∈ (incl w).ker.stalk (Φ_j w_j) := by
          have heq : s_p (Φ_j w_j) = α_w p_j := by dsimp only [s_p, α_w]; simp [hw_Uj]
          rw [heq]; exact hαw_mem
        obtain ⟨V, hVsub, _, hwV⟩ := mem_nhds_iff.mp
          ((incl w).ker.eventually_mem_stalk (hs_p_reg (Φ_j w_j) hw_Uj) hs_p_w)
        -- Pull `s_p` back to the integral curve `locus w` on the chart `W = incl w ⁻¹ᵁ relChart j`:
        let U_j : (P2 k).Opens := PSpace.relChart (Sp k) j
        let f_j : Γ(P2 k, U_j) := PSpace.relChartSpecEquiv (CommRingCat.of k) j p_j
        let W : (locus w).Opens := incl w ⁻¹ᵁ U_j
        let s_C : (locus w).Raw := (incl w).rawMap s_p
        let z₀ : locus w := genericPoint (locus w)
        have hz₀_eq : incl w z₀ = Φ_j w_j := (locus_generic w).trans hw_j.symm
        have hz₀_W : z₀ ∈ W := by change incl w z₀ ∈ PSpace.relChart (Sp k) j; rw [hz₀_eq]; exact hw_Uj
        have hz₀_V : incl w z₀ ∈ V := by rw [hz₀_eq]; exact hwV
        have hs_C_eq_germ : ∀ z (hz : z ∈ W), s_C z = (locus w).germOs W z hz ((incl w).app U_j f_j) := by
          intro z hz
          have hzU : incl w z ∈ U_j := hz
          have hzU' : incl w z ∈ PSpace.relChart (Sp k) j := hz
          have h3 : (P2 k).germOs U_j (incl w z) hzU f_j = s_p (incl w z) := by
            dsimp only [s_p, f_j, U_j]; simp [hzU']
          change (incl w).mapOs z (s_p (incl w z)) = (locus w).germOs W z hz ((incl w).app U_j f_j)
          rw [← h3]
          exact (incl w).mapOs_germOs U_j z hzU f_j
        have hs_C_z0 : s_C z₀ = 0 := by
          rw [hs_C_eq_germ z₀ hz₀_W]
          have h2 : s_p (incl w z₀) ∈ (incl w).ker.stalk (incl w z₀) := hVsub hz₀_V
          rw [(incl w).stalk_ker z₀, RingHom.mem_ker] at h2
          have hzU0 : incl w z₀ ∈ U_j := hz₀_W
          have hzU0' : incl w z₀ ∈ PSpace.relChart (Sp k) j := hz₀_W
          have h3 : (P2 k).germOs U_j (incl w z₀) hzU0 f_j = s_p (incl w z₀) := by
            dsimp only [s_p, f_j, U_j]; simp [hzU0']
          have h1 := (incl w).mapOs_germOs U_j z₀ hzU0 f_j
          rw [h3] at h1
          exact h1.symm.trans h2
        have hgerm0_all : ∀ z (hz : z ∈ W), (locus w).germOs W z hz ((incl w).app U_j f_j) = 0 := by
          intro z hz
          obtain ⟨_, ⟨(W' : (locus w).Opens), hW'_aff, rfl⟩, hz_W', hW'W⟩ :=
            (AlgebraicGeometry.Scheme.isBasis_affineOpens (X := locus w)).exists_subset_of_mem_open hz W.isOpen
          have hz₀_W' : z₀ ∈ W' :=
            ((specializes_iff_mem_closure (x := z₀) (y := z)).mpr
              ((genericPoint_spec (locus w)).symm ▸ Set.mem_univ z)).mem_open W'.isOpen hz_W'
          have : Nonempty W' := ⟨⟨z₀, hz₀_W'⟩⟩
          have : IsDomain Γ(locus w, W') := inferInstance
          let RW := Γ(locus w, W')
          let tW' : RW := (locus w).presheaf.map (homOfLE hW'W).op ((incl w).app U_j f_j)
          have hW'_aff' : IsAffineOpen W' := hW'_aff
          have : IsOpenImmersion hW'_aff'.fromSpec := inferInstance
          let P₀ : Sp ↑RW := ⟨⊥, inferInstance⟩
          let P₀' : PrimeSpectrum ↑RW := ⟨⊥, inferInstance⟩
          let y : locus w := hW'_aff'.fromSpec P₀
          have hyW : y ∈ W' := by rw [← hW'_aff'.opensRange_fromSpec]; exact ⟨P₀, rfl⟩
          have hy_gen : y = z₀ := by
            have hcl_P₀ : closure ({P₀} : Set (Sp ↑RW)) = Set.univ := by
              change closure ({P₀'} : Set (PrimeSpectrum ↑RW)) = Set.univ
              rw [PrimeSpectrum.closure_singleton (R := ↑RW) P₀']
              ext Q; simp [P₀']
            have hpre_y : hW'_aff'.fromSpec ⁻¹' ({y} : Set (locus w)) = ({P₀} : Set (Sp ↑RW)) := by
              have hy_eq : ({y} : Set (locus w)) = hW'_aff'.fromSpec '' ({P₀} : Set (Sp ↑RW)) := by
                ext z; simp [y]
              rw [hy_eq]
              exact Set.preimage_image_eq {P₀} hW'_aff'.fromSpec.injective
            have hcl_pre := IsOpenMap.preimage_closure_eq_closure_preimage
              hW'_aff'.fromSpec.isOpenEmbedding.isOpenMap hW'_aff'.fromSpec.continuous ({y} : Set (locus w))
            rw [hpre_y, hcl_P₀] at hcl_pre
            have hgenW' : z₀ ∈ hW'_aff'.fromSpec.opensRange := by
              rw [hW'_aff'.opensRange_fromSpec]; exact hz₀_W'
            obtain ⟨Q, hQ⟩ := hgenW'
            have hQcl : Q ∈ hW'_aff'.fromSpec ⁻¹' closure ({y} : Set (locus w)) := by
              rw [hcl_pre]; trivial
            have hsp1 : y ⤳ z₀ :=
              (specializes_iff_mem_closure (x := y) (y := z₀)).mpr (by rw [← hQ]; exact hQcl)
            have hsp2 : z₀ ⤳ y :=
              (specializes_iff_mem_closure (x := z₀) (y := y)).mpr
                ((genericPoint_spec (locus w)).symm ▸ Set.mem_univ y)
            exact (Specializes.antisymm hsp1 hsp2).eq
          have hgerm0 : (locus w).germOs W' y hyW tW' = 0 := by
            have hres := (locus w).germOs_res (homOfLE hW'W) y hyW ((incl w).app U_j f_j)
            have hyW_mem : y ∈ W := hW'W hyW
            have hgerm_y : (locus w).germOs W y hyW_mem ((incl w).app U_j f_j) = 0 := by
              rw [← hs_C_eq_germ y hyW_mem, hy_gen]
              exact hs_C_z0
            exact hres.trans hgerm_y
          have : IsLocalization.AtPrime ((Sp ↑RW).Os P₀) P₀.asIdeal := Sp.isLocalization_ptOs P₀
          let φ : (locus w).Os y →+* (Sp ↑RW).Os P₀ := hW'_aff'.fromSpec.mapOs P₀
          have hpreW : hW'_aff'.fromSpec ⁻¹ᵁ W' = ⊤ := top_le_iff.mp fun Q _ => by
            have hQ : hW'_aff'.fromSpec Q ∈ Set.range hW'_aff'.fromSpec := ⟨Q, rfl⟩
            rwa [IsAffineOpen.range_fromSpec hW'_aff'] at hQ
          have hφ_eq : φ ((locus w).germOs W' y hyW tW') = algebraMap (↑RW) ((Sp ↑RW).Os P₀) tW' := by
            dsimp only [φ]
            rw [Scheme.Hom.mapOs_germOs, hW'_aff'.fromSpec_app_self, ConcreteCategory.comp_apply]
            have hres := (Sp ↑RW).germOs_res (eqToHom hpreW) P₀ hyW ((Scheme.ΓSpecIso Γ(locus w, W')).inv tW')
            change ((Sp ↑RW).germOs (hW'_aff'.fromSpec ⁻¹ᵁ W') P₀ hyW)
              (((Sp ↑RW).presheaf.map (eqToHom hpreW).op).hom ((Scheme.ΓSpecIso Γ(locus w, W')).inv tW')) = _
            rw [hres]
            change ((Sp ↑RW).germOs ⊤ P₀ trivial) (Sp.global tW') = algebraMap (↑RW) ((Sp ↑RW).Os P₀) tW'
            rw [← Sp.raw_eq_germ tW' P₀]
            rfl
          have halg0 : algebraMap (↑RW) ((Sp ↑RW).Os P₀) tW' = 0 := by
            rw [← hφ_eq, hgerm0, map_zero]
          have htW'_eq0 : tW' = 0 := by
            by_contra hne
            have hu : IsUnit (algebraMap (↑RW) ((Sp ↑RW).Os P₀) tW') :=
              (IsLocalization.AtPrime.isUnit_to_map_iff ((Sp ↑RW).Os P₀) P₀.asIdeal tW').mpr hne
            rw [halg0] at hu
            exact not_isUnit_zero hu
          have hres := (locus w).germOs_res (homOfLE hW'W) z hz_W' ((incl w).app U_j f_j)
          have ht0 : (locus w).germOs W' z hz_W'
              ((locus w).presheaf.map (homOfLE hW'W).op ((incl w).app U_j f_j)) = 0 := by
            change (locus w).germOs W' z hz_W' tW' = 0
            rw [htW'_eq0, map_zero]
          exact hres.symm.trans ht0
        -- Since `locus w` is integral, `s_C` vanishes at EVERY `z ∈ W`!
        have hraw0_all : ∀ z : locus w, (incl w).rawMap s_p z = 0 := fun z => by
          by_cases hzW : z ∈ W
          · change s_C z = 0
            rw [hs_C_eq_germ z hzW]
            exact hgerm0_all z hzW
          · have hzU : incl w z ∉ PSpace.relChart (Sp k) j := hzW
            have hsp_z : s_p (incl w z) = 0 := by dsimp only [s_p]; simp [hzU]
            change (incl w).mapOs z (s_p (incl w z)) = 0
            rw [hsp_z, map_zero]
        have hsp_mem : s_p (Φ_j y) ∈ (incl w).ker.stalk (Φ_j y) :=
          ((incl w).mem_stalk_ker_iff (hs_p_reg (Φ_j y) hj)).mpr
            (Filter.Eventually.of_forall hraw0_all)
        have hsp_eq : s_p (Φ_j y) = α_y p_j := by dsimp only [s_p, α_y]; simp [hj]
        rwa [hsp_eq] at hsp_mem
      rw [hcut.stalk (Φ_j y)] at hαp_mem_ker ⊢
      have hπ_nu : ¬ IsUnit (primeEquation w (Φ_j y)) :=
        mt (prime_equation_unit (rank_two (π2 k) plane2_dim) hw (Φ_j y)).mp (not_not.mpr hxcl)
      have hle1 : Ideal.span ({α_y p_j} : Set ((P2 k).Os (Φ_j y))) ≤
          Ideal.span ({primeEquation w (Φ_j y)} : Set ((P2 k).Os (Φ_j y))) :=
        (Ideal.span_singleton_le_iff_mem _).mpr hαp_mem_ker
      have hαp_mem_span : α_y p_j ∈ Ideal.span ({primeEquation w (Φ_j y)} : Set ((P2 k).Os (Φ_j y))) := hαp_mem_ker
      rw [Ideal.mem_span_singleton] at hαp_mem_span
      obtain ⟨b, hb⟩ := hαp_mem_span
      have hb_unit : IsUnit b := by
        rcases hirr_αp.isUnit_or_isUnit hb with h1 | h2
        · exact (hπ_nu h1).elim
        · exact h2
      have hle2 : Ideal.span ({primeEquation w (Φ_j y)} : Set ((P2 k).Os (Φ_j y))) ≤
          Ideal.span ({α_y p_j} : Set ((P2 k).Os (Φ_j y))) := by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨hb_unit.unit⁻¹.val, by
          have hbinv : b * hb_unit.unit⁻¹.val = 1 := hb_unit.unit.mul_inv
          calc primeEquation w (Φ_j y)
              = primeEquation w (Φ_j y) * 1 := (mul_one _).symm
            _ = primeEquation w (Φ_j y) * (b * hb_unit.unit⁻¹.val) := by rw [hbinv]
            _ = α_y p_j * hb_unit.unit⁻¹.val := by rw [← mul_assoc, ← hb]⟩
      have hspan_eq : Ideal.span ({α_y p_j} : Set ((P2 k).Os (Φ_j y))) =
          Ideal.span ({primeEquation w (Φ_j y)} : Set ((P2 k).Os (Φ_j y))) := le_antisymm hle1 hle2
      rw [hα_y_p, map_mul, ← mul_assoc, Ideal.span_singleton_mul_left_unit
        (((PSpace.isUnit_relX ..).mpr hj).pow d |>.mul (u_j.isUnit.map α_y)), hspan_eq]
    · have hu2 : IsUnit (PSpace.poly (R := k) (ι := Fin 3) F x) :=
        not_not.mp (mt (hnotUnit_iff x).mp hxcl)
      have hnot_supp : x ∉ (incl w).ker.support := fun hx => hxcl (locus_range w ▸ ((incl w).mem_support_ker x).mp hx)
      rw [Scheme.IdealSheafData.mem_support_iff_stalk_ne_top, not_not] at hnot_supp
      rw [hnot_supp, Ideal.span_singleton_eq_top.mpr hu2]
  have hspan_all' : ∀ x : P2 k,
      Ideal.span ({PSpace.poly (R := k) (ι := Fin 3) F x} : Set ((P2 k).Os x)) =
        Ideal.span ({cartierSection (incl w).ker x} : Set ((P2 k).Os x)) := fun x => by
    rw [← hspan_all x, hcut.stalk x]
  exact ⟨d, isomorphic_of_same_span_bf hF_reg hcut.reg hpe_ne hspan_all'⟩

omit [CharZero k] [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π] dim in
/-- Plane Bézout bound on `ℙ²_k`: any two distinct height-1 curves `w₁ ≠ w₂` intersect in at most
`(weight (O2 k) w₁).toNat * (weight (O2 k) w₂).toNat` points. -/

private lemma plane_bezout_bound {w₁ w₂ : P2 k}
    (hw₁ : Order.height w₁ = 1) (hw₂ : Order.height w₂ = 1) (hne : w₁ ≠ w₂) :
    (closure ({w₁} : Set (P2 k)) ∩ closure ({w₂} : Set (P2 k))).ncard ≤
      (weight (O2 k) w₁).toNat * (weight (O2 k) w₂).toNat := by
  have hdim2 : topologicalKrullDim (P2 k) = 2 := plane2_dim
  obtain ⟨d₁, hd₁⟩ := exists_homogeneous_cut_bf hw₁
  obtain ⟨d₂, hd₂⟩ := exists_homogeneous_cut_bf hw₂
  have h1 := ncard_inter_le_intersection (π2 k) hdim2 hw₁ hw₂ hne
  have hO := plane_O1_self_intersection_bf hdim2
  have hw1_eq : weight (O2 k) w₁ = (d₁ : ℤ) := by
    rw [← intersection_prime (π2 k) hdim2 hw₁ (O2 k), ← intersection_iso_left (π2 k) hdim2 hd₁ (O2 k),
      ← zpow_natCast (O2 k) d₁, intersection_zpow_left_bf (π2 k) hdim2 (O2 k) (O2 k) d₁, hO, mul_one]
  have hw2_eq : weight (O2 k) w₂ = (d₂ : ℤ) := by
    rw [← intersection_prime (π2 k) hdim2 hw₂ (O2 k), ← intersection_iso_left (π2 k) hdim2 hd₂ (O2 k),
      ← zpow_natCast (O2 k) d₂, intersection_zpow_left_bf (π2 k) hdim2 (O2 k) (O2 k) d₂, hO, mul_one]
  have hint : intersection (π2 k) hdim2 (primeLine w₁) (primeLine w₂) = (d₁ : ℤ) * (d₂ : ℤ) := by
    rw [← intersection_iso_left (π2 k) hdim2 hd₁ (primeLine w₂),
      intersection_comm (π2 k) hdim2 ((O2 k) ^ d₁) (primeLine w₂),
      ← intersection_iso_left (π2 k) hdim2 hd₂ ((O2 k) ^ d₁),
      intersection_comm (π2 k) hdim2 ((O2 k) ^ d₂) ((O2 k) ^ d₁),
      ← zpow_natCast (O2 k) d₁, ← zpow_natCast (O2 k) d₂,
      intersection_zpow_left_bf (π2 k) hdim2 (O2 k) ((O2 k) ^ (d₂ : ℤ)) d₁,
      intersection_zpow (π2 k) hdim2 (O2 k) (O2 k) d₂, hO]
    ring
  have hle : (closure ({w₁} : Set (P2 k)) ∩ closure ({w₂} : Set (P2 k))).ncard ≤
      (d₁ : ℤ) * (d₂ : ℤ) := by
    refine h1.trans ?_
    rw [hint]
  rw [hw1_eq, hw2_eq]
  exact_mod_cast hle

end HodgeBezout

end DML.BoundedFamily
