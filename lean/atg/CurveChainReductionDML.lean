import FormalBallDML2
import FormalBallEvalDML
import TameLiftBall
import TameLiftLocal
import CurveMapCanonical
import CurveNormalization
import NormalizedChain
import CanonicalFloor
import BoundaryCycles

/-!
# Unconditional Curve-Chain, Orbit-Tail Stabilization, and Boundary-Avoidance Reductions

100% unconditional ingredients for Theorem 1.7 (`\label{th:L}`, §4 of `main.tex`):
1. `stabilize_closure_tail_from`: Noetherian DCC stabilization of shifted orbit tails for any
   proper endomorphism `f : X ⟶ X` (`main.tex` ll. 1002–1007).
2. `surjective_of_isProper_isDominant`, `closure_singleton_iterate_eq_univ`,
   `dense_orbit_tail_univ`, `dense_orbit_disjoint_forward_invariant`: density of every orbit tail
   for a proper dominant endomorphism of an integral Noetherian scheme, and total avoidance of any
   proper closed forward-invariant boundary `B`.
3. `curve_visit_chain_avoids_boundary`: given a curve-visit chain `f (y (i + 1)) = y i` with
   `(⇑f)^[t i] x₀ = y i` and a proper closed forward-invariant boundary `B`, extracts a shifted
   tail avoiding `B` at every subsequent level (`main.tex` ll. 1018–1023).
4. `normalized_chain_of_backpath`: lifts any injective height-1 backward chain `f (x (i + 1)) = x i`
   under a finite endomorphism to a `DML.Ramification.NormalizedChain` (`main.tex` ll. 1025–1036).
5. `finite_dominant_coverDegree_pos`, `chain_coverDegree_pos`, `chain_deg_mono_of_coverDegree_le`,
   `chain_deg_eventually_const_of_coverDegree_eq`: degree propagation along a `NormalizedChain`
   (`eq:chain`, `main.tex` l. 476).
6. `smooth_curve_generic_etale`: every finite dominant morphism of smooth projective curves over
   an algebraically closed field of characteristic zero is étale at its generic point
   (`lem:stratum` in dimension 1).
7. `integral_dim_zero_subsingleton`: unconditional 0-dimensional base case.
-/

noncomputable section

namespace DML.CurveTargets

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace Filter
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML DML.PCF DML.Stalk DML.Ramification DML.Numeric

/-! ### Part 1: Noetherian orbit-tail stabilization and density -/

section OrbitTail

private theorem closure_image_eq_of_isClosedMap {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {g : α → β} (hcont : Continuous g) (hg : IsClosedMap g) (s : Set α) :
    closure (g '' s) = g '' closure s :=
  Set.Subset.antisymm
    (closure_minimal (Set.image_mono subset_closure) (hg _ isClosed_closure))
    (Set.image_subset_iff.mpr (closure_minimal (Set.image_subset_iff.mp subset_closure)
      (isClosed_closure.preimage hcont)))

private theorem morphismIterate_apply {X : Scheme.{0}} (f : X ⟶ X) :
    ∀ (m : ℕ) (z : X), (morphismIterate f m) z = (⇑f)^[m] z
  | 0, _ => rfl
  | m + 1, z => by
    change (morphismIterate f m ≫ f) z = (⇑f)^[m + 1] z
    rw [Scheme.Hom.comp_apply, morphismIterate_apply f m z, Function.iterate_succ_apply']

/-- Shifted Noetherian orbit-tail stabilization: for any starting offset `n₀`, the closures
`Z m = closure {f^[n₀ + m + k] z | k}` stabilize at some `N₀` to a closed `f`-invariant subset
with `f '' Z N₀ = Z N₀` (`main.tex` ll. 1002–1007). -/
theorem stabilize_closure_tail_from {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ X) [IsProper f] (z : X) (n₀ : ℕ) :
    ∃ N₀ : ℕ,
      let Z : Set X := closure (Set.range (fun k : ℕ => (⇑f)^[n₀ + N₀ + k] z))
      IsClosed Z ∧
      (∀ k : ℕ, (⇑f)^[n₀ + N₀ + k] z ∈ Z) ∧
      f '' Z = Z ∧
      (∀ m : ℕ, N₀ ≤ m → closure (Set.range (fun k : ℕ => (⇑f)^[n₀ + m + k] z)) ⊆ Z) := by
  let Z : ℕ → Set X := fun m => closure (Set.range (fun k : ℕ => (⇑f)^[n₀ + m + k] z))
  have hZ_closed : ∀ m : ℕ, IsClosed (Z m) := fun _ => isClosed_closure
  let C : ℕ → Closeds X := fun m => ⟨Z m, hZ_closed m⟩
  have hZ_anti : ∀ m : ℕ, Z (m + 1) ⊆ Z m := fun m => by
    apply closure_minimal _ (hZ_closed m)
    rintro _ ⟨k, rfl⟩
    exact subset_closure ⟨k + 1, by
      dsimp only
      rw [show n₀ + m + (k + 1) = n₀ + (m + 1) + k by omega]⟩
  have hZ_le : ∀ {a b : ℕ}, a ≤ b → Z b ⊆ Z a := fun {a b} hab => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact Subset.rfl
    | succ d ih => exact (hZ_anti (a + d)).trans ih
  have hwf : WellFounded ((· < ·) : Closeds X → Closeds X → Prop) := wellFounded_lt
  obtain ⟨M_set, ⟨M, rfl⟩, hM_min⟩ := hwf.has_min (Set.range C) ⟨C 0, mem_range_self 0⟩
  have hM_stab : C (M + 1) = C M := by
    by_contra hne
    exact hM_min (C (M + 1)) ⟨M + 1, rfl⟩ (lt_of_le_of_ne (hZ_anti M) hne)
  have hM_stab2 : C (M + 2) = C M := by
    by_contra hne
    exact hM_min (C (M + 2)) ⟨M + 2, rfl⟩
      (lt_of_le_of_ne ((hZ_anti (M + 1)).trans (hZ_anti M)) hne)
  have hZM1 : Z (M + 1) = Z M := congrArg SetLike.coe hM_stab
  have hZM2 : Z (M + 2) = Z (M + 1) :=
    (congrArg SetLike.coe hM_stab2).trans hZM1.symm
  have hM2_inv_sub : f '' Z (M + 2) ⊆ Z (M + 1) := by
    have h1 : f '' Set.range (fun k : ℕ => (⇑f)^[n₀ + (M + 2) + k] z) ⊆ Z (M + 1) := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      have hiter : f ((⇑f)^[n₀ + (M + 2) + k] z) = (⇑f)^[n₀ + (M + 1) + (k + 2)] z := by
        have hidx : n₀ + (M + 1) + (k + 2) = (n₀ + (M + 2) + k) + 1 := by ring
        rw [hidx, Function.iterate_succ_apply']
      rw [hiter]
      exact subset_closure ⟨k + 2, rfl⟩
    rw [← closure_image_eq_of_isClosedMap f.continuous f.isClosedMap]
    exact closure_minimal h1 (hZ_closed (M + 1))
  have hM2_img : f '' Z (M + 2) = Z (M + 2) := by
    have hcl_im : IsClosed (f '' Z (M + 2)) := f.isClosedMap _ (hZ_closed (M + 2))
    have hsub1 : Z (M + 2) ⊆ f '' Z (M + 2) := by
      apply closure_minimal _ hcl_im
      rintro _ ⟨k, rfl⟩
      refine ⟨(⇑f)^[n₀ + (M + 1) + k] z, ?_, ?_⟩
      · rw [hZM2]
        exact subset_closure ⟨k, rfl⟩
      · dsimp only
        have hidx : n₀ + (M + 1) + k + 1 = n₀ + (M + 2) + k := by ring
        rw [← Function.iterate_succ_apply' f (n₀ + (M + 1) + k) z, Nat.succ_eq_add_one, hidx]
    have hsub2 : f '' Z (M + 2) ⊆ Z (M + 2) := hM2_inv_sub.trans_eq hZM2.symm
    exact Set.Subset.antisymm hsub2 hsub1
  refine ⟨M + 2, hZ_closed (M + 2), fun k => subset_closure ⟨k, rfl⟩, hM2_img,
    fun m hm => hZ_le (by omega)⟩

/-- A proper dominant endomorphism of an integral scheme is surjective. -/
theorem surjective_of_isProper_isDominant {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ X) [IsProper f] [IsDominant f] :
    AlgebraicGeometry.Surjective f := by
  have hcl : IsClosed (Set.range f) := by
    rw [← Set.image_univ]; exact f.isClosedMap univ isClosed_univ
  have huniv : (univ : Set X) ⊆ Set.range f := by
    have h1 : (univ : Set X) = closure (Set.range f) := f.denseRange.closure_range.symm
    rw [h1, hcl.closure_eq]
  exact ⟨Set.range_eq_univ.mp (Subset.antisymm (subset_univ _) huniv)⟩

/-- Every iterate `morphismIterate f n` of a proper dominant endomorphism of an integral scheme
is proper and dominant (and surjective). -/
theorem iterate_isProper_and_isDominant {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ X) [IsProper f] [IsDominant f] (n : ℕ) :
    IsProper (morphismIterate f n) ∧ IsDominant (morphismIterate f n) ∧
      AlgebraicGeometry.Surjective (morphismIterate f n) := by
  have hsurj : AlgebraicGeometry.Surjective f := surjective_of_isProper_isDominant f
  have hprop : ∀ m : ℕ, IsProper (morphismIterate f m) := fun m => by
    induction m with
    | zero =>
      change IsProper (𝟙 X)
      infer_instance
    | succ m ih =>
      have hcomp : morphismIterate f (m + 1) = morphismIterate f m ≫ f := rfl
      rw [hcomp]; infer_instance
  have hsurj_iter : ∀ m : ℕ, ∃ u : X, (⇑f)^[m] u = genericPoint X := fun m => by
    induction m with
    | zero => exact ⟨genericPoint X, rfl⟩
    | succ m ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨u, hu⟩ := hsurj.surj v
      exact ⟨u, by rw [Function.iterate_succ_apply, hu, hv]⟩
  have hiter_pt : ∀ (m : ℕ) (z : X), (morphismIterate f m) z = (⇑f)^[m] z := fun m => by
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      change (morphismIterate f m ≫ f) z = (⇑f)^[m + 1] z
      rw [Scheme.Hom.comp_apply, ih, Function.iterate_succ_apply']
  have hgen : ∀ m : ℕ, (morphismIterate f m) (genericPoint X) = genericPoint X := fun m => by
    obtain ⟨u, hu⟩ := hsurj_iter m
    have hspec : (⇑f)^[m] (genericPoint X) ⤳ genericPoint X := by
      have h1 : (⇑f)^[m] (genericPoint X) ⤳ (⇑f)^[m] u := by
        have h2 : (morphismIterate f m) (genericPoint X) ⤳ (morphismIterate f m) u :=
          (genericPoint_specializes u).map (morphismIterate f m).continuous
        rwa [hiter_pt m (genericPoint X), hiter_pt m u] at h2
      rwa [hu] at h1
    rw [hiter_pt m (genericPoint X)]
    exact (hspec.antisymm (genericPoint_specializes _)).eq
  have hdom : IsDominant (morphismIterate f n) := by
    refine ⟨fun z => ?_⟩
    have huniv : (univ : Set X) ⊆ closure (Set.range (⇑(morphismIterate f n))) := by
      rw [← genericPoint_spec X, ← hgen n]
      exact closure_mono (singleton_subset_iff.mpr ⟨genericPoint X, rfl⟩)
    exact huniv (mem_univ z)
  exact ⟨hprop n, hdom, surjective_of_isProper_isDominant (morphismIterate f n)⟩

/-- For a proper dominant endomorphism `f` of an integral scheme `X`, if `closure {x} = univ`,
then `closure {(⇑f)^[n] x} = univ` for every `n`. -/
theorem closure_singleton_iterate_eq_univ {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ X) [IsProper f] [IsDominant f] {x : X} (hx : closure ({x} : Set X) = univ) (n : ℕ) :
    closure ({(⇑f)^[n] x} : Set X) = univ := by
  have hsurj : AlgebraicGeometry.Surjective f := surjective_of_isProper_isDominant f
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hsurj_univ : f '' (univ : Set X) = univ := Set.image_univ_of_surjective hsurj.surj
    have himg_eq : f '' closure ({(⇑f)^[n] x} : Set X) = closure ({f ((⇑f)^[n] x)} : Set X) := by
      rw [← closure_image_eq_of_isClosedMap f.continuous f.isClosedMap, Set.image_singleton]
    have hsub : (univ : Set X) ⊆ closure ({f ((⇑f)^[n] x)} : Set X) := by
      rw [← hsurj_univ, ← ih, himg_eq]
    exact Set.Subset.antisymm (subset_univ _) hsub

/-- Every tail of a dense forward orbit in an integral scheme `X` under a proper dominant
endomorphism `f` is dense. -/
theorem dense_orbit_tail_univ {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ X) [IsProper f] [IsDominant f] {x : X}
    (hdense : closure (Set.range (fun k : ℕ => (⇑f)^[k] x)) = univ) (m : ℕ) :
    closure (Set.range (fun k : ℕ => (⇑f)^[m + k] x)) = univ := by
  obtain ⟨_, _, hsurj_m⟩ := iterate_isProper_and_isDominant f m
  have hsurj_pt : ∀ z : X, ∃ w : X, (⇑f)^[m] w = z := fun z => by
    obtain ⟨w, hw⟩ := hsurj_m.surj z
    exact ⟨w, (morphismIterate_apply f m w).symm.trans hw⟩
  have hsurj_univ : (⇑f)^[m] '' (univ : Set X) = univ :=
    Set.image_univ_of_surjective hsurj_pt
  have himg_eq : (⇑f)^[m] '' closure (Set.range (fun k : ℕ => (⇑f)^[k] x)) =
      closure ((⇑f)^[m] '' Set.range (fun k : ℕ => (⇑f)^[k] x)) := by
    have hfn : (⇑f)^[m] = (⇑(morphismIterate f m)) := by
      funext z; exact (morphismIterate_apply f m z).symm
    rw [hfn]
    exact (closure_image_eq_of_isClosedMap (morphismIterate f m).continuous
      (morphismIterate f m).isClosedMap _).symm
  have h3 : (⇑f)^[m] '' Set.range (fun k : ℕ => (⇑f)^[k] x) ⊆
      Set.range (fun k : ℕ => (⇑f)^[m + k] x) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, Function.iterate_add_apply f m k x⟩
  refine Set.Subset.antisymm (subset_univ _) ?_
  rw [← hsurj_univ, ← hdense, himg_eq]
  exact closure_mono h3

/-- If `x` has dense forward orbit in an integral scheme `X` under a proper dominant endomorphism
`f`, and `B` is a proper closed forward-invariant subset (`∀ b ∈ B, ∀ k, f^[k] b ∈ B`, `B ≠ univ`),
then `x` NEVER lands in `B` at any step `n`. -/
theorem dense_orbit_disjoint_forward_invariant {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ X) [IsProper f] [IsDominant f] {x : X}
    (hdense : closure (Set.range (fun k : ℕ => (⇑f)^[k] x)) = univ)
    {B : Set X} (hB : IsClosed B) (hB_ne : B ≠ univ)
    (hB_inv : ∀ b : X, b ∈ B → ∀ k : ℕ, (⇑f)^[k] b ∈ B) :
    ∀ n : ℕ, (⇑f)^[n] x ∉ B := by
  intro n hn
  obtain ⟨N₀, _, _, _, _⟩ := stabilize_closure_tail_from f x n
  have hZ_univ : closure (Set.range (fun k : ℕ => (⇑f)^[n + N₀ + k] x)) = univ :=
    dense_orbit_tail_univ f hdense (n + N₀)
  have hsub : Set.range (fun k : ℕ => (⇑f)^[n + N₀ + k] x) ⊆ B := by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [show n + N₀ + k = (N₀ + k) + n by omega, Function.iterate_add_apply]
    exact hB_inv ((⇑f)^[n] x) hn (N₀ + k)
  have hcl : closure (Set.range (fun k : ℕ => (⇑f)^[n + N₀ + k] x)) ⊆ B :=
    closure_minimal hsub hB
  rw [hZ_univ] at hcl
  exact hB_ne (Set.Subset.antisymm (subset_univ _) hcl)

end OrbitTail

/-! ### Part 2: Curve-visit chain avoiding a proper closed forward-invariant boundary -/

section CurveBoundaryAvoidance

/-- Given a dense forward orbit of `x₀` under a proper dominant endomorphism `f` of an integral
Noetherian scheme `X`, a proper closed forward-invariant boundary `B`, and a chain of points
`y : ℕ → X` visited at times `t i` (`(⇑f)^[t i] x₀ = y i`, `f (y (i + 1)) = y i`), some shifted
tail `k ↦ y (i₀ + k)` avoids `B` at every level (`main.tex` ll. 1018–1023). -/
theorem curve_visit_chain_avoids_boundary {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ X) [IsProper f] [IsDominant f] {x₀ : X}
    (hdense : closure (Set.range (fun k : ℕ => (⇑f)^[k] x₀)) = univ)
    {B : Set X} (hB : IsClosed B) (hB_ne : B ≠ univ)
    (hB_inv : ∀ b : X, b ∈ B → ∀ k : ℕ, (⇑f)^[k] b ∈ B)
    (y : ℕ → X) (t : ℕ → ℕ)
    (hvisit : ∀ i : ℕ, (⇑f)^[t i] x₀ = y i)
    (hstep : ∀ i : ℕ, f (y (i + 1)) = y i) :
    ∃ i₀ : ℕ, ∀ k : ℕ, y (i₀ + k) ∉ B := by
  have hex_out : ∃ i₀ : ℕ, y i₀ ∉ B := by
    by_contra! hall
    have hsub : Set.range (fun k : ℕ => (⇑f)^[t 0 + k] x₀) ⊆ B := by
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [show t 0 + k = k + t 0 by omega, Function.iterate_add_apply, hvisit 0]
      exact hB_inv (y 0) (hall 0) k
    have hcl : closure (Set.range (fun k : ℕ => (⇑f)^[t 0 + k] x₀)) ⊆ B :=
      closure_minimal hsub hB
    rw [dense_orbit_tail_univ f hdense (t 0)] at hcl
    exact hB_ne (Set.Subset.antisymm (subset_univ _) hcl)
  obtain ⟨i₀, hi₀⟩ := hex_out
  refine ⟨i₀, fun k => ?_⟩
  induction k with
  | zero => simpa using hi₀
  | succ k ih =>
    intro hmem
    have hfy : f (y (i₀ + (k + 1))) ∈ B := hB_inv _ hmem 1
    rw [show i₀ + (k + 1) = (i₀ + k) + 1 by omega, hstep (i₀ + k)] at hfy
    exact ih hfy

end CurveBoundaryAvoidance

/-! ### Part 3: Normalized chain construction and degree propagation (`eq:chain`) -/

section NormalizedChainBuild

/-- Lifts an injective height-1 backward orbit `x : ℕ → X` (`f (x (i + 1)) = x i`) under a finite
endomorphism `f : X ⟶ X` of a projective variety in characteristic zero to a `NormalizedChain`
(`main.tex` ll. 1025–1036). -/
theorem normalized_chain_of_backpath {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] (f : X ⟶ X) [IsFinite f]
    (x : ℕ → X) (hht : ∀ i : ℕ, Order.height (x i) = 1)
    (hinj : Function.Injective x)
    (hstep : ∀ i : ℕ, f (x (i + 1)) = x i) :
    ∃ c : NormalizedChain π f, c.x = x := by
  have hmod : ∀ i : ℕ, Nonempty (CurveModel π (x i)) := fun i =>
    CurveModel.exists_model π (x i) (hht i)
  let curves : ∀ i : ℕ, CurveModel π (x i) := fun i => Classical.choice (hmod i)
  have hnext : ∀ i : ℕ, ∃ u : (curves (i + 1)).C ⟶ (curves i).C,
      IsFinite u ∧ IsDominant u ∧ u ≫ (curves i).map = (curves (i + 1)).map ≫ f := fun i =>
    CurveModel.next (curves (i + 1)) (curves i) f (hstep i)
  let step : ∀ i : ℕ, (curves (i + 1)).C ⟶ (curves i).C := fun i => Classical.choose (hnext i)
  let hfin : ∀ i : ℕ, IsFinite (step i) := fun i => (Classical.choose_spec (hnext i)).1
  let hdom : ∀ i : ℕ, IsDominant (step i) := fun i => (Classical.choose_spec (hnext i)).2.1
  have hcomm : ∀ i : ℕ, step i ≫ (curves i).map = (curves (i + 1)).map ≫ f := fun i =>
    (Classical.choose_spec (hnext i)).2.2
  let : ∀ i : ℕ, IsFinite (step i) := hfin
  let : ∀ i : ℕ, IsDominant (step i) := hdom
  refine ⟨⟨x, hht, hinj, curves, step, hcomm⟩, rfl⟩

/-- Any finite dominant morphism between integral schemes has strictly positive cover degree. -/
theorem finite_dominant_coverDegree_pos {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] : 0 < coverDegree g := by
  let : Algebra Y.Fn X.Fn := g.mapFn.toAlgebra
  have hs := DML.Ramification.generic_square g
  have : IsFinite (Sp.map g.mapFn) := MorphismProperty.of_isPullback hs inferInstance
  have : Module.Finite Y.Fn X.Fn := (IsFinite.SpecMap_iff _).mp
    (inferInstance : IsFinite (Sp.map g.mapFn))
  exact Module.finrank_pos

section ChainProperties

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X} (c : NormalizedChain π f)

omit [CharZero K] [IsAlgClosed K] in
/-- Each step of a `NormalizedChain` has positive cover degree `1 ≤ coverDegree (c.step i)`. -/
theorem chain_coverDegree_pos (i : ℕ) : 1 ≤ coverDegree (c.step i) :=
  finite_dominant_coverDegree_pos (c.step i)

omit [CharZero K] in
/-- Along a `NormalizedChain` with `coverDegree (c.step i) ≤ d` for all `i`, the degree sequence
`c.deg H` is monotonically nonincreasing. -/
theorem chain_deg_mono_of_coverDegree_le (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 0 < d) (hp : (f.lineMap H).Isomorphic (H ^ d))
    (hle : ∀ i : ℕ, coverDegree (c.step i) ≤ d) (i : ℕ) :
    c.deg H (i + 1) ≤ c.deg H i := by
  have hrel := c.relation hf hp i
  have hpos : 0 < c.deg H i := ample_degree_pos (c.curves i).smooth (ha.pull_affine (c.ν i))
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hmul : (coverDegree (c.step i) : ℤ) * c.deg H i ≤ (d : ℤ) * c.deg H i :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle i) hpos.le
  rw [hrel] at hmul
  exact (mul_le_mul_iff_right₀ hd_pos).mp hmul

omit [CharZero K] in
/-- Along a `NormalizedChain`, if `coverDegree (c.step i) = d` eventually, then `c.deg H` is
eventually constant. -/
theorem chain_deg_eventually_const_of_coverDegree_eq (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 0 < d) (hp : (f.lineMap H).Isomorphic (H ^ d))
    (heq : ∀ᶠ i in atTop, coverDegree (c.step i) = d) :
    ∃ N₀ : ℕ, ∀ i : ℕ, N₀ ≤ i → c.deg H i = c.deg H N₀ := by
  rw [Filter.eventually_atTop] at heq
  obtain ⟨N₀, hN₀⟩ := heq
  have hd_ne : (d : ℤ) ≠ 0 := (Int.natCast_pos.mpr hd).ne'
  refine ⟨N₀, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero => simp
  | succ k ih =>
    have hrel := c.relation hf hp (N₀ + k)
    have hpos : 0 < c.deg H (N₀ + k) :=
      ample_degree_pos (c.curves (N₀ + k)).smooth (ha.pull_affine (c.ν (N₀ + k)))
    rw [hN₀ (N₀ + k) (by omega)] at hrel
    have hmul : (d : ℤ) * c.deg H (N₀ + (k + 1)) = (d : ℤ) * c.deg H (N₀ + k) := hrel.symm
    have hstep_eq : c.deg H (N₀ + (k + 1)) = c.deg H (N₀ + k) :=
      mul_left_cancel₀ hd_ne hmul
    rw [hstep_eq, ih (by omega)]

omit [IsAlgClosed K] in
/-- Every finite dominant morphism `u : Y ⟶ X` of smooth projective curves over a field of
characteristic zero is étale at the generic point of `Y` (`lem:stratum` in dimension 1). -/
theorem smooth_curve_generic_etale {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) [IsProjective π] (h : SmoothN π 1)
    (q : Y ⟶ Sp K) [IsProjective q] (w : SmoothN q 1)
    (u : Y ⟶ X) (hu : u ≫ π = q) [IsFinite u] [IsDominant u] :
    u.EtaleAt (genericPoint Y) :=
  DML.Ramification.generic_etale h w u hu

end ChainProperties

/-- A 0-dimensional integral scheme `X` over a field is a subsingleton (`∀ a b : X, a = b`). -/
theorem integral_dim_zero_subsingleton {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [LocallyOfFiniteType π] [AlgebraicGeometry.IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 0) : Subsingleton X := by
  have : T0Space X := inferInstance
  have hht : Order.height (genericPoint X) = 0 := by
    have hcoe : (Order.height (genericPoint X) : WithBot ℕ∞) = topologicalKrullDim X :=
      (Scheme.dim_eq_height (x := genericPoint X) (fun z => genericPoint_specializes z)).symm
    have hle : (Order.height (genericPoint X) : WithBot ℕ∞) ≤ (0 : ℕ∞) := hcoe ▸ hdim
    exact le_antisymm (WithBot.coe_le_coe.mp hle) bot_le
  have hmin : IsMin (genericPoint X) := Order.height_eq_zero.mp hht
  have hcl_gen : IsClosed ({genericPoint X} : Set X) := isClosed_of_closure_subset fun z hz => by
    have hzy : genericPoint X ⤳ z := specializes_iff_mem_closure.mpr hz
    have hgen_le : genericPoint X ≤ z := hmin hzy
    have hin : Inseparable z (genericPoint X) := (show z ⤳ genericPoint X from hgen_le).antisymm hzy
    exact mem_singleton_iff.mpr hin.eq
  have huniv : (univ : Set X) = {genericPoint X} := (genericPoint_spec X).symm.trans hcl_gen.closure_eq
  exact ⟨fun a b => (mem_singleton_iff.mp (huniv ▸ mem_univ a)).trans
    (mem_singleton_iff.mp (huniv ▸ mem_univ b)).symm⟩

end NormalizedChainBuild

end DML.CurveTargets
